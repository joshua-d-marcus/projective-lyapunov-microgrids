#!/usr/bin/env python3
"""
projective_verify.py — Push-Button Generic Projective Rational Lyapunov Verifier & Lean 4 Emitter

Given a JSON network specification and a candidate projective rational certificate
V(e) = (e^T Q e) / (1 - w^T e) <= c (or polynomial certificate with w = 0), this tool:
  1. Checks exact rational S-lemma safety (Omega_c subseteq S) and denominator positivity (L >= L_min > 0).
  2. Runs fast falsification / counterexample search (boundary sampling + local optimization) to catch
     invalid certificates immediately and return an explicit violating state x_bad.
  3. Synthesizes a Putinar Positivstellensatz SOS certificate via CVXPY/CLARABEL, rounds the Gram
     matrices to exact rationals over Q, and verifies exact LDL^T positive definiteness + polynomial identity.
  4. Optionally emits a self-contained, zero-sorry Lean 4 module (--emit-lean OutFile.lean).

Usage:
  python3 scripts/projective_verify.py spec.json [--emit-lean OutFile.lean] [--eps 0.005] [--skip-sos]
"""

import argparse
import json
import math
import os
import sys
from fractions import Fraction
from itertools import combinations_with_replacement

import numpy as np
from scipy.optimize import minimize

try:
    import cvxpy as cp
    HAS_CVXPY = True
except ImportError:
    HAS_CVXPY = False


# ---------------------------------------------------------------------------
# Helpers: Exact Rationals & Polynomial Algebra
# ---------------------------------------------------------------------------

def to_frac(val, max_denom=10000):
    if isinstance(val, Fraction):
        return val
    if isinstance(val, bool):
        raise ValueError(f"Invalid specification: expected a number, got {val!r}")
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, str):
        try:
            return Fraction(val)
        except (ValueError, ZeroDivisionError):
            raise ValueError(f"Invalid specification: '{val}' is not a finite rational number")
    if not math.isfinite(float(val)):
        raise ValueError(f"Invalid specification: {val!r} is not finite")
    return Fraction(float(val)).limit_denominator(max_denom)


def frac_to_lean(f: Fraction) -> str:
    if f.denominator == 1:
        return f"({f.numerator} : ℝ)"
    return f"({f.numerator} / {f.denominator} : ℝ)"


def monomials_up_to(d, max_deg):
    """Return list of exponent tuples (e_0, ..., e_{d-1}) of total degree <= max_deg."""
    monos = []
    for deg in range(max_deg + 1):
        for comb in combinations_with_replacement(range(d), deg):
            exp = [0] * d
            for idx in comb:
                exp[idx] += 1
            monos.append(tuple(exp))
    return monos


def poly_add(p1, p2):
    out = dict(p1)
    for k, v in p2.items():
        out[k] = out.get(k, Fraction(0)) + v
        if out[k] == 0:
            del out[k]
    return out


def poly_mul(p1, p2):
    out = {}
    for k1, v1 in p1.items():
        for k2, v2 in p2.items():
            k = tuple(a + b for a, b in zip(k1, k2))
            out[k] = out.get(k, Fraction(0)) + v1 * v2
    return {k: v for k, v in out.items() if v != 0}


def poly_scale(p, s):
    if s == 0:
        return {}
    return {k: v * s for k, v in p.items()}


def exact_ldlt(M_frac):
    """Exact rational LDL^T factorization of symmetric matrix M_frac. Returns (L, D) or None if not PD."""
    n = len(M_frac)
    L = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        s = M_frac[j][j] - sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        if s <= 0:
            return None
        D[j] = s
        for i in range(j + 1, n):
            num = M_frac[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))
            L[i][j] = num / D[j]
    return L, D


# ---------------------------------------------------------------------------
# Dynamical Model Evaluation
# ---------------------------------------------------------------------------

class MicrogridSpec:
    def __init__(self, data: dict):
        self.name = data.get("name", "CustomMicrogrid")
        self.model = data.get("model", "second_order_gfm")
        self.u_star = [to_frac(v) for v in data["equilibrium"]]
        self.d = len(self.u_star)
        self.gamma_max = to_frac(data.get("gamma_max", "6/5"))
        # Custom linear safety faces: a^T e <= b
        if "faces" in data:
            self.faces = [([to_frac(a) for a in f["a"]], to_frac(f["b"]), f.get("name", f"face_{k}"))
                          for k, f in enumerate(data["faces"])]
        else:
            # Default box: |u*_i + e_i| <= gamma_max for all coordinates i
            self.faces = []
            for i in range(self.d):
                a_hi = [Fraction(1 if j == i else 0) for j in range(self.d)]
                a_lo = [Fraction(-1 if j == i else 0) for j in range(self.d)]
                self.faces.append((a_hi, self.gamma_max - self.u_star[i], f"x_{i}_upper"))
                self.faces.append((a_lo, self.gamma_max + self.u_star[i], f"x_{i}_lower"))

        # Physics parameters
        self.B = to_frac(data.get("B", "1"))
        self.G = to_frac(data.get("G", "0"))
        self.D_damp = [to_frac(v) for v in data.get("D", ["2"] * self.d)]
        self.M_inertia = [to_frac(v) for v in data.get("M", ["1"] * self.d)]
        self.edges = data.get("edges", [])

        # Certificate: V(e) = (e^T Q e) / (1 - w^T e) <= c
        cert = data["certificate"]
        self.Q = [[to_frac(v) for v in row] for row in cert["Q"]]
        self.w = [to_frac(v) for v in cert["w"]]
        self.c = to_frac(cert["c"])

        self._validate()

        # Float caches
        self.Q_np = np.array([[float(v) for v in row] for row in self.Q], dtype=float)
        self.w_np = np.array([float(v) for v in self.w], dtype=float)
        self.c_f = float(self.c)
        self.u_star_np = np.array([float(v) for v in self.u_star], dtype=float)

    def _validate(self):
        """Reject malformed certificates and parameters before any check runs.

        The S-lemma stage reads Q through an LDL^T factorization (lower triangle)
        and an explicit inverse (whole matrix), while V uses e^T Q e (symmetric
        part). Those agree only for symmetric Q, so anything else is refused.
        """
        def bad(msg):
            raise ValueError(f"Invalid specification: {msg}")

        if self.model not in ("second_order_gfm", "first_order_droop"):
            bad(f"unsupported model '{self.model}'")
        d = self.d
        if d < 1:
            bad("equilibrium must have at least one coordinate")
        if self.model == "second_order_gfm" and d != 2:
            bad(f"model second_order_gfm needs d = 2, got d = {d}")
        if len(self.Q) != d or any(len(row) != d for row in self.Q):
            bad(f"certificate Q must be {d}x{d}")
        for i in range(d):
            for j in range(i + 1, d):
                if self.Q[i][j] != self.Q[j][i]:
                    bad(f"certificate Q must be symmetric (Q[{i}][{j}] = {self.Q[i][j]} != Q[{j}][{i}] = {self.Q[j][i]})")
        if len(self.w) != d:
            bad(f"certificate w must have length {d}, got {len(self.w)}")
        if self.c <= 0:
            bad("certificate c must be > 0")
        if self.gamma_max <= 0:
            bad("gamma_max must be > 0")
        if len(self.D_damp) != d or any(v <= 0 for v in self.D_damp):
            bad(f"D must list {d} positive damping values")
        if len(self.M_inertia) != d or any(v <= 0 for v in self.M_inertia):
            bad(f"M must list {d} positive inertia values")
        if self.B <= 0:
            bad("B must be > 0")
        for a, _b, fname in self.faces:
            if len(a) != d:
                bad(f"safety face '{fname}' must have {d} coefficients")
            if all(v == 0 for v in a):
                bad(f"safety face '{fname}' has a zero normal vector")
        if self.model == "first_order_droop":
            if not self.edges:
                bad("first_order_droop needs a non-empty edge list")
            for edge in self.edges:
                if len(edge) != 4:
                    bad(f"edge {edge} must be [i, j, B_ij, G_ij]")
                i, j = int(edge[0]), int(edge[1])
                if not (0 <= i <= d and 0 <= j <= d) or i == j:
                    bad(f"edge {edge} has invalid bus indices for d = {d}")

    def f_eval(self, e: np.ndarray) -> np.ndarray:
        """Evaluate shifted vector field f(e) at e = x - x*."""
        if self.model == "second_order_gfm":
            # 2D 2-bus GFM inverter: e = (z, omega), u = u* + z
            # z_dot = omega
            # omega_dot = -(D/M)*omega - (B/M)*(sin(u*+z) - sin(u*)) - (G/M)*(cos(u*) - cos(u*+z))
            assert self.d == 2, "second_order_gfm built-in expects d=2"
            z, om = e[0], e[1]
            u0 = self.u_star_np[0]
            B, G = float(self.B), float(self.G)
            D, M = float(self.D_damp[0]), float(self.M_inertia[0])
            dz = om
            dom = -(D / M) * om - (B / M) * (math.sin(u0 + z) - math.sin(u0)) \
                  - (G / M) * (math.cos(u0) - math.cos(u0 + z))
            return np.array([dz, dom])
        elif self.model == "first_order_droop":
            # First-order lossy droop network with slack bus 0 (angle 0) and non-slack buses 1..d
            # edges: [i, j, B_ij, G_ij] with 0 <= i, j <= d (0 = slack bus)
            theta = np.zeros(self.d + 1)
            theta_star = np.zeros(self.d + 1)
            theta[1:] = self.u_star_np + e
            theta_star[1:] = self.u_star_np
            out = np.zeros(self.d)
            for edge in self.edges:
                i, j, Bij, Gij = int(edge[0]), int(edge[1]), float(to_frac(edge[2])), float(to_frac(edge[3]))
                dij = theta[i] - theta[j]
                dij_s = theta_star[i] - theta_star[j]
                # Power flow out of i to j: Bij*(sin(dij) - sin(dij_s)) + Gij*(cos(dij_s) - cos(dij))
                p_ij = Bij * (math.sin(dij) - math.sin(dij_s)) + Gij * (math.cos(dij_s) - math.cos(dij))
                p_ji = Bij * (math.sin(-dij) - math.sin(-dij_s)) + Gij * (math.cos(-dij_s) - math.cos(-dij))
                if i >= 1:
                    out[i - 1] -= p_ij / float(self.D_damp[i - 1])
                if j >= 1:
                    out[j - 1] -= p_ji / float(self.D_damp[j - 1])
            return out
        else:
            raise ValueError(f"Unsupported model: {self.model}")

    def N_eval(self, e: np.ndarray) -> float:
        return float(e @ self.Q_np @ e)

    def L_eval(self, e: np.ndarray) -> float:
        return float(1.0 - self.w_np @ e)

    def E_eval(self, e: np.ndarray) -> float:
        return self.c_f * self.L_eval(e) - self.N_eval(e)

    def Phi_eval(self, e: np.ndarray) -> float:
        L = self.L_eval(e)
        N = self.N_eval(e)
        f = self.f_eval(e)
        gradN = 2.0 * (self.Q_np @ e)
        gradL = -self.w_np
        return float(L * (gradN @ f) - N * (gradL @ f))


# ---------------------------------------------------------------------------
# Stage 1: Exact Rational S-Lemma Safety & Denominator Margin
# ---------------------------------------------------------------------------

def check_exact_s_lemma(spec: MicrogridSpec):
    """
    The ellipsoid E(e) = c(1 - w^T e) - e^T Q e >= 0 can be written by completing the square:
      (e - e_c)^T Q (e - e_c) <= R^2
    where e_c = -(c/2) Q^{-1} w, R^2 = c + (c^2 / 4) w^T Q^{-1} w.
    For any linear functional a^T e:
      max_{E(e) >= 0} a^T e = a^T e_c + R * sqrt(a^T Q^{-1} a).
    We verify Q > 0 via exact rational LDL^T and check the exact rational inequality:
      (b - a^T e_c) > 0  and  (b - a^T e_c)^2 >= R^2 * (a^T Q^{-1} a).
    """
    ldlt = exact_ldlt(spec.Q)
    if ldlt is None:
        return {"ok": False, "reason": "Q is not strictly positive definite over Q"}

    # Exact rational inverse of Q via Gaussian elimination
    d = spec.d
    aug = [spec.Q[i][:] + [Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]
    for col in range(d):
        piv = next(r for r in range(col, d) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(d):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][k] - fac * aug[col][k] for k in range(2 * d)]
    Qinv = [row[d:] for row in aug]

    # Q^{-1} w
    Qinv_w = [sum(Qinv[i][j] * spec.w[j] for j in range(d)) for i in range(d)]
    e_c = [-spec.c * Fraction(1, 2) * Qinv_w[i] for i in range(d)]
    w_Qinv_w = sum(spec.w[i] * Qinv_w[i] for i in range(d))
    R2 = spec.c + (spec.c * spec.c * Fraction(1, 4)) * w_Qinv_w

    # Denominator lower bound: L(e) = 1 - w^T e >= L_min = 1 - w^T e_c - R * sqrt(w^T Q^{-1} w)
    # Note: 1 - w^T e_c = 1 + (c/2) w^T Q^{-1} w
    one_minus_wec = Fraction(1) - sum(spec.w[i] * e_c[i] for i in range(d))
    L_min_float = float(one_minus_wec) - math.sqrt(float(R2 * w_Qinv_w))
    denom_ok = (one_minus_wec > 0) and (one_minus_wec * one_minus_wec > R2 * w_Qinv_w)
    if not denom_ok:
        # Compute worst-case point on ellipsoid maximizing w^T e
        scale = math.sqrt(float(R2) / max(float(w_Qinv_w), 1e-18))
        e_bad = np.array([float(e_c[i]) + scale * float(Qinv_w[i]) for i in range(d)])
        return {
            "ok": False,
            "reason": f"Denominator pole violation: L_min = {L_min_float:.6f} <= 0",
            "x_bad": e_bad.tolist(),
            "L_min": L_min_float,
        }

    # Check every safety face a^T e <= b
    face_results = []
    min_slack = float("inf")
    for a, b, fname in spec.faces:
        Qinv_a = [sum(Qinv[i][j] * a[j] for j in range(d)) for i in range(d)]
        a_Qinv_a = sum(a[i] * Qinv_a[i] for i in range(d))
        a_ec = sum(a[i] * e_c[i] for i in range(d))
        lhs = b - a_ec
        max_ae = float(a_ec) + math.sqrt(float(R2 * a_Qinv_a))
        slack = float(b) - max_ae
        face_ok = (lhs >= 0) and (lhs * lhs >= R2 * a_Qinv_a)
        face_results.append({"name": fname, "ok": face_ok, "slack": slack})
        min_slack = min(min_slack, slack)
        if not face_ok:
            scale = math.sqrt(float(R2) / max(float(a_Qinv_a), 1e-18))
            e_bad = np.array([float(e_c[i]) + scale * float(Qinv_a[i]) for i in range(d)])
            return {
                "ok": False,
                "reason": f"Safety face '{fname}' violated (slack = {slack:.6f} < 0)",
                "x_bad": e_bad.tolist(),
                "L_min": L_min_float,
                "faces": face_results,
            }

    return {
        "ok": True,
        "e_c": e_c,
        "R2": R2,
        "Qinv": Qinv,
        "L_min": L_min_float,
        "min_face_slack": min_slack,
        "faces": face_results,
    }


# ---------------------------------------------------------------------------
# Stage 2: Fast Falsification / Counterexample Search
# ---------------------------------------------------------------------------

def search_counterexample(spec: MicrogridSpec, s_lemma: dict, n_samples=4000, seed=42):
    """Sample Omega_c (interior + boundary) and run local optimization to find any e with Phi(e) >= 0."""
    rng = np.random.default_rng(seed)
    d = spec.d
    e_c = np.array([float(v) for v in s_lemma["e_c"]])
    R = math.sqrt(float(s_lemma["R2"]))
    # Cholesky of Q^{-1}: e = e_c + R * L_chol @ u, ||u|| <= 1
    Qinv_np = np.array([[float(v) for v in row] for row in s_lemma["Qinv"]])
    L_chol = np.linalg.cholesky(Qinv_np)

    best_ratio = -float("inf")
    best_e = None
    best_phi = -float("inf")

    for k in range(n_samples):
        u = rng.normal(size=d)
        u_norm = np.linalg.norm(u)
        if u_norm < 1e-12:
            continue
        # Half on boundary, half in interior
        rad = 1.0 if (k % 2 == 0) else (rng.random() ** (1.0 / d))
        e = e_c + (R * rad / u_norm) * (L_chol @ u)
        n2 = float(e @ e)
        if n2 < 1e-8:
            continue
        phi = spec.Phi_eval(e)
        ratio = phi / n2
        if ratio > best_ratio:
            best_ratio = ratio
            best_e = e.copy()
            best_phi = phi

    # Local refinement maximizing Phi(e) / ||e||^2 subject to E(e) >= 0
    if best_e is not None:
        def obj(e_vec):
            n2 = float(e_vec @ e_vec)
            if n2 < 1e-10:
                return 0.0
            E_val = spec.E_eval(e_vec)
            pen = 1e4 * max(0.0, -E_val) ** 2
            return -(spec.Phi_eval(e_vec) / n2) + pen

        res = minimize(obj, best_e, method="Nelder-Mead", options={"maxiter": 1500})
        cand = res.x
        if spec.E_eval(cand) >= -1e-9 and float(cand @ cand) > 1e-8:
            # Project slightly inside if numerical boundary drift
            if spec.E_eval(cand) < 0:
                cand = e_c + 0.9999 * (cand - e_c)
            phi_c = spec.Phi_eval(cand)
            ratio_c = phi_c / float(cand @ cand)
            if ratio_c > best_ratio:
                best_ratio = ratio_c
                best_e = cand
                best_phi = phi_c

    if best_ratio >= 0.0:
        return {
            "counterexample_found": True,
            "x_bad": best_e.tolist(),
            "Phi_bad": best_phi,
            "ratio_bad": best_ratio,
        }
    return {
        "counterexample_found": False,
        "max_ratio": best_ratio,
        "worst_e": best_e.tolist() if best_e is not None else None,
        "worst_Phi": best_phi,
    }


# ---------------------------------------------------------------------------
# Stage 3: Automatic Putinar SOS Synthesis (2D second_order_gfm) + Exact Q Rounding
# ---------------------------------------------------------------------------

def synthesize_putinar_sos_2d(spec: MicrogridSpec, s_lemma: dict, eps_decay=Fraction(1, 500)):
    """
    Synthesize an exact rational Degree-4 Putinar SOS certificate for 2D second_order_gfm:
      -Phi_hi(z, om) - eps*(z^2 + om^2) = S(z, om)*E(z, om) + W(z, om)
    where S(z, om) = v1^T G_S v1 (deg 2, 3x3) and W(z, om) = v2^T G_W v2 (deg 4, 6x6).
    Uses exact cubic Taylor envelope for sin/cos around u*:
      |sin(u*+z) - sin(u*) - cos(u*)*z + (sin(u*)/2)*z^2 + (cos(u*)/6)*z^3| <= |z|^4 / 24
      |cos(u*) - cos(u*+z) - sin(u*)*z - (cos(u*)/2)*z^2 + (sin(u*)/6)*z^3| <= |z|^4 / 24
    """
    if not HAS_CVXPY:
        return {"ok": False, "reason": "cvxpy not installed"}
    if spec.model != "second_order_gfm" or spec.d != 2:
        return {"ok": False, "reason": "Automatic SOS emitter currently supports 2D second_order_gfm specs"}

    u0 = float(spec.u_star[0])
    s0_r = Fraction(round(math.sin(u0) * 10000), 10000)
    c0_r = Fraction(round(math.cos(u0) * 10000), 10000)
    trig_err = Fraction(1, 10000)

    # Exact rational bounds on z on Omega_c
    e_c = s_lemma["e_c"]
    R2 = s_lemma["R2"]
    Qinv = s_lemma["Qinv"]
    z_max_abs = abs(float(e_c[0])) + math.sqrt(float(R2 * Qinv[0][0]))
    z_bound = Fraction(math.ceil(z_max_abs * 100), 100)

    # Polynomial representations in (z, om): keys are (deg_z, deg_om)
    q11, q12, q22 = spec.Q[0][0], spec.Q[0][1], spec.Q[1][1]
    w1, w2 = spec.w[0], spec.w[1]
    c = spec.c
    B, G = spec.B, spec.G
    D, M = spec.D_damp[0], spec.M_inertia[0]

    # N(z, om) = q11*z^2 + 2*q12*z*om + q22*om^2
    # L(z, om) = 1 - w1*z - w2*om
    # E(z, om) = c*L - N
    E_poly = {
        (0, 0): c,
        (1, 0): -c * w1,
        (0, 1): -c * w2,
        (2, 0): -q11,
        (1, 1): -2 * q12,
        (0, 2): -q22,
    }
    E_poly = {k: v for k, v in E_poly.items() if v != 0}

    # Phi(z, om) = A(z, om) * om + C(z, om) * f_om(z, om)
    # where A = L*(2*q11*z + 2*q12*om) + w1*N
    #       C = L*(2*q12*z + 2*q22*om) + w2*N
    L_poly = {(0, 0): Fraction(1), (1, 0): -w1, (0, 1): -w2}
    N_poly = {(2, 0): q11, (1, 1): 2 * q12, (0, 2): q22}
    dN_dz = {(1, 0): 2 * q11, (0, 1): 2 * q12}
    dN_dom = {(1, 0): 2 * q12, (0, 1): 2 * q22}

    A_poly = poly_add(poly_mul(L_poly, dN_dz), poly_scale(N_poly, w1))
    C_poly = poly_add(poly_mul(L_poly, dN_dom), poly_scale(N_poly, w2))

    # Nominal cubic Taylor part of f_om:
    # f_om_nom = -(D/M)*om - (B/M)*(c0*z - (s0/2)*z^2 - (c0/6)*z^3) - (G/M)*(s0*z + (c0/2)*z^2 - (s0/6)*z^3)
    f_om_nom = {
        (0, 1): -(D / M),
        (1, 0): -(B / M) * c0_r - (G / M) * s0_r,
        (2, 0): (B / M) * (s0_r / 2) - (G / M) * (c0_r / 2),
        (3, 0): (B / M) * (c0_r / 6) + (G / M) * (s0_r / 6),
    }

    # Remainder bound on |f_om - f_om_nom| <= (|B|+|G|)/M * (trig_err*(|z| + z^2/2 + |z|^3/6) + z^4/24)
    # Over |z| <= z_bound, bound |C(z, om)| * rem <= M_rem * (z^2 + om^2)^2? Better: bound C linearly/quadratically
    # Specifically, |C(z, om)| <= c_C * sqrt(z^2 + om^2) on Omega_c
    # Tight exact bound on |C(z, om)| on Omega_c using 4th-order Taylor remainder (|z|^5/120):
    om_max_abs = abs(float(e_c[1])) + math.sqrt(float(R2 * Qinv[1][1]))
    om_bound = Fraction(math.ceil(om_max_abs * 100), 100)
    w_Qinv_w = sum(spec.w[i] * sum(Qinv[i][j] * spec.w[j] for j in range(2)) for i in range(2))
    L_max_f = 1.0 - float(w1 * e_c[0] + w2 * e_c[1]) + math.sqrt(float(R2 * w_Qinv_w))
    L_max = Fraction(math.ceil(L_max_f * 100), 100)
    C_lin = L_max * max(2 * abs(q12), 2 * abs(q22)) + abs(w2) * max(
        abs(q11) * z_bound + abs(q12) * om_bound,
        abs(q12) * z_bound + abs(q22) * om_bound,
    )
    # Add 4th-order Taylor term to f_om_nom so remainder is |z|^5 / 120:
    f_om_nom[(4, 0)] = -(B / M) * (s0_r / 24) + (G / M) * (c0_r / 24)
    BG_M = (abs(B) + abs(G)) / M
    t_coeff = BG_M * trig_err * (1 + z_bound / 2 + z_bound * z_bound / 6 + z_bound ** 3 / 24)
    q_coeff = BG_M * (z_bound / 120)
    rem_poly = {
        (2, 0): C_lin * t_coeff * Fraction(3, 2),
        (0, 2): C_lin * t_coeff * Fraction(1, 2),
        (4, 0): C_lin * q_coeff * z_bound * Fraction(3, 2),
        (2, 2): C_lin * q_coeff * z_bound * Fraction(1, 2),
    }

    # Phi_nom = A * om + C * f_om_nom  (degree 5!Wait: C has degree 2, f_om_nom has degree 3 -> degree 5!)
    # So to match degree 6 Putinar SOS: S has degree 4 (6x6 Gram), W has degree 6 (10x10 Gram).
    Phi_nom = poly_add(poly_mul(A_poly, {(0, 1): Fraction(1)}), poly_mul(C_poly, f_om_nom))
    Phi_hi = poly_add(Phi_nom, rem_poly)

    # Target polynomial T = -Phi_hi - eps*(z^2 + om^2)  (degree <= 6)
    T_poly = poly_add(poly_scale(Phi_hi, Fraction(-1)), {(2, 0): -eps_decay, (0, 2): -eps_decay})

    # Monomial bases:
    # S(z, om) = vS^T G_S vS (deg <= 4, vS = deg <= 2, 6 monos)
    # W(z, om) = vW^T G_W vW (deg <= 6, vW = deg <= 3, 10 monos)
    vS = [m for m in monomials_up_to(2, 2) if sum(m) >= 1]  # 5 (no constant: T(0)=0)
    vW = [m for m in monomials_up_to(2, 3) if sum(m) >= 1]  # 9 (no constant: T(0)=0)
    all_monos = monomials_up_to(2, 6)  # 28

    GS = cp.Variable((len(vS), len(vS)), symmetric=True)
    GW = cp.Variable((len(vW), len(vW)), symmetric=True)
    t_margin = cp.Variable()

    # Build linear constraints matching coefficients of S*E + W == T_poly
    coeff_exprs = {m: 0 for m in all_monos}
    # Add W = vW^T GW vW
    for i, mi in enumerate(vW):
        for j, mj in enumerate(vW):
            m = (mi[0] + mj[0], mi[1] + mj[1])
            coeff_exprs[m] = coeff_exprs[m] + GW[i, j]
    # Add S * E
    for i, mi in enumerate(vS):
        for j, mj in enumerate(vS):
            m_s = (mi[0] + mj[0], mi[1] + mj[1])
            for m_e, v_e in E_poly.items():
                m = (m_s[0] + m_e[0], m_s[1] + m_e[1])
                coeff_exprs[m] = coeff_exprs[m] + float(v_e) * GS[i, j]

    constraints = [
        GS >> t_margin * np.eye(len(vS)),
        GW >> t_margin * np.eye(len(vW)),
        t_margin >= 1e-6,
    ]
    for m in all_monos:
        rhs = float(T_poly.get(m, Fraction(0)))
        constraints.append(coeff_exprs[m] == rhs)

    prob = cp.Problem(cp.Maximize(t_margin), constraints)
    prob.solve(solver=cp.CLARABEL, verbose=False)

    if prob.status not in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE) or t_margin.value is None or t_margin.value <= 0:
        return {"ok": False, "reason": f"SDP infeasible or margin <= 0 (status={prob.status})"}

    # Exact rational rounding: round GS, compute residual W_poly = T_poly - S_poly * E_poly,
    # then match GW exactly by correcting diagonal/anti-diagonal entries of GW!
    GS_val = GS.value
    GW_val = GW.value
    den = 10000
    GS_q = [[Fraction(round(GS_val[i, j] * den), den) for j in range(len(vS))] for i in range(len(vS))]
    for i in range(len(vS)):
        for j in range(i + 1, len(vS)):
            avg = (GS_q[i][j] + GS_q[j][i]) / 2
            GS_q[i][j] = GS_q[j][i] = avg

    # Compute S_poly * E_poly exactly
    S_poly = {}
    for i, mi in enumerate(vS):
        for j, mj in enumerate(vS):
            m = (mi[0] + mj[0], mi[1] + mj[1])
            S_poly[m] = S_poly.get(m, Fraction(0)) + GS_q[i][j]
    W_target = poly_add(T_poly, poly_scale(poly_mul(S_poly, E_poly), Fraction(-1)))

    # Round GW_val and adjust one pair per monomial to make vW^T GW_q vW == W_target EXACTLY
    GW_q = [[Fraction(round(GW_val[i, j] * den), den) for j in range(len(vW))] for i in range(len(vW))]
    for i in range(len(vW)):
        for j in range(i + 1, len(vW)):
            avg = (GW_q[i][j] + GW_q[j][i]) / 2
            GW_q[i][j] = GW_q[j][i] = avg

    # Map each monomial in vW+vW to its (i, j) pairs
    mono_pairs = {}
    for i, mi in enumerate(vW):
        for j, mj in enumerate(vW):
            m = (mi[0] + mj[0], mi[1] + mj[1])
            mono_pairs.setdefault(m, []).append((i, j))

    for m, pairs in mono_pairs.items():
        cur = sum(GW_q[i][j] for (i, j) in pairs)
        tgt = W_target.get(m, Fraction(0))
        diff = tgt - cur
        if diff != 0:
            # Prefer a diagonal pair (i, i) if present, else split symmetrically across (i, j) and (j, i)
            diag = [p for p in pairs if p[0] == p[1]]
            if diag:
                i0, _ = diag[0]
                GW_q[i0][i0] += diff
            else:
                i0, j0 = pairs[0]
                GW_q[i0][j0] += diff / 2
                GW_q[j0][i0] += diff / 2

    # Check exact LDL^T PD for both GS_q and GW_q
    ldlt_S = exact_ldlt(GS_q)
    ldlt_W = exact_ldlt(GW_q)
    if ldlt_S is None or ldlt_W is None:
        return {"ok": False, "reason": "Rounded rational Gram matrix lost strict PD"}

    # Double-check exact polynomial identity
    W_check = {}
    for i, mi in enumerate(vW):
        for j, mj in enumerate(vW):
            m = (mi[0] + mj[0], mi[1] + mj[1])
            W_check[m] = W_check.get(m, Fraction(0)) + GW_q[i][j]
    resid = poly_add(poly_add(poly_mul(S_poly, E_poly), W_check), poly_scale(T_poly, Fraction(-1)))
    assert len(resid) == 0, f"Exact identity residual non-zero: {resid}"

    return {
        "ok": True,
        "sdp_margin": float(t_margin.value),
        "eps_decay": eps_decay,
        "vS": vS,
        "vW": vW,
        "ldlt_S": ldlt_S,
        "ldlt_W": ldlt_W,
        "s0_r": s0_r,
        "c0_r": c0_r,
        "z_bound": z_bound,
        "C_lin": C_lin,
        "t_coeff": t_coeff,
        "q_coeff": q_coeff,
        "T_poly": T_poly,
        "E_poly": E_poly,
        "S_poly": S_poly,
        "W_check": W_check,
    }


# ---------------------------------------------------------------------------
# Stage 4: Lean 4 Code Emission
# ---------------------------------------------------------------------------

def mono_to_lean_2d(m):
    a, b = m
    parts = []
    if a == 1:
        parts.append("z")
    elif a > 1:
        parts.append(f"z ^ {a}")
    if b == 1:
        parts.append("ω")
    elif b > 1:
        parts.append(f"ω ^ {b}")
    return " * ".join(parts) if parts else "(1 : ℝ)"


def poly_to_lean_2d(poly):
    terms = []
    for m, coeff in sorted(poly.items()):
        if coeff == 0:
            continue
        m_str = mono_to_lean_2d(m)
        if m == (0, 0):
            terms.append(frac_to_lean(coeff))
        else:
            terms.append(f"{frac_to_lean(coeff)} * ({m_str})")
    return " + ".join(terms) if terms else "(0 : ℝ)"


def ldlt_to_lean_sos_2d(ldlt, basis):
    L, D = ldlt
    n = len(basis)
    terms = []
    for k in range(n):
        d_str = frac_to_lean(D[k])
        inner = []
        for i in range(k, n):
            if L[i][k] != 0:
                m_str = mono_to_lean_2d(basis[i])
                if L[i][k] == 1:
                    inner.append(m_str)
                else:
                    inner.append(f"{frac_to_lean(L[i][k])} * ({m_str})")
        lin = " + ".join(inner)
        terms.append(f"{d_str} * ({lin}) ^ 2")
    return " +\n    ".join(terms)


def emit_lean_2d(spec: MicrogridSpec, s_lemma: dict, sos: dict, out_path: str):
    ns = spec.name
    q11, q12, q22 = spec.Q[0][0], spec.Q[0][1], spec.Q[1][1]
    w1, w2 = spec.w[0], spec.w[1]
    c = spec.c
    S_sos = ldlt_to_lean_sos_2d(sos["ldlt_S"], sos["vS"])
    W_sos = ldlt_to_lean_sos_2d(sos["ldlt_W"], sos["vW"])
    T_expr = poly_to_lean_2d(sos["T_poly"])
    E_expr = poly_to_lean_2d(sos["E_poly"])

    # Exact S-lemma certificate for L(z, om) >= L_lb:
    # Choose lam > 0 such that (L - L_lb) - lam * E is a strictly positive definite quadratic in (1, z, om).
    L_lb = Fraction(max(1, math.floor(s_lemma["L_min"] * 100)), 100)
    e_c = s_lemma["e_c"]
    R2 = s_lemma["R2"]
    Qinv = s_lemma["Qinv"]
    w_Qinv_w = sum(spec.w[i] * sum(Qinv[i][j] * spec.w[j] for j in range(2)) for i in range(2))
    lam_f = math.sqrt(float(w_Qinv_w) / max(float(R2), 1e-12)) / 2.0
    lam = Fraction(max(1, round(lam_f * 1000)), 1000)
    # Build 3x3 Gram matrix for P(z, om) = (L - L_lb) - lam * E in basis [1, z, om]:
    # P = (1 - L_lb - lam*c) + (-w1 + lam*c*w1)*z + (-w2 + lam*c*w2)*om + lam*q11*z^2 + 2*lam*q12*z*om + lam*q22*om^2
    c00 = Fraction(1) - L_lb - lam * c
    c01 = (-w1 + lam * c * w1) / 2
    c02 = (-w2 + lam * c * w2) / 2
    M_L = [
        [c00, c01, c02],
        [c01, lam * q11, lam * q12],
        [c02, lam * q12, lam * q22],
    ]
    ldlt_L = exact_ldlt(M_L)
    assert ldlt_L is not None, "S-lemma quadratic for L_lb failed PD check"
    L_sos = ldlt_to_lean_sos_2d(ldlt_L, [(0, 0), (1, 0), (0, 1)])

    code = f"""/-
  Auto-generated by `scripts/projective_verify.py`
  Benchmark: {ns}
  Zero `sorry`, zero `native_decide`, strictly standard axioms.
-/
import Mathlib.Tactic

namespace {ns}

noncomputable def N (z ω : ℝ) : ℝ :=
  {frac_to_lean(q11)} * z ^ 2 + {frac_to_lean(2 * q12)} * z * ω + {frac_to_lean(q22)} * ω ^ 2

noncomputable def L (z ω : ℝ) : ℝ :=
  1 - {frac_to_lean(w1)} * z - {frac_to_lean(w2)} * ω

noncomputable def E (z ω : ℝ) : ℝ :=
  {frac_to_lean(c)} * L z ω - N z ω

def inOmega (z ω : ℝ) : Prop := 0 ≤ E z ω

/-- Exact rational S-lemma denominator positivity margin (`L(z, ω) ≥ {L_lb} > 0` on `Ω_c`). -/
theorem omega_denom_pos (z ω : ℝ) (h : inOmega z ω) :
    {frac_to_lean(L_lb)} ≤ L z ω := by
  have hE : 0 ≤ E z ω := h
  let P : ℝ :=
    {L_sos}
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hid : L z ω - {frac_to_lean(L_lb)} = {frac_to_lean(lam)} * E z ω + P := by
    dsimp only [P]; unfold E L N; ring
  have h1 : 0 ≤ {frac_to_lean(lam)} * E z ω := mul_nonneg (by norm_num) hE
  clear_value P; linarith

/-- Exact rational Putinar Positivstellensatz SOS identity (`-Φ_hi - ε(z² + ω²) = S·E + W ≥ 0`). -/
theorem putinar_sos_nonneg (z ω : ℝ) (h : inOmega z ω) :
    0 ≤ {T_expr} := by
  have hE : 0 ≤ {E_expr} := by
    unfold inOmega E L N at h; linarith
  let S : ℝ :=
    {S_sos}
  let W : ℝ :=
    {W_sos}
  have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  have hSE : 0 ≤ S * ({E_expr}) := mul_nonneg hS_nn hE
  have h_id : S * ({E_expr}) + W = {T_expr} := by
    dsimp only [S, W]; ring
  rw [← h_id]
  exact add_nonneg hSE hW_nn

#print axioms omega_denom_pos
#print axioms putinar_sos_nonneg

end {ns}
"""
    os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
    with open(out_path, "w") as f:
        f.write(code)
    return out_path


# ---------------------------------------------------------------------------
# CLI Entry Point
# ---------------------------------------------------------------------------

def main():
    parser = argparse.ArgumentParser(description="Push-Button Generic Projective Rational Lyapunov Verifier & Lean 4 Emitter")
    parser.add_argument("spec_json", nargs="?", default=None, help="Path to JSON network + candidate certificate specification")
    parser.add_argument("--matpower", dest="matpower", default=None, help="Path to MATPOWER .m case file (radial/tree network)")
    parser.add_argument("--pypsa-dir", dest="pypsa_dir", default=None, help="Path to PyPSA CSV directory (buses.csv, lines.csv, generators.csv)")
    parser.add_argument("--emit-lean", dest="emit_lean", default=None, help="Output path for auto-generated Lean 4 certificate")
    parser.add_argument("--eps", type=str, default="1/500", help="Target quadratic decay rate eps (rational string, default 1/500)")
    parser.add_argument("--skip-sos", action="store_true", help="Run S-lemma + falsification only (skip SDP synthesis)")
    args = parser.parse_args()

    if args.matpower or args.pypsa_dir:
        import network_import as ni
        net = ni.parse_matpower_m(args.matpower) if args.matpower else ni.parse_pypsa_dir(args.pypsa_dir)
        print(f"=== Chordal Network Importer: {net['name']} (N={net['n_bus']} buses, |E|={len(net['edges'])} branches) ===")
        synth = ni.synthesize_chordal_network(net)
        dec = synth["decomp"]
        print(f"[CHORDAL] treewidth = {dec['treewidth']}, cliques = {len(dec['cliques'])}, fill_in = {dec['fill_edges']}, is_tree = {dec['is_tree']}")
        print(f"[SYNTH] d = {synth['d']}, w0 = {synth['w0']}, c = {synth['c']}, L_min = {synth['L_lb']} > 0")
        for k, bc in enumerate(synth["branch_certs"]):
            br = bc["branch"]
            print(f"  clique {k}: bus {br['bus']}->parent {br['parent']} | u*={br['u_star']} | G/B={br['G_rat']} | q={bc['q']} | 1D-Deg6 SOS margin={bc['sos']['margin']:.6e}")
        if args.emit_lean:
            out_p = ni.emit_lean_chordal(net, synth, args.emit_lean)
            print(f"[EMITTED LEAN 4] Wrote chordal-sparse certificate to: {out_p}")
        return

    if not args.spec_json:
        parser.error("Provide either spec_json, --matpower <.m>, or --pypsa-dir <dir>")

    with open(args.spec_json) as f:
        data = json.load(f)

    try:
        spec = MicrogridSpec(data)
    except (ValueError, KeyError, TypeError) as exc:
        print(f"[FAIL — INPUT] {exc}")
        sys.exit(5)
    print(f"=== Projective Rational Lyapunov Verifier: {spec.name} (d={spec.d}, model={spec.model}) ===")

    # Stage 1: Exact Rational S-Lemma
    s_res = check_exact_s_lemma(spec)
    if not s_res["ok"]:
        print(f"[FAIL — S-LEMMA] {s_res['reason']}")
        if "x_bad" in s_res:
            print(f"  Counterexample state e_bad = {[round(v, 6) for v in s_res['x_bad']]}")
        sys.exit(2)
    print(f"[PASS — S-LEMMA] Q > 0 exact; L_min = {s_res['L_min']:.6f} > 0; min_face_slack = {s_res['min_face_slack']:.6f} >= 0")

    # Stage 2: Fast Falsification / Counterexample Search
    f_res = search_counterexample(spec, s_res)
    if f_res["counterexample_found"]:
        print(f"[FAIL — COUNTEREXAMPLE FOUND] Phi(e_bad) = {f_res['Phi_bad']:.6e} >= 0 (ratio = {f_res['ratio_bad']:.6e})")
        print(f"  Violating state e_bad = {[round(v, 6) for v in f_res['x_bad']]}")
        sys.exit(3)
    print(f"[PASS — FALSIFICATION] No counterexample found (worst Phi/||e||^2 = {f_res['max_ratio']:.6f} < 0)")

    # Stage 3: Putinar SOS Synthesis + Exact Q Rounding
    if args.skip_sos:
        print("[INFO] Skipping Putinar SOS synthesis (--skip-sos).")
        sys.exit(0)

    eps = to_frac(args.eps)
    sos_res = synthesize_putinar_sos_2d(spec, s_res, eps_decay=eps)
    if not sos_res["ok"]:
        print(f"[FAIL — SOS] {sos_res['reason']}")
        sys.exit(4)
    print(f"[PASS — PUTINAR SOS] Exact rational LDL^T PD & polynomial identity verified! (SDP margin = {sos_res['sdp_margin']:.6e}, eps = {eps})")

    # Stage 4: Lean 4 Code Emission
    if args.emit_lean:
        out_p = emit_lean_2d(spec, s_res, sos_res, args.emit_lean)
        print(f"[EMITTED LEAN 4] Wrote standalone zero-sorry certificate to: {out_p}")


if __name__ == "__main__":
    main()
