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
  python3 scripts/projective_verify.py (--matpower case.m | --pypsa-dir dir) --network-model decoupled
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

def to_frac(val):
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
    # A JSON number is read as the decimal it is written as (shortest repr of the float), so
    # 0.399999 stays 399999/1000000 instead of being rounded to a nearby small fraction.
    return Fraction(repr(float(val)))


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

def _poly_sub(p, q):
    return poly_add(p, poly_scale(q, Fraction(-1)))


def _trig_upper_poly_2d(Cs, Cc, s0, c0):
    """Polynomial upper bound of Cs*(sin(u+z)-sin u) + Cc*(cos(u+z)-cos u) in (z, om), the sum of the
    right-hand sides of SOSReflect.sin_diff_poly_bound and SOSReflect.cos_diff_poly_bound with h = z."""
    sin_d = {(1, 0): c0, (2, 0): -s0 / 2, (3, 0): -c0 / 6}
    cos_d = {(1, 0): -s0, (2, 0): -c0 / 2, (3, 0): s0 / 6}
    out = poly_add(poly_mul(Cs, sin_d), poly_mul(Cc, cos_d))
    for C in (Cs, Cc):
        C2 = poly_mul(C, C)
        out = poly_add(out, poly_scale(C2, Fraction(3, 40000)))
        out = poly_add(out, {(2, 0): Fraction(1, 20000), (4, 0): Fraction(1, 30000), (6, 0): Fraction(1, 96)})
        out = poly_add(out, poly_scale(poly_mul(C2, {(2, 0): Fraction(1)}), Fraction(1, 24) + Fraction(1, 120000)))
    return out


def _round4(x):
    return Fraction(round(x * 10000), 10000)


def synthesize_putinar_sos_2d(spec: MicrogridSpec, s_lemma: dict, eps_decay=Fraction(1, 500)):
    """
    Synthesize an exact rational degree-6 Putinar SOS certificate for the 2D second_order_gfm model
        z' = om,  om' = f_om(z, om) = -(D/M) om - (B/M)(sin(u*+z) - sin u*) - (G/M)(cos u* - cos(u*+z)).
    Phi = A*om + C*f_om with A = L dN/dz + w1 N, C = L dN/dom + w2 N. The sine and cosine terms are bounded
    by the polynomial envelopes of SOSReflect.sin_diff_poly_bound / cos_diff_poly_bound (multipliers
    Cs = -(B/M) C and Cc = (G/M) C, rounded trig constants s0, c0 within 1/10000), giving Phi <= Phi_hi.
    The certificate is  T := -Phi_hi - eps (z^2 + om^2) = S E + W  with S, W SOS. The emitted Lean module
    re-proves every step of this chain against Real.sin / Real.cos.
    """
    if not HAS_CVXPY:
        return {"ok": False, "reason": "cvxpy not installed"}
    if spec.model != "second_order_gfm" or spec.d != 2:
        return {"ok": False, "reason": "Automatic SOS emitter currently supports 2D second_order_gfm specs"}

    u0 = spec.u_star[0]
    if Fraction(int(u0 * 1_000_000), 1_000_000) != u0:
        return {"ok": False, "reason": "equilibrium angle must be a multiple of 1e-6 for the Lean trig bounds"}
    s0_r = _round4(math.sin(float(u0)))
    c0_r = _round4(math.cos(float(u0)))

    q11, q12, q22 = spec.Q[0][0], spec.Q[0][1], spec.Q[1][1]
    w1, w2 = spec.w[0], spec.w[1]
    c = spec.c
    B, G = spec.B, spec.G
    D, M = spec.D_damp[0], spec.M_inertia[0]

    E_poly = {(0, 0): c, (1, 0): -c * w1, (0, 1): -c * w2, (2, 0): -q11, (1, 1): -2 * q12, (0, 2): -q22}
    E_poly = {k: v for k, v in E_poly.items() if v != 0}
    L_poly = {(0, 0): Fraction(1), (1, 0): -w1, (0, 1): -w2}
    N_poly = {(2, 0): q11, (1, 1): 2 * q12, (0, 2): q22}
    dN_dz = {(1, 0): 2 * q11, (0, 1): 2 * q12}
    dN_dom = {(1, 0): 2 * q12, (0, 1): 2 * q22}
    A_poly = poly_add(poly_mul(L_poly, dN_dz), poly_scale(N_poly, w1))
    C_poly = poly_add(poly_mul(L_poly, dN_dom), poly_scale(N_poly, w2))
    Cs = poly_scale(C_poly, -(B / M))
    Cc = poly_scale(C_poly, G / M)

    Phi_hi = poly_add(poly_mul(A_poly, {(0, 1): Fraction(1)}), poly_mul(C_poly, {(0, 1): -(D / M)}))
    Phi_hi = poly_add(Phi_hi, _trig_upper_poly_2d(Cs, Cc, s0_r, c0_r))
    T_poly = _poly_sub(poly_scale(Phi_hi, Fraction(-1)), {(2, 0): eps_decay, (0, 2): eps_decay})
    T_poly = {k: v for k, v in T_poly.items() if v != 0}
    if any(sum(m) > 6 for m in T_poly):
        return {"ok": False, "reason": "internal: envelope degree exceeds 6"}

    vS = [m for m in monomials_up_to(2, 2) if sum(m) >= 1]
    vW = [m for m in monomials_up_to(2, 3) if sum(m) >= 1]
    all_monos = monomials_up_to(2, 6)

    GS = cp.Variable((len(vS), len(vS)), symmetric=True)
    GW = cp.Variable((len(vW), len(vW)), symmetric=True)
    t_margin = cp.Variable()
    coeff_exprs = {m: 0 for m in all_monos}
    for i, mi in enumerate(vW):
        for j, mj in enumerate(vW):
            m = (mi[0] + mj[0], mi[1] + mj[1])
            coeff_exprs[m] = coeff_exprs[m] + GW[i, j]
    for i, mi in enumerate(vS):
        for j, mj in enumerate(vS):
            m_s = (mi[0] + mj[0], mi[1] + mj[1])
            for m_e, v_e in E_poly.items():
                m = (m_s[0] + m_e[0], m_s[1] + m_e[1])
                coeff_exprs[m] = coeff_exprs[m] + float(v_e) * GS[i, j]
    constraints = [GS >> t_margin * np.eye(len(vS)), GW >> t_margin * np.eye(len(vW)), t_margin >= 1e-6]
    for m in all_monos:
        constraints.append(coeff_exprs[m] == float(T_poly.get(m, Fraction(0))))
    prob = cp.Problem(cp.Maximize(t_margin), constraints)
    try:
        prob.solve(solver=cp.CLARABEL, verbose=False)
    except cp.error.SolverError as exc:
        return {"ok": False, "reason": f"SDP solver error: {exc}"}
    if prob.status not in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE) or t_margin.value is None or t_margin.value <= 0:
        return {"ok": False, "reason": f"SDP infeasible or margin <= 0 (status={prob.status})"}

    den = 10000

    def rat(Mv, n):
        Qm = [[Fraction(round(Mv[i, j] * den), den) for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                Qm[i][j] = Qm[j][i] = (Qm[i][j] + Qm[j][i]) / 2
        return Qm

    GS_q = rat(GS.value, len(vS))
    S_poly = {}
    for i, mi in enumerate(vS):
        for j, mj in enumerate(vS):
            m = (mi[0] + mj[0], mi[1] + mj[1])
            S_poly[m] = S_poly.get(m, Fraction(0)) + GS_q[i][j]
    W_target = _poly_sub(T_poly, poly_mul(S_poly, E_poly))
    GW_q = rat(GW.value, len(vW))
    mono_pairs = {}
    for i, mi in enumerate(vW):
        for j, mj in enumerate(vW):
            mono_pairs.setdefault((mi[0] + mj[0], mi[1] + mj[1]), []).append((i, j))
    for m in W_target:
        if W_target[m] != 0 and m not in mono_pairs:
            return {"ok": False, "reason": f"monomial {m} outside the span of the W basis"}
    for m, pairs in mono_pairs.items():
        diff = W_target.get(m, Fraction(0)) - sum(GW_q[i][j] for (i, j) in pairs)
        if diff != 0:
            diag = [p for p in pairs if p[0] == p[1]]
            if diag:
                GW_q[diag[0][0]][diag[0][0]] += diff
            else:
                i0, j0 = pairs[0]
                GW_q[i0][j0] += diff / 2
                GW_q[j0][i0] += diff / 2
    ldlt_S = exact_ldlt(GS_q)
    ldlt_W = exact_ldlt(GW_q)
    if ldlt_S is None or ldlt_W is None:
        return {"ok": False, "reason": "Rounded rational Gram matrix lost strict PD"}
    W_check = {}
    for i, mi in enumerate(vW):
        for j, mj in enumerate(vW):
            m = (mi[0] + mj[0], mi[1] + mj[1])
            W_check[m] = W_check.get(m, Fraction(0)) + GW_q[i][j]
    resid = _poly_sub(poly_add(poly_mul(S_poly, E_poly), W_check), T_poly)
    if any(v != 0 for v in resid.values()):
        return {"ok": False, "reason": "exact identity S*E + W = T failed after rounding"}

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
        "T_poly": T_poly,
        "E_poly": E_poly,
        "Phi_hi": Phi_hi,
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


def _quad_gram(const, lin, quad):
    """3x3 Gram matrix in basis (1, z, om) of const + lin . (z, om) + (z, om)^T quad (z, om)."""
    return [
        [const, lin[0] / 2, lin[1] / 2],
        [lin[0] / 2, quad[0][0], quad[0][1]],
        [lin[1] / 2, quad[1][0], quad[1][1]],
    ]


def _slemma_bound(spec, kind, bound):
    """Find lam > 0 with  (L - bound) - lam*E  (kind 'lo') or  (bound - L) - lam*E  (kind 'hi')
    an exactly positive definite quadratic in (1, z, om). Returns (lam, ldlt) or None."""
    c = spec.c
    w = spec.w
    Q = spec.Q
    for k in range(1, 4000):
        lam = Fraction(k, 400)
        quad = [[lam * Q[i][j] for j in range(2)] for i in range(2)]
        if kind == "lo":
            const = Fraction(1) - bound - lam * c
            lin = [(-1 + lam * c) * w[i] for i in range(2)]
        else:
            const = bound - 1 - lam * c
            lin = [(1 + lam * c) * w[i] for i in range(2)]
        ld = exact_ldlt(_quad_gram(const, lin, quad))
        if ld is not None:
            return lam, ld
    return None


def _eig_bound(Q, kind):
    """Rational q with Q - q I (kind 'lo') or q I - Q (kind 'hi') exactly PD. Returns (q, ldlt)."""
    ev = np.linalg.eigvalsh(np.array([[float(x) for x in r] for r in Q]))
    if kind == "lo":
        q = Fraction(math.floor(ev[0] * 0.98 * 1000), 1000)
        Mx = [[Q[i][j] - (q if i == j else 0) for j in range(2)] for i in range(2)]
    else:
        q = Fraction(math.ceil(ev[-1] * 1.02 * 1000), 1000)
        Mx = [[(q if i == j else 0) - Q[i][j] for j in range(2)] for i in range(2)]
    ld = exact_ldlt(Mx)
    assert q > 0 and ld is not None, f"eigenvalue bound ({kind}) failed"
    return q, ld


def emit_lean_2d(spec: MicrogridSpec, s_lemma: dict, sos: dict, out_path: str):
    """Emit a self-contained Lean 4 module for a 2D second_order_gfm JSON spec.

    The module states the model ODE (`f_net`, with Real.sin / Real.cos), proves the Putinar decay
    bound for the full quotient-rule numerator through the SOSReflect trig envelopes, proves that
    `V_net ∘ φ` has derivative `Vdot_net` along any solution, and concludes forward invariance of
    Ω_c and convergence to the equilibrium for every solution that starts in Ω_c (the solution is
    a hypothesis; existence is not proved here).
    """
    raw = "".join(ch if ch.isalnum() else "_" for ch in spec.name)
    ns = f"DroopMicrogrid.AutoJSONCert_{raw}"
    q11, q12, q22 = spec.Q[0][0], spec.Q[0][1], spec.Q[1][1]
    w1, w2 = spec.w[0], spec.w[1]
    c = spec.c
    B, G = spec.B, spec.G
    D, M = spec.D_damp[0], spec.M_inertia[0]
    u0 = spec.u_star[0]
    s0, c0 = sos["s0_r"], sos["c0_r"]
    eps = sos["eps_decay"]
    F = frac_to_lean

    # Denominator bounds on Ω_c.
    L_lb = Fraction(math.floor(s_lemma["L_min"] * 0.99 * 1000), 1000)
    if L_lb <= 0:
        raise ValueError("denominator lower bound is not positive")
    e_c, R2, Qinv = s_lemma["e_c"], s_lemma["R2"], s_lemma["Qinv"]
    w_Qinv_w = sum(spec.w[i] * sum(Qinv[i][j] * spec.w[j] for j in range(2)) for i in range(2))
    L_max = 1.0 - float(w1 * e_c[0] + w2 * e_c[1]) + math.sqrt(float(R2 * w_Qinv_w))
    L_ub = Fraction(math.ceil(L_max * 1.01 * 1000), 1000)
    lo = _slemma_bound(spec, "lo", L_lb)
    hi = _slemma_bound(spec, "hi", L_ub)
    if lo is None or hi is None:
        raise ValueError("S-lemma multiplier search for the denominator bounds failed")
    lam_lo, ld_lo = lo
    lam_hi, ld_hi = hi
    basis3 = [(0, 0), (1, 0), (0, 1)]
    P_lo = ldlt_to_lean_sos_2d(ld_lo, basis3)
    P_hi = ldlt_to_lean_sos_2d(ld_hi, basis3)

    q_lo, ld_qlo = _eig_bound(spec.Q, "lo")
    q_hi, ld_qhi = _eig_bound(spec.Q, "hi")
    basis2 = [(1, 0), (0, 1)]
    PN_lo = ldlt_to_lean_sos_2d(ld_qlo, basis2)
    PN_hi = ldlt_to_lean_sos_2d(ld_qhi, basis2)
    k_lo = q_lo / L_ub
    k_hi = q_hi / L_lb
    mu = eps / (L_ub * L_ub)

    S_sos = ldlt_to_lean_sos_2d(sos["ldlt_S"], sos["vS"])
    W_sos = ldlt_to_lean_sos_2d(sos["ldlt_W"], sos["vW"])
    T_expr = poly_to_lean_2d(sos["T_poly"])
    E_expr = poly_to_lean_2d(sos["E_poly"])

    L_txt = f"(1 - {F(w1)} * z - {F(w2)} * ω)"
    N_txt = f"({F(q11)} * z ^ 2 + {F(2 * q12)} * z * ω + {F(q22)} * ω ^ 2)"
    A_txt = f"({L_txt} * ({F(2 * q11)} * z + {F(2 * q12)} * ω) + {F(w1)} * {N_txt})"
    C_txt = f"({L_txt} * ({F(2 * q12)} * z + {F(2 * q22)} * ω) + {F(w2)} * {N_txt})"
    Cs_txt = f"(-({F(B / M)}) * {C_txt})"
    Cc_txt = f"({F(G / M)} * {C_txt})"
    a, s, cc = F(u0), F(s0), F(c0)

    def up(Cx, kind):
        if kind == "sin":
            lin = f"{Cx} * ({cc} * z - {s} / 2 * z ^ 2 - {cc} / 6 * z ^ 3)"
        else:
            lin = f"{Cx} * (-{s} * z - {cc} / 2 * z ^ 2 + {s} / 6 * z ^ 3)"
        return (f"({lin} + (3 / 40000 : ℝ) * ({Cx}) ^ 2 + (1 / 20000 : ℝ) * z ^ 2 + (1 / 30000 : ℝ) * z ^ 4 + "
                f"((1 / 24 : ℝ) + (1 / 120000 : ℝ)) * ({Cx}) ^ 2 * z ^ 2 + (1 / 96 : ℝ) * z ^ 6)")

    n_int = int(u0 * 1_000_000)
    if n_int >= 0:
        cos_eq, n_abs = "(by unfold SCALER SCALE; norm_num)", n_int
    else:
        n_abs = -n_int
        cos_eq = (f"(by rw [show {a} = -((({n_abs} : ℤ) : ℝ) / SCALER) by unfold SCALER SCALE; norm_num, "
                  f"Real.cos_neg])")

    code = f"""/-
  Auto-generated by `scripts/projective_verify.py` from a JSON spec.
  Benchmark: {spec.name}

  MODEL (stated below as `f_net`, with the exact rational parameters of the spec):
      dz/dt = ω,
      dω/dt = -(D/M) ω - (B/M) (sin(u* + z) - sin u*) - (G/M) (cos u* - cos(u* + z)),
  with D = {D}, M = {M}, B = {B}, G = {G}, u* = {u0}. The certificate is
  V = N / L with N = e^T Q e, L = 1 - w^T e, on Ω_c = {{c L - N ≥ 0}}, c = {c}.

  PROVED: the full quotient-rule numerator Φ = Ṅ L - N L̇ satisfies Φ ≤ -{eps} (z² + ω²) on Ω_c
  (Putinar SOS plus the SOSReflect sine/cosine envelopes, `phi_le_neg_decay`); `V_net ∘ φ` has
  derivative `Vdot_net` along any solution (`V_net_hasDerivAt`); and every solution that starts in
  Ω_c stays in Ω_c and converges to the equilibrium (`auto_json_roa_theorem`). The solution φ is a
  hypothesis: existence of solutions is not proved here. Safety-face containment of Ω_c is checked
  in exact rational arithmetic by the Python verifier, not in this module.

  Zero `sorry`, zero `native_decide`; axioms audited by `#print axioms` below.
-/
import Mathlib.Tactic
import SinBounds
import CosBounds
import SOSReflect
import SparseSOSReflect
import TrajectoryExistence

namespace {ns}

open Filter Topology DroopMicrogrid.SinBounds DroopMicrogrid.SOSReflect DroopMicrogrid.SparseSOSReflect
open DroopMicrogrid.TrajectoryExistence

attribute [local fun_prop] Real.contDiff_sin Real.contDiff_cos

abbrev RD := Fin 2 → ℝ

/-! ### Model and certificate -/

/-- Shifted frequency dynamics `dω/dt` (with `Real.sin`, `Real.cos`). -/
noncomputable def f_om (z ω : ℝ) : ℝ :=
  -({F(D / M)}) * ω - {F(B / M)} * (Real.sin ({a} + z) - Real.sin {a}) - {F(G / M)} * (Real.cos {a} - Real.cos ({a} + z))

/-- Model vector field `ė = f_net e`, `e = (z, ω)`. -/
noncomputable def f_net (e : RD) : RD := ![e 1, f_om (e 0) (e 1)]

noncomputable def N (z ω : ℝ) : ℝ := {N_txt}
noncomputable def L (z ω : ℝ) : ℝ := {L_txt}
noncomputable def E (z ω : ℝ) : ℝ := {F(c)} * L z ω - N z ω
def inOmega (z ω : ℝ) : Prop := 0 ≤ E z ω

/-- Time derivatives of `N` and `L` along the model. -/
noncomputable def Ndot (z ω : ℝ) : ℝ :=
  ({F(2 * q11)} * z + {F(2 * q12)} * ω) * ω + ({F(2 * q12)} * z + {F(2 * q22)} * ω) * f_om z ω
noncomputable def Ldot (z ω : ℝ) : ℝ := -({F(w1)}) * ω - {F(w2)} * f_om z ω

/-- Full quotient-rule numerator of `d/dt (N / L)`. -/
noncomputable def Phi (z ω : ℝ) : ℝ := Ndot z ω * L z ω - N z ω * Ldot z ω

/-! ### Verified trig constants -/

private lemma sin_bound_of_fp (n : ℤ) (a sr : ℝ) (ha : a = (n : ℝ) / SCALER)
    (hlo : sr - 1 / 10000 ≤ (sinLo n : ℝ) / SCALER)
    (hhi : (sinHi n : ℝ) / SCALER ≤ sr + 1 / 10000) :
    |Real.sin a - sr| ≤ 1 / 10000 := by
  rw [ha, abs_le]; have h1 := sinLo_le_sin n; have h2 := sin_le_sinHi n; constructor <;> linarith

private lemma cos_bound_of_fp (n : ℤ) (hn : 0 ≤ n) (a cr : ℝ) (ha : Real.cos a = Real.cos ((n : ℝ) / SCALER))
    (hlo : cr - 1 / 10000 ≤ (cosLoNonneg n : ℝ) / SCALER)
    (hhi : (cosHiNonneg n : ℝ) / SCALER ≤ cr + 1 / 10000) :
    |Real.cos a - cr| ≤ 1 / 10000 := by
  rw [ha, abs_le]; have h1 := cosLoNonneg_le_cos hn; have h2 := cos_le_cosHiNonneg hn; constructor <;> linarith

private lemma hs0 : |Real.sin {a} - {s}| ≤ 1 / 10000 :=
  sin_bound_of_fp ({n_int}) {a} {s} (by unfold SCALER SCALE; norm_num)
    (by unfold sinLo sinLoNonneg sinHiNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold sinHi sinHiNonneg sinLoNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma hc0 : |Real.cos {a} - {cc}| ≤ 1 / 10000 :=
  cos_bound_of_fp {n_abs} (by norm_num) {a} {cc} {cos_eq}
    (by unfold cosLoNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold cosHiNonneg SCALER SCALE fdiv cdiv; norm_num)

/-! ### Region facts -/

theorem omega_denom_bounds (z ω : ℝ) (h : inOmega z ω) :
    {F(L_lb)} ≤ L z ω ∧ L z ω ≤ {F(L_ub)} := by
  have hE : 0 ≤ E z ω := h
  constructor
  · let P : ℝ := {P_lo}
    have hP : 0 ≤ P := by dsimp only [P]; positivity
    have hid : L z ω - {F(L_lb)} = {F(lam_lo)} * E z ω + P := by dsimp only [P]; unfold E L N; ring
    have h1 : 0 ≤ {F(lam_lo)} * E z ω := mul_nonneg (by norm_num) hE
    clear_value P; linarith
  · let P : ℝ := {P_hi}
    have hP : 0 ≤ P := by dsimp only [P]; positivity
    have hid : {F(L_ub)} - L z ω = {F(lam_hi)} * E z ω + P := by dsimp only [P]; unfold E L N; ring
    have h1 : 0 ≤ {F(lam_hi)} * E z ω := mul_nonneg (by norm_num) hE
    clear_value P; linarith

theorem N_bounds (z ω : ℝ) :
    {F(q_lo)} * (z ^ 2 + ω ^ 2) ≤ N z ω ∧ N z ω ≤ {F(q_hi)} * (z ^ 2 + ω ^ 2) := by
  constructor
  · let P : ℝ := {PN_lo}
    have hP : 0 ≤ P := by dsimp only [P]; positivity
    have hid : N z ω - {F(q_lo)} * (z ^ 2 + ω ^ 2) = P := by dsimp only [P]; unfold N; ring
    clear_value P; linarith
  · let P : ℝ := {PN_hi}
    have hP : 0 ≤ P := by dsimp only [P]; positivity
    have hid : {F(q_hi)} * (z ^ 2 + ω ^ 2) - N z ω = P := by dsimp only [P]; unfold N; ring
    clear_value P; linarith

/-! ### Decay of the full numerator on `Ω_c` -/

set_option maxHeartbeats 1600000 in
theorem phi_le_neg_decay (z ω : ℝ) (h : inOmega z ω) :
    Phi z ω ≤ -{F(eps)} * (z ^ 2 + ω ^ 2) := by
  have hE : 0 ≤ {E_expr} := by
    unfold inOmega E L N at h; linarith
  have hb1 := sin_diff_poly_bound {Cs_txt} {a} z {s} {cc} hs0 hc0
  have hb2 := cos_diff_poly_bound {Cc_txt} {a} z {s} {cc} hs0 hc0
  let S : ℝ :=
    {S_sos}
  let W : ℝ :=
    {W_sos}
  have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  have hSE : 0 ≤ S * ({E_expr}) := mul_nonneg hS_nn hE
  have h_id : S * ({E_expr}) + W = {T_expr} := by
    dsimp only [S, W]; ring
  have hT_nn : 0 ≤ {T_expr} := by rw [← h_id]; exact add_nonneg hSE hW_nn
  have h_alg : {A_txt} * ω + {C_txt} * (-({F(D / M)}) * ω) + {up(Cs_txt, "sin")} + {up(Cc_txt, "cos")} +
      ({T_expr}) = -{F(eps)} * (z ^ 2 + ω ^ 2) := by ring
  have h_lhs : Phi z ω = {A_txt} * ω + {C_txt} * (-({F(D / M)}) * ω) +
      {Cs_txt} * (Real.sin ({a} + z) - Real.sin {a}) + {Cc_txt} * (Real.cos ({a} + z) - Real.cos {a}) := by
    unfold Phi Ndot Ldot f_om N L; ring
  clear_value S W
  linarith only [h_lhs, hb1, hb2, hT_nn, h_alg]

/-! ### Trajectory statements on `RD` -/

noncomputable def N_net (e : RD) : ℝ := N (e 0) (e 1)
noncomputable def L_net (e : RD) : ℝ := L (e 0) (e 1)
noncomputable def V_net (e : RD) : ℝ := N_net e / L_net e
noncomputable def Vdot_net (e : RD) : ℝ := Phi (e 0) (e 1) / (L_net e) ^ 2
def inOmegaNet (e : RD) : Prop := inOmega (e 0) (e 1)

private lemma sumsq2 (e : RD) : (∑ i : Fin 2, (e i) ^ 2) = (e 0) ^ 2 + (e 1) ^ 2 := by
  rw [Fin.sum_univ_two]

theorem V_net_hasDerivAt {{φ : ℝ → RD}} {{t : ℝ}} (hL : 0 < L_net (φ t))
    (h_ode : ∀ i : Fin 2, HasDerivAt (fun s => φ s i) (f_net (φ t) i) t) :
    HasDerivAt (fun s => V_net (φ s)) (Vdot_net (φ t)) t := by
  have h0 : HasDerivAt (fun s => φ s 0) (φ t 1) t := h_ode 0
  have h1 : HasDerivAt (fun s => φ s 1) (f_om (φ t 0) (φ t 1)) t := h_ode 1
  have hN : HasDerivAt (fun s => N_net (φ s)) (Ndot (φ t 0) (φ t 1)) t := by
    have := (((h0.pow 2).const_mul ({F(q11)} : ℝ)).add ((h0.mul h1).const_mul ({F(2 * q12)} : ℝ))).add
      ((h1.pow 2).const_mul ({F(q22)} : ℝ))
    unfold N_net N Ndot
    convert this using 1
    · funext s; ring
    · ring
  have hD : HasDerivAt (fun s => L_net (φ s)) (Ldot (φ t 0) (φ t 1)) t := by
    have := ((hasDerivAt_const t (1 : ℝ)).sub (h0.const_mul ({F(w1)} : ℝ))).sub (h1.const_mul ({F(w2)} : ℝ))
    unfold L_net L Ldot
    convert this using 1
    · ring
  have := hN.div hD (ne_of_gt hL)
  unfold V_net Vdot_net Phi
  convert this using 1

theorem omega_net_iff_sublevel (e : RD) : inOmegaNet e ↔ 0 < L_net e ∧ V_net e ≤ {F(c)} := by
  constructor
  · intro h
    have hL : 0 < L_net e := by have := (omega_denom_bounds _ _ h).1; unfold L_net; linarith
    refine ⟨hL, ?_⟩
    unfold V_net; rw [div_le_iff₀ hL]
    unfold inOmegaNet inOmega E at h; unfold N_net L_net; linarith
  · rintro ⟨hL, hV⟩
    unfold V_net at hV; rw [div_le_iff₀ hL] at hV
    unfold inOmegaNet inOmega E; unfold N_net L_net at hV; linarith

theorem vdot_net_le_neg_decay (e : RD) (h : inOmegaNet e) :
    Vdot_net e ≤ -{F(mu)} * (∑ i : Fin 2, (e i) ^ 2) := by
  have hb := omega_denom_bounds _ _ h
  have hL_pos : 0 < L_net e := by unfold L_net; linarith [hb.1]
  have hL_sq_pos : 0 < (L_net e) ^ 2 := by positivity
  have hL_sq_le : (L_net e) ^ 2 ≤ {F(L_ub * L_ub)} := by unfold L_net; nlinarith [hb.1, hb.2]
  have hPhi := phi_le_neg_decay _ _ h
  rw [sumsq2]
  have hsum_nn : 0 ≤ (e 0) ^ 2 + (e 1) ^ 2 := by positivity
  unfold Vdot_net; rw [div_le_iff₀ hL_sq_pos]
  nlinarith [mul_nonneg (sub_nonneg.2 hL_sq_le) hsum_nn]

theorem auto_json_roa_theorem
    (φ : ℝ → RD)
    (h_cont : Continuous φ)
    (h_ode : ∀ t, 0 ≤ t → inOmegaNet (φ t) → ∀ i : Fin 2, HasDerivAt (fun s => φ s i) (f_net (φ t) i) t)
    (h0 : inOmegaNet (φ 0)) :
    (∀ t, 0 ≤ t → inOmegaNet (φ t)) ∧ Tendsto φ atTop (nhds 0) := by
  have hL_cont : Continuous L_net := by unfold L_net L; fun_prop
  have hN_cont : Continuous N_net := by unfold N_net N; fun_prop
  have h_closed : IsClosed {{e : RD | inOmegaNet e}} := by
    have hc : Continuous (fun e : RD => E (e 0) (e 1)) := by unfold E L N; fun_prop
    exact isClosed_le continuous_const hc
  have hV_cont : ContinuousOn V_net {{e : RD | 0 < L_net e}} :=
    hN_cont.continuousOn.div hL_cont.continuousOn (fun _ hp => ne_of_gt hp)
  have h_lo : ∀ e : RD, inOmegaNet e → {F(k_lo)} * (∑ i : Fin 2, (e i) ^ 2) ≤ V_net e := by
    intro e he
    have hb := omega_denom_bounds _ _ he
    have hNb := (N_bounds (e 0) (e 1)).1
    have hL_pos : 0 < L_net e := by unfold L_net; linarith [hb.1]
    rw [sumsq2]; unfold V_net; rw [le_div_iff₀ hL_pos]
    have hs : 0 ≤ (e 0) ^ 2 + (e 1) ^ 2 := by positivity
    unfold N_net L_net
    nlinarith [mul_le_mul_of_nonneg_left hb.2 hs]
  have h_hi : ∀ e : RD, inOmegaNet e → V_net e ≤ {F(k_hi)} * (∑ i : Fin 2, (e i) ^ 2) := by
    intro e he
    have hb := omega_denom_bounds _ _ he
    have hNb := (N_bounds (e 0) (e 1)).2
    have hL_pos : 0 < L_net e := by unfold L_net; linarith [hb.1]
    rw [sumsq2]; unfold V_net; rw [div_le_iff₀ hL_pos]
    have hs : 0 ≤ (e 0) ^ 2 + (e 1) ^ 2 := by positivity
    unfold N_net L_net
    nlinarith [mul_le_mul_of_nonneg_left hb.1 hs]
  exact sparse_projective_roa_theorem (d := 2)
    (V := V_net) (L := L_net) (Vdot := Vdot_net) (inOmega := inOmegaNet)
    (c := {F(c)}) (κ_lo := {F(k_lo)}) (κ_hi := {F(k_hi)}) (μ := {F(mu)})
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h_closed omega_net_iff_sublevel hL_cont hV_cont h_lo h_hi vdot_net_le_neg_decay
    φ h_cont (fun t ht hΩ => V_net_hasDerivAt ((omega_net_iff_sublevel _).mp hΩ).1 (h_ode t ht hΩ)) h0

theorem omega_net_sumsq_le (e : RD) (h : inOmegaNet e) :
    (∑ i : Fin 2, (e i) ^ 2) ≤ {F(c * L_ub / q_lo)} := by
  have hb := omega_denom_bounds _ _ h
  have hNb := (N_bounds (e 0) (e 1)).1
  have hE : 0 ≤ E (e 0) (e 1) := h
  unfold E at hE
  rw [sumsq2]
  nlinarith [hb.2]

/-- **Existence.** From every point of `Ω_c` the sine/cosine model has a solution for `t ≥ 0`;
it stays in `Ω_c` and converges to the equilibrium (Picard–Lindelöf via `TrajectoryExistence`). -/
theorem auto_json_solution_exists (x₀ : RD) (hx₀ : inOmegaNet x₀) :
    ∃ φ : ℝ → RD, φ 0 = x₀ ∧ Continuous φ ∧
      (∀ t, 0 ≤ t → HasDerivAt φ (f_net (φ t)) t) ∧
      (∀ t, 0 ≤ t → inOmegaNet (φ t)) ∧ Tendsto φ atTop (nhds 0) := by
  have hM : (0 : ℝ) ≤ {F(c * L_ub / q_lo)} := by norm_num
  have hf : ContDiff ℝ 1 (fun e : RD => f_net e) := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i <;> simp [f_net, f_om] <;> fun_prop
  obtain ⟨φ, h0, hc, hφ⟩ := exists_solution_in_omega (inOmega := inOmegaNet)
    (BoxRetract.pi _ (by linarith : (0 : ℝ) ≤ {F(c * L_ub / q_lo)} + 1)) hf
    (fun e he => mem_pi_of_sumsq_le hM (omega_net_sumsq_le e he))
    (fun ψ hψc hψd hψ0 => (auto_json_roa_theorem ψ hψc
      (fun s hs hΩ i => hasDerivAt_pi.1 (hψd s hs hΩ) i) hψ0).1)
    x₀ hx₀
  have hres := auto_json_roa_theorem φ hc (fun s hs _ i => hasDerivAt_pi.1 (hφ s hs).2 i) (h0 ▸ hx₀)
  exact ⟨φ, h0, hc, fun t ht => (hφ t ht).2, hres.1, hres.2⟩

#print axioms omega_denom_bounds
#print axioms phi_le_neg_decay
#print axioms V_net_hasDerivAt
#print axioms vdot_net_le_neg_decay
#print axioms auto_json_roa_theorem
#print axioms auto_json_solution_exists

end {ns}
"""
    os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
    with open(out_path, "w") as f:
        f.write(code)
    return out_path


# ---------------------------------------------------------------------------
# Robust parameter box: decay of the sine/cosine model at every (D, B) in a box
# ---------------------------------------------------------------------------

def emit_lean_robust_box(base: dict, D_lo, D_hi, B_lo, B_hi, out_path: str, module_ns: str,
                         eps_decay=Fraction(1, 500)):
    """Emit a Lean 4 module proving, for the 2D second_order_gfm model of `base` with damping
    D in [D_lo, D_hi] and susceptance B in [B_lo, B_hi], that Phi(D, B) <= -eps |e|^2 on Omega_c and
    the region-of-attraction theorem for every (D, B) in the box. Phi is affine in (D, B), so it equals
    the bilinear interpolation of its four vertex values; each vertex is certified through the
    SOSReflect sine/cosine envelopes exactly as in `emit_lean_2d`."""
    F = frac_to_lean
    specs = {}
    for tag, Dv, Bv in (("00", D_lo, B_lo), ("01", D_lo, B_hi), ("10", D_hi, B_lo), ("11", D_hi, B_hi)):
        d = dict(base)
        d["D"] = [str(Dv), str(Dv)]
        d["B"] = str(Bv)
        sp = MicrogridSpec(d)
        sl = check_exact_s_lemma(sp)
        if not sl["ok"]:
            raise ValueError(f"vertex {tag}: {sl['reason']}")
        so = synthesize_putinar_sos_2d(sp, sl, eps_decay=eps_decay)
        if not so["ok"]:
            raise ValueError(f"vertex {tag}: {so['reason']}")
        specs[tag] = (Dv, Bv, sp, sl, so)
    _, _, sp0, sl0, so0 = specs["00"]
    q11, q12, q22 = sp0.Q[0][0], sp0.Q[0][1], sp0.Q[1][1]
    w1, w2 = sp0.w[0], sp0.w[1]
    c, G, M, u0 = sp0.c, sp0.G, sp0.M_inertia[0], sp0.u_star[0]
    s0, c0 = so0["s0_r"], so0["c0_r"]
    a, s, cc = F(u0), F(s0), F(c0)

    L_lb = Fraction(math.floor(sl0["L_min"] * 0.99 * 1000), 1000)
    e_c, R2, Qinv = sl0["e_c"], sl0["R2"], sl0["Qinv"]
    w_Qinv_w = sum(sp0.w[i] * sum(Qinv[i][j] * sp0.w[j] for j in range(2)) for i in range(2))
    L_max = 1.0 - float(w1 * e_c[0] + w2 * e_c[1]) + math.sqrt(float(R2 * w_Qinv_w))
    L_ub = Fraction(math.ceil(L_max * 1.01 * 1000), 1000)
    lam_lo, ld_lo = _slemma_bound(sp0, "lo", L_lb)
    lam_hi, ld_hi = _slemma_bound(sp0, "hi", L_ub)
    basis3 = [(0, 0), (1, 0), (0, 1)]
    q_lo, ld_qlo = _eig_bound(sp0.Q, "lo")
    q_hi, ld_qhi = _eig_bound(sp0.Q, "hi")
    basis2 = [(1, 0), (0, 1)]
    k_lo, k_hi, mu = q_lo / L_ub, q_hi / L_lb, eps_decay / (L_ub * L_ub)

    L_txt = f"(1 - {F(w1)} * z - {F(w2)} * ω)"
    N_txt = f"({F(q11)} * z ^ 2 + {F(2 * q12)} * z * ω + {F(q22)} * ω ^ 2)"
    A_txt = f"({L_txt} * ({F(2 * q11)} * z + {F(2 * q12)} * ω) + {F(w1)} * {N_txt})"
    C_txt = f"({L_txt} * ({F(2 * q12)} * z + {F(2 * q22)} * ω) + {F(w2)} * {N_txt})"
    Cc_txt = f"({F(G / M)} * {C_txt})"
    E_expr = poly_to_lean_2d(so0["E_poly"])

    def up(Cx, kind):
        if kind == "sin":
            lin = f"{Cx} * ({cc} * z - {s} / 2 * z ^ 2 - {cc} / 6 * z ^ 3)"
        else:
            lin = f"{Cx} * (-{s} * z - {cc} / 2 * z ^ 2 + {s} / 6 * z ^ 3)"
        return (f"({lin} + (3 / 40000 : ℝ) * ({Cx}) ^ 2 + (1 / 20000 : ℝ) * z ^ 2 + (1 / 30000 : ℝ) * z ^ 4 + "
                f"((1 / 24 : ℝ) + (1 / 120000 : ℝ)) * ({Cx}) ^ 2 * z ^ 2 + (1 / 96 : ℝ) * z ^ 6)")

    vertex_lemmas = []
    for tag, (Dv, Bv, sp, sl, so) in specs.items():
        Cs_txt = f"(-({F(Bv / M)}) * {C_txt})"
        T_expr = poly_to_lean_2d(so["T_poly"])
        vertex_lemmas.append(f"""set_option maxHeartbeats 1600000 in
/-- Vertex `D = {Dv}`, `B = {Bv}`: Putinar SOS through the sine/cosine envelopes. -/
theorem phi_le_neg_decay_v{tag} (z ω : ℝ) (h : inOmega z ω) :
    Phi {F(Dv)} {F(Bv)} z ω ≤ -{F(eps_decay)} * (z ^ 2 + ω ^ 2) := by
  have hE : 0 ≤ {E_expr} := by
    unfold inOmega E L N at h; linarith
  have hb1 := sin_diff_poly_bound {Cs_txt} {a} z {s} {cc} hs0 hc0
  have hb2 := cos_diff_poly_bound {Cc_txt} {a} z {s} {cc} hs0 hc0
  let S : ℝ :=
    {ldlt_to_lean_sos_2d(so["ldlt_S"], so["vS"])}
  let W : ℝ :=
    {ldlt_to_lean_sos_2d(so["ldlt_W"], so["vW"])}
  have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  have hSE : 0 ≤ S * ({E_expr}) := mul_nonneg hS_nn hE
  have h_id : S * ({E_expr}) + W = {T_expr} := by
    dsimp only [S, W]; ring
  have hT_nn : 0 ≤ {T_expr} := by rw [← h_id]; exact add_nonneg hSE hW_nn
  have h_alg : {A_txt} * ω + {C_txt} * (-({F(Dv / M)}) * ω) + {up(Cs_txt, "sin")} + {up(Cc_txt, "cos")} +
      ({T_expr}) = -{F(eps_decay)} * (z ^ 2 + ω ^ 2) := by ring
  have h_lhs : Phi {F(Dv)} {F(Bv)} z ω = {A_txt} * ω + {C_txt} * (-({F(Dv / M)}) * ω) +
      {Cs_txt} * (Real.sin ({a} + z) - Real.sin {a}) + {Cc_txt} * (Real.cos ({a} + z) - Real.cos {a}) := by
    unfold Phi Ndot Ldot f_om N L; ring
  clear_value S W
  linarith only [h_lhs, hb1, hb2, hT_nn, h_alg]
""")

    n_int = int(u0 * 1_000_000)
    if n_int >= 0:
        cos_eq, n_abs = "(by unfold SCALER SCALE; norm_num)", n_int
    else:
        n_abs = -n_int
        cos_eq = (f"(by rw [show {a} = -((({n_abs} : ℤ) : ℝ) / SCALER) by unfold SCALER SCALE; norm_num, "
                  f"Real.cos_neg])")
    dl, dh, bl, bh = F(D_lo), F(D_hi), F(B_lo), F(B_hi)
    vl = "\n".join(vertex_lemmas)

    code = f"""/-
  Auto-generated by `scripts/projective_verify.py --robust-box` (issue #8).

  MODEL (stated below as `f_net D B`, for every damping D and susceptance B):
      dz/dt = ω,
      dω/dt = -(D/M) ω - (B/M) (sin(u* + z) - sin u*) - (G/M) (cos u* - cos(u* + z)),
  with M = {M}, G = {G}, u* = {u0} (the model of `examples/gfm_lossy_valid.json`), and the
  uncertainty box D ∈ [{D_lo}, {D_hi}], B ∈ [{B_lo}, {B_hi}]. The certificate V = N / L,
  N = e^T Q e, L = 1 - w^T e, Ω_c = {{c L - N ≥ 0}}, c = {c}, is the same at every parameter.

  PROVED: at each of the four vertices, Φ(D, B) ≤ -{eps_decay} (z² + ω²) on Ω_c for the sine/cosine
  model (Putinar SOS plus the SOSReflect envelopes); because Φ is affine in (D, B), the same bound
  holds at every (D, B) in the box (`phi_box_decay`, via `box2d_convex_decay`); and every solution
  of the model at any such (D, B) that starts in Ω_c stays in Ω_c and converges to the equilibrium
  (`robust_box_roa_theorem`). The solution φ is a hypothesis; existence is not proved here. The
  parameters are constant in time. Safety-face containment of Ω_c is checked in exact rational
  arithmetic by the Python verifier, not in this module.

  Zero `sorry`, zero `native_decide`; axioms audited by `#print axioms` below.
-/
import Mathlib.Tactic
import SinBounds
import CosBounds
import SOSReflect
import SparseSOSReflect
import RobustParameterCert
import TrajectoryExistence

namespace {module_ns}

open Filter Topology DroopMicrogrid.SinBounds DroopMicrogrid.SOSReflect DroopMicrogrid.SparseSOSReflect
open DroopMicrogrid.RobustParameterCert (box2d_convex_decay)
open DroopMicrogrid.TrajectoryExistence

attribute [local fun_prop] Real.contDiff_sin Real.contDiff_cos

abbrev RD := Fin 2 → ℝ

/-! ### Model and certificate -/

noncomputable def f_om (D B z ω : ℝ) : ℝ :=
  -(D / {F(M)}) * ω - (B / {F(M)}) * (Real.sin ({a} + z) - Real.sin {a}) - {F(G / M)} * (Real.cos {a} - Real.cos ({a} + z))

noncomputable def f_net (D B : ℝ) (e : RD) : RD := ![e 1, f_om D B (e 0) (e 1)]

noncomputable def N (z ω : ℝ) : ℝ := {N_txt}
noncomputable def L (z ω : ℝ) : ℝ := {L_txt}
noncomputable def E (z ω : ℝ) : ℝ := {F(c)} * L z ω - N z ω
def inOmega (z ω : ℝ) : Prop := 0 ≤ E z ω

noncomputable def Ndot (D B z ω : ℝ) : ℝ :=
  ({F(2 * q11)} * z + {F(2 * q12)} * ω) * ω + ({F(2 * q12)} * z + {F(2 * q22)} * ω) * f_om D B z ω
noncomputable def Ldot (D B z ω : ℝ) : ℝ := -({F(w1)}) * ω - {F(w2)} * f_om D B z ω
noncomputable def Phi (D B z ω : ℝ) : ℝ := Ndot D B z ω * L z ω - N z ω * Ldot D B z ω

/-! ### Verified trig constants -/

private lemma sin_bound_of_fp (n : ℤ) (a sr : ℝ) (ha : a = (n : ℝ) / SCALER)
    (hlo : sr - 1 / 10000 ≤ (sinLo n : ℝ) / SCALER)
    (hhi : (sinHi n : ℝ) / SCALER ≤ sr + 1 / 10000) :
    |Real.sin a - sr| ≤ 1 / 10000 := by
  rw [ha, abs_le]; have h1 := sinLo_le_sin n; have h2 := sin_le_sinHi n; constructor <;> linarith

private lemma cos_bound_of_fp (n : ℤ) (hn : 0 ≤ n) (a cr : ℝ) (ha : Real.cos a = Real.cos ((n : ℝ) / SCALER))
    (hlo : cr - 1 / 10000 ≤ (cosLoNonneg n : ℝ) / SCALER)
    (hhi : (cosHiNonneg n : ℝ) / SCALER ≤ cr + 1 / 10000) :
    |Real.cos a - cr| ≤ 1 / 10000 := by
  rw [ha, abs_le]; have h1 := cosLoNonneg_le_cos hn; have h2 := cos_le_cosHiNonneg hn; constructor <;> linarith

private lemma hs0 : |Real.sin {a} - {s}| ≤ 1 / 10000 :=
  sin_bound_of_fp ({n_int}) {a} {s} (by unfold SCALER SCALE; norm_num)
    (by unfold sinLo sinLoNonneg sinHiNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold sinHi sinHiNonneg sinLoNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma hc0 : |Real.cos {a} - {cc}| ≤ 1 / 10000 :=
  cos_bound_of_fp {n_abs} (by norm_num) {a} {cc} {cos_eq}
    (by unfold cosLoNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold cosHiNonneg SCALER SCALE fdiv cdiv; norm_num)

/-! ### Region facts -/

theorem omega_denom_bounds (z ω : ℝ) (h : inOmega z ω) :
    {F(L_lb)} ≤ L z ω ∧ L z ω ≤ {F(L_ub)} := by
  have hE : 0 ≤ E z ω := h
  constructor
  · let P : ℝ := {ldlt_to_lean_sos_2d(ld_lo, basis3)}
    have hP : 0 ≤ P := by dsimp only [P]; positivity
    have hid : L z ω - {F(L_lb)} = {F(lam_lo)} * E z ω + P := by dsimp only [P]; unfold E L N; ring
    have h1 : 0 ≤ {F(lam_lo)} * E z ω := mul_nonneg (by norm_num) hE
    clear_value P; linarith
  · let P : ℝ := {ldlt_to_lean_sos_2d(ld_hi, basis3)}
    have hP : 0 ≤ P := by dsimp only [P]; positivity
    have hid : {F(L_ub)} - L z ω = {F(lam_hi)} * E z ω + P := by dsimp only [P]; unfold E L N; ring
    have h1 : 0 ≤ {F(lam_hi)} * E z ω := mul_nonneg (by norm_num) hE
    clear_value P; linarith

theorem N_bounds (z ω : ℝ) :
    {F(q_lo)} * (z ^ 2 + ω ^ 2) ≤ N z ω ∧ N z ω ≤ {F(q_hi)} * (z ^ 2 + ω ^ 2) := by
  constructor
  · let P : ℝ := {ldlt_to_lean_sos_2d(ld_qlo, basis2)}
    have hP : 0 ≤ P := by dsimp only [P]; positivity
    have hid : N z ω - {F(q_lo)} * (z ^ 2 + ω ^ 2) = P := by dsimp only [P]; unfold N; ring
    clear_value P; linarith
  · let P : ℝ := {ldlt_to_lean_sos_2d(ld_qhi, basis2)}
    have hP : 0 ≤ P := by dsimp only [P]; positivity
    have hid : {F(q_hi)} * (z ^ 2 + ω ^ 2) - N z ω = P := by dsimp only [P]; unfold N; ring
    clear_value P; linarith

/-! ### Vertex certificates -/

{vl}
/-! ### Every parameter in the box -/

/-- `Φ` is affine in `(D, B)`, so it equals the bilinear interpolation of the four vertex values. -/
theorem phi_bilinear (D B z ω : ℝ) :
    Phi D B z ω =
      (1 - (D - {dl}) / ({dh} - {dl})) * (1 - (B - {bl}) / ({bh} - {bl})) * Phi {dl} {bl} z ω +
      (1 - (D - {dl}) / ({dh} - {dl})) * ((B - {bl}) / ({bh} - {bl})) * Phi {dl} {bh} z ω +
      ((D - {dl}) / ({dh} - {dl})) * (1 - (B - {bl}) / ({bh} - {bl})) * Phi {dh} {bl} z ω +
      ((D - {dl}) / ({dh} - {dl})) * ((B - {bl}) / ({bh} - {bl})) * Phi {dh} {bh} z ω := by
  unfold Phi Ndot Ldot f_om; ring

theorem phi_box_decay (D B z ω : ℝ) (hD : {dl} ≤ D ∧ D ≤ {dh}) (hB : {bl} ≤ B ∧ B ≤ {bh})
    (h : inOmega z ω) : Phi D B z ω ≤ -{F(eps_decay)} * (z ^ 2 + ω ^ 2) := by
  rw [phi_bilinear]
  apply box2d_convex_decay
  · apply div_nonneg <;> linarith [hD.1]
  · rw [div_le_one (by norm_num)]; linarith [hD.2]
  · apply div_nonneg <;> linarith [hB.1]
  · rw [div_le_one (by norm_num)]; linarith [hB.2]
  · exact phi_le_neg_decay_v00 z ω h
  · exact phi_le_neg_decay_v01 z ω h
  · exact phi_le_neg_decay_v10 z ω h
  · exact phi_le_neg_decay_v11 z ω h

/-! ### Trajectory statements on `RD` -/

noncomputable def N_net (e : RD) : ℝ := N (e 0) (e 1)
noncomputable def L_net (e : RD) : ℝ := L (e 0) (e 1)
noncomputable def V_net (e : RD) : ℝ := N_net e / L_net e
noncomputable def Vdot_net (D B : ℝ) (e : RD) : ℝ := Phi D B (e 0) (e 1) / (L_net e) ^ 2
def inOmegaNet (e : RD) : Prop := inOmega (e 0) (e 1)

private lemma sumsq2 (e : RD) : (∑ i : Fin 2, (e i) ^ 2) = (e 0) ^ 2 + (e 1) ^ 2 := by
  rw [Fin.sum_univ_two]

theorem V_net_hasDerivAt (D B : ℝ) {{φ : ℝ → RD}} {{t : ℝ}} (hL : 0 < L_net (φ t))
    (h_ode : ∀ i : Fin 2, HasDerivAt (fun s => φ s i) (f_net D B (φ t) i) t) :
    HasDerivAt (fun s => V_net (φ s)) (Vdot_net D B (φ t)) t := by
  have h0 : HasDerivAt (fun s => φ s 0) (φ t 1) t := h_ode 0
  have h1 : HasDerivAt (fun s => φ s 1) (f_om D B (φ t 0) (φ t 1)) t := h_ode 1
  have hN : HasDerivAt (fun s => N_net (φ s)) (Ndot D B (φ t 0) (φ t 1)) t := by
    have := (((h0.pow 2).const_mul ({F(q11)} : ℝ)).add ((h0.mul h1).const_mul ({F(2 * q12)} : ℝ))).add
      ((h1.pow 2).const_mul ({F(q22)} : ℝ))
    unfold N_net N Ndot
    convert this using 1
    · funext s; ring
    · ring
  have hD : HasDerivAt (fun s => L_net (φ s)) (Ldot D B (φ t 0) (φ t 1)) t := by
    have := ((hasDerivAt_const t (1 : ℝ)).sub (h0.const_mul ({F(w1)} : ℝ))).sub (h1.const_mul ({F(w2)} : ℝ))
    unfold L_net L Ldot
    convert this using 1
    · ring
  have := hN.div hD (ne_of_gt hL)
  unfold V_net Vdot_net Phi
  convert this using 1

theorem omega_net_iff_sublevel (e : RD) : inOmegaNet e ↔ 0 < L_net e ∧ V_net e ≤ {F(c)} := by
  constructor
  · intro h
    have hL : 0 < L_net e := by have := (omega_denom_bounds _ _ h).1; unfold L_net; linarith
    refine ⟨hL, ?_⟩
    unfold V_net; rw [div_le_iff₀ hL]
    unfold inOmegaNet inOmega E at h; unfold N_net L_net; linarith
  · rintro ⟨hL, hV⟩
    unfold V_net at hV; rw [div_le_iff₀ hL] at hV
    unfold inOmegaNet inOmega E; unfold N_net L_net at hV; linarith

theorem vdot_net_le_neg_decay (D B : ℝ) (hD : {dl} ≤ D ∧ D ≤ {dh}) (hB : {bl} ≤ B ∧ B ≤ {bh})
    (e : RD) (h : inOmegaNet e) :
    Vdot_net D B e ≤ -{F(mu)} * (∑ i : Fin 2, (e i) ^ 2) := by
  have hb := omega_denom_bounds _ _ h
  have hL_pos : 0 < L_net e := by unfold L_net; linarith [hb.1]
  have hL_sq_pos : 0 < (L_net e) ^ 2 := by positivity
  have hL_sq_le : (L_net e) ^ 2 ≤ {F(L_ub * L_ub)} := by unfold L_net; nlinarith [hb.1, hb.2]
  have hPhi := phi_box_decay D B _ _ hD hB h
  rw [sumsq2]
  have hsum_nn : 0 ≤ (e 0) ^ 2 + (e 1) ^ 2 := by positivity
  unfold Vdot_net; rw [div_le_iff₀ hL_sq_pos]
  nlinarith [mul_nonneg (sub_nonneg.2 hL_sq_le) hsum_nn]

/-- **Robust region of attraction.** For every damping `D ∈ [{D_lo}, {D_hi}]` and susceptance
`B ∈ [{B_lo}, {B_hi}]`, every solution of the sine/cosine model that starts in `Ω_c` stays in `Ω_c`
and converges to the equilibrium. -/
theorem robust_box_roa_theorem (D B : ℝ) (hD : {dl} ≤ D ∧ D ≤ {dh}) (hB : {bl} ≤ B ∧ B ≤ {bh})
    (φ : ℝ → RD)
    (h_cont : Continuous φ)
    (h_ode : ∀ t, 0 ≤ t → inOmegaNet (φ t) → ∀ i : Fin 2, HasDerivAt (fun s => φ s i) (f_net D B (φ t) i) t)
    (h0 : inOmegaNet (φ 0)) :
    (∀ t, 0 ≤ t → inOmegaNet (φ t)) ∧ Tendsto φ atTop (nhds 0) := by
  have hL_cont : Continuous L_net := by unfold L_net L; fun_prop
  have hN_cont : Continuous N_net := by unfold N_net N; fun_prop
  have h_closed : IsClosed {{e : RD | inOmegaNet e}} := by
    have hc : Continuous (fun e : RD => E (e 0) (e 1)) := by unfold E L N; fun_prop
    exact isClosed_le continuous_const hc
  have hV_cont : ContinuousOn V_net {{e : RD | 0 < L_net e}} :=
    hN_cont.continuousOn.div hL_cont.continuousOn (fun _ hp => ne_of_gt hp)
  have h_lo : ∀ e : RD, inOmegaNet e → {F(k_lo)} * (∑ i : Fin 2, (e i) ^ 2) ≤ V_net e := by
    intro e he
    have hb := omega_denom_bounds _ _ he
    have hNb := (N_bounds (e 0) (e 1)).1
    have hL_pos : 0 < L_net e := by unfold L_net; linarith [hb.1]
    rw [sumsq2]; unfold V_net; rw [le_div_iff₀ hL_pos]
    have hs : 0 ≤ (e 0) ^ 2 + (e 1) ^ 2 := by positivity
    unfold N_net L_net
    nlinarith [mul_le_mul_of_nonneg_left hb.2 hs]
  have h_hi : ∀ e : RD, inOmegaNet e → V_net e ≤ {F(k_hi)} * (∑ i : Fin 2, (e i) ^ 2) := by
    intro e he
    have hb := omega_denom_bounds _ _ he
    have hNb := (N_bounds (e 0) (e 1)).2
    have hL_pos : 0 < L_net e := by unfold L_net; linarith [hb.1]
    rw [sumsq2]; unfold V_net; rw [div_le_iff₀ hL_pos]
    have hs : 0 ≤ (e 0) ^ 2 + (e 1) ^ 2 := by positivity
    unfold N_net L_net
    nlinarith [mul_le_mul_of_nonneg_left hb.1 hs]
  exact sparse_projective_roa_theorem (d := 2)
    (V := V_net) (L := L_net) (Vdot := Vdot_net D B) (inOmega := inOmegaNet)
    (c := {F(c)}) (κ_lo := {F(k_lo)}) (κ_hi := {F(k_hi)}) (μ := {F(mu)})
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h_closed omega_net_iff_sublevel hL_cont hV_cont h_lo h_hi (vdot_net_le_neg_decay D B hD hB)
    φ h_cont (fun t ht hΩ => V_net_hasDerivAt D B ((omega_net_iff_sublevel _).mp hΩ).1 (h_ode t ht hΩ)) h0

theorem omega_net_sumsq_le (e : RD) (h : inOmegaNet e) :
    (∑ i : Fin 2, (e i) ^ 2) ≤ {F(c * L_ub / q_lo)} := by
  have hb := omega_denom_bounds _ _ h
  have hNb := (N_bounds (e 0) (e 1)).1
  have hE : 0 ≤ E (e 0) (e 1) := h
  unfold E at hE
  rw [sumsq2]
  nlinarith [hb.2]

/-- **Existence.** For every `(D, B)` in the box and every point of `Ω_c`, the sine/cosine model
has a solution for `t ≥ 0`; it stays in `Ω_c` and converges to the equilibrium. -/
theorem robust_box_solution_exists (D B : ℝ) (hD : {dl} ≤ D ∧ D ≤ {dh}) (hB : {bl} ≤ B ∧ B ≤ {bh})
    (x₀ : RD) (hx₀ : inOmegaNet x₀) :
    ∃ φ : ℝ → RD, φ 0 = x₀ ∧ Continuous φ ∧
      (∀ t, 0 ≤ t → HasDerivAt φ (f_net D B (φ t)) t) ∧
      (∀ t, 0 ≤ t → inOmegaNet (φ t)) ∧ Tendsto φ atTop (nhds 0) := by
  have hM : (0 : ℝ) ≤ {F(c * L_ub / q_lo)} := by norm_num
  have hf : ContDiff ℝ 1 (fun e : RD => f_net D B e) := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i <;> simp [f_net, f_om] <;> fun_prop
  obtain ⟨φ, h0, hc, hφ⟩ := exists_solution_in_omega (inOmega := inOmegaNet)
    (BoxRetract.pi _ (by linarith : (0 : ℝ) ≤ {F(c * L_ub / q_lo)} + 1)) hf
    (fun e he => mem_pi_of_sumsq_le hM (omega_net_sumsq_le e he))
    (fun ψ hψc hψd hψ0 => (robust_box_roa_theorem D B hD hB ψ hψc
      (fun s hs hΩ i => hasDerivAt_pi.1 (hψd s hs hΩ) i) hψ0).1)
    x₀ hx₀
  have hres := robust_box_roa_theorem D B hD hB φ hc (fun s hs _ i => hasDerivAt_pi.1 (hφ s hs).2 i) (h0 ▸ hx₀)
  exact ⟨φ, h0, hc, fun t ht => (hφ t ht).2, hres.1, hres.2⟩

#print axioms phi_box_decay
#print axioms V_net_hasDerivAt
#print axioms robust_box_roa_theorem
#print axioms robust_box_solution_exists

end {module_ns}
"""
    os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
    with open(out_path, "w") as f:
        f.write(code)
    return out_path


# ---------------------------------------------------------------------------
# CLI Entry Point
# ---------------------------------------------------------------------------

class _StoreOnce(argparse.Action):
    """Reject repeated options so a later value cannot override an earlier choice."""

    def __call__(self, parser, namespace, values, option_string=None):
        if getattr(namespace, self.dest) is not None:
            parser.error(f"{option_string} may only be specified once")
        if not values:
            parser.error(f"{option_string} requires a nonempty value")
        setattr(namespace, self.dest, values)


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False,
                                     description="Push-Button Generic Projective Rational Lyapunov Verifier & Lean 4 Emitter")
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("spec_json", nargs="?", help="Path to JSON network + candidate certificate specification")
    source.add_argument("--matpower", action=_StoreOnce, help="Path to MATPOWER .m case file (radial/tree network)")
    source.add_argument("--pypsa-dir", action=_StoreOnce, help="Path to PyPSA CSV directory (buses.csv, lines.csv, generators.csv)")
    parser.add_argument("--network-model", action=_StoreOnce, choices=("coupled", "decoupled"),
                        help="Network imports require explicit decoupled surrogate opt-in. Coupled dynamics are unsupported.")
    parser.add_argument("--emit-lean", action=_StoreOnce, help="Output path for auto-generated Lean 4 certificate")
    parser.add_argument("--eps", action=_StoreOnce, help="JSON target quadratic decay rate eps (rational string, default 1/500)")
    parser.add_argument("--skip-sos", action="store_true", help="Run S-lemma + falsification only (skip SDP synthesis)")
    parser.add_argument("--robust-box", action=_StoreOnce,
                        help="D_lo,D_hi,B_lo,B_hi: emit a robust-box Lean module (with --emit-lean) for the spec's model")
    args = parser.parse_args()

    if args.matpower or args.pypsa_dir:
        if args.network_model != "decoupled":
            parser.error("Certification of coupled network dynamics is unsupported. "
                         "Use --network-model decoupled for the normalized per-branch surrogate.")
        if args.skip_sos or args.robust_box is not None or args.eps is not None:
            parser.error("--skip-sos, --robust-box and --eps require a JSON specification")
        print("[WARNING] Using the normalized decoupled per-branch surrogate. "
              "Shared-bus coupling is omitted. Generator and line limits are unchecked.")
        import network_import as ni
        net = ni.parse_matpower_m(args.matpower) if args.matpower else ni.parse_pypsa_dir(args.pypsa_dir)
        print(f"=== Chordal Network Importer: {net['name']} (N={net['n_bus']} buses, |E|={len(net['edges'])} branches) ===")
        synth = ni.synthesize_chordal_network(net, model=args.network_model)
        dec = synth["decomp"]
        print(f"[CHORDAL] treewidth = {dec['treewidth']}, cliques = {len(dec['cliques'])}, fill_in = {dec['fill_edges']}, is_tree = {dec['is_tree']}")
        print(f"[SYNTH] d = {synth['d']}, w0 = {synth['w0']}, c = {synth['c']}, L_min = {synth['L_lb']} > 0")
        for k, bc in enumerate(synth["branch_certs"]):
            br = bc["branch"]
            print(f"  clique {k}: bus {br['bus']}->parent {br['parent']} | u*={br['u_star']} | G/B={br['G_rat']} | q={bc['q']} | 1D-Deg6 SOS margin={bc['sos']['margin']:.6e}")
        if args.emit_lean:
            out_p = ni.emit_lean_chordal(net, synth, args.emit_lean, model=args.network_model)
            print(f"[EMITTED LEAN 4] Wrote chordal-sparse certificate to: {out_p}")
        return

    if not args.spec_json:
        parser.error("spec_json requires a nonempty path")
    if args.network_model is not None:
        parser.error("--network-model requires --matpower or --pypsa-dir")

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

    eps = to_frac(args.eps if args.eps is not None else "1/500")
    if args.robust_box:
        if not args.emit_lean:
            parser.error("--robust-box needs --emit-lean")
        lo_hi = [to_frac(v) for v in args.robust_box.split(",")]
        if len(lo_hi) != 4 or not (lo_hi[0] < lo_hi[1] and lo_hi[2] < lo_hi[3]):
            parser.error("--robust-box expects D_lo,D_hi,B_lo,B_hi with D_lo < D_hi and B_lo < B_hi")
        mod = os.path.splitext(os.path.basename(args.emit_lean))[0]
        out_p = emit_lean_robust_box(data, *lo_hi, args.emit_lean, f"DroopMicrogrid.{mod}", eps_decay=eps)
        print(f"[EMITTED LEAN 4] Wrote robust-box certificate (4 vertex SOS certificates) to: {out_p}")
        return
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
