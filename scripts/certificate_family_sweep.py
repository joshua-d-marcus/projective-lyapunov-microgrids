#!/usr/bin/env python3
"""Certificate-family sweep for the generation-trip entry limit (GitHub issue #17).

Question: on the N-1 generation-trip comparison the analytically certified
centred quadratic gives 103.85 ms against 98.09 ms for the Lean-certified
projective envelope.  Which certificate family gives the larger certified
entry limit when the model parameters change?

Quantity compared ("entry limit"), as in scripts/n_minus_1_comparison.py and
scripts/n_minus_1_cct.py: the fault-on trajectory starts at the equilibrium
(z = 0) and the entry limit is the first time it leaves the certified sublevel
set, with 1 model time unit = 100 ms.  It is not a critical clearing time of
the post-fault system; it is the time for which the certificate guarantees
recovery.  The certified area of the same set is also recorded.

Two models are swept.

* ``n1``: the 3-bus lossy ring of NMinus1ContingencyCert.lean (first order,
  state z = (z1, z2), four post-fault modes: intact and each single-line
  outage).  One certificate must work in all four modes.  Baseline: u* =
  (0.5, 0.2), B = 1, G = 0.4, safe region |u1|,|u2| <= 1.2, |u1-u2| <= 1.2,
  damping D = 1.  Generation-trip fault-on path z(t) = -t P1*/D (0.8, 0.3).
  This model has no inertia, so M cannot be swept on it; D only rescales
  time (both entry limits scale by D).
* ``sm2``: the second-order single-machine droop/virtual-inertia model of
  certify_second_order.py (Benchmark 2), with an optional loss term:
  z' = w,  M w' = P* - Pe(d* + z) - D w,  Pe(d) = B sin d + G (1 - cos d).
  Baseline: M = 1, D = 3/2, d* = 0.9, B = 1, G = 0, safe box |d| <= 1.2,
  |w| <= 1.2.  Generation-trip fault-on dynamics as in
  engineering_payoff.py (``b2_fault_reverse``): M w' = -D w - P*.  This is
  where inertia and damping are swept.

Certificate families and evidence standards (all numerical, none Lean-checked
in this script):

* ``quad_sec``: centred quadratic z^T P z <= 1 certified by the secant-polytope
  argument of n_minus_1_comparison.py: each nonlinear edge is replaced by its
  secant slope, the slope range is bounded over the whole safe region, and
  sym(P K) > 0 is imposed at every vertex of the slope box (an SDP, solved
  with cvxpy/CLARABEL).  The slope ranges are computed by dense sampling,
  not by the hand bounds of the paper.
* ``quad_grid``: centred quadratic (w = 0) whose decay is checked on a
  polar grid of the sublevel set plus local maximisation, the falsification
  standard of projective_verify.py.
* ``proj_grid``: projective rational V = z^T Q z / (1 - w^T z) <= c, same
  grid standard.  The projective search is seeded with the best quadratic,
  so under the same standard it cannot lose to quad_grid; the question is
  by how much it wins.

A failed or weak optimisation for one family is not evidence that no better
certificate of that family exists.

Usage:
  python3 scripts/certificate_family_sweep.py               # full sweep
  python3 scripts/certificate_family_sweep.py --baseline    # baseline only
  python3 scripts/certificate_family_sweep.py --procs 2 --out results/family_sweep
"""

import argparse
import csv
import math
import os
import sys
import time
from itertools import product

import numpy as np
from scipy.optimize import brentq, minimize

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import n_minus_1_comparison as n1c  # noqa: E402  (fixed baseline certificates)
import n_minus_1_cct as n1cct  # noqa: E402  (baseline model and path)

MS_PER_UNIT = 100.0
D0_N1 = np.array([0.8, 0.3])  # generation-trip direction used by the repo

# Baseline certificates already in the repository.
H_PAPER = (49.0 / 100.0) * np.array([[1.0, 1.0 / 3.0], [1.0 / 3.0, 1.0]])
N1_PROJ_PAPER = (np.eye(2), np.array([1.5, 0.0]), 0.25)  # NMinus1ContingencyCert.lean
SM2_PROJ_PAPER = (np.array([[1.0, 0.35], [0.35, 1.9]]), np.array([3.1, 0.5]), 0.48)  # Benchmark 2


# ---------------------------------------------------------------------------
# Models
# ---------------------------------------------------------------------------

class N1Model:
    """3-bus lossy ring, four post-fault modes, first order."""

    kind = "n1"
    MODES = ((1, 1, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1))  # (b01, b02, b12)

    def __init__(self, lam=1.0, G=0.4, gmax=1.2, tmax=None, D=1.0, B=1.0):
        self.lam, self.G, self.gmax, self.D, self.B = lam, G, gmax, D, B
        self.tmax = gmax if tmax is None else tmax
        self.u1, self.u2 = 0.5 * lam, 0.2 * lam
        self.d12 = self.u1 - self.u2
        self.p1 = B * (math.sin(self.u1) + math.sin(self.d12)) + G * (
            (1 - math.cos(self.u1)) + (1 - math.cos(self.d12)))
        # Faces a.z <= b of the safe region.
        self.faces = [
            (np.array([1.0, 0.0]), self.gmax - self.u1), (np.array([-1.0, 0.0]), self.gmax + self.u1),
            (np.array([0.0, 1.0]), self.gmax - self.u2), (np.array([0.0, -1.0]), self.gmax + self.u2),
            (np.array([1.0, -1.0]), self.tmax - self.d12), (np.array([-1.0, 1.0]), self.tmax + self.d12),
        ]

    def g(self, d, ds):
        return self.B * (np.sin(d) - np.sin(ds)) + self.G * (np.cos(ds) - np.cos(d))

    def fields(self, z1, z2):
        """List over modes of (f1, f2) arrays."""
        ga = self.g(self.u1 + z1, self.u1)
        gb = self.g(self.u2 + z2, self.u2)
        # Directed tie flows: bus 1 -> 2 is g(d, d*), bus 2 -> 1 is g(-d, -d*), so the loss
        # term has the same sign at both ends (as in NMinus1ContingencyCert.lean).
        d = self.d12 + z1 - z2
        g12 = self.g(d, self.d12)
        g21 = self.g(-d, -self.d12)
        out = []
        for b01, b02, b12 in self.MODES:
            out.append((-(b01 * ga + b12 * g12) / self.D, -(b02 * gb + b12 * g21) / self.D))
        return out

    def fault_path(self, t):
        t = np.asarray(t, dtype=float)
        s = -t * self.p1 / self.D
        return s * D0_N1[0], s * D0_N1[1]

    def ray(self):
        """The fault path is the ray z = -t v; returns v (per unit time)."""
        return (self.p1 / self.D) * D0_N1

    def secant_ranges(self, n=20001):
        """Secant slope ranges over the safe region, by dense sampling with a small margin.

        Returns ground 1 and ground 2 (slope of g), then the tie line's sine part
        B (sin d - sin d*) / h and loss part G (cos d* - cos d) / h separately, since
        bus 1 sends (sine + loss) h and bus 2 sends (loss - sine) h.
        """
        def pad(s):
            span = float(s.max() - s.min())
            return (float(s.min()) - 1e-3 * span - 1e-6, float(s.max()) + 1e-3 * span + 1e-6)

        out = []
        for ds, lim in ((self.u1, self.gmax), (self.u2, self.gmax)):
            d = np.linspace(-lim, lim, n)
            h = d - ds
            with np.errstate(divide="ignore", invalid="ignore"):
                s = self.g(d, ds) / h
            s = np.where(np.abs(h) < 1e-9, self.B * math.cos(ds) + self.G * math.sin(ds), s)
            out.append(pad(s))
        ds = self.d12
        d = np.linspace(-self.tmax, self.tmax, n)
        h = d - ds
        with np.errstate(divide="ignore", invalid="ignore"):
            sig = self.B * (np.sin(d) - math.sin(ds)) / h
            gam = self.G * (math.cos(ds) - np.cos(d)) / h
        small = np.abs(h) < 1e-9
        sig = np.where(small, self.B * math.cos(ds), sig)
        gam = np.where(small, self.G * math.sin(ds), gam)
        out += [pad(sig), pad(gam)]
        return out  # ground 1, ground 2, tie sine, tie loss

    def secant_vertices(self):
        """For each mode, the list of K matrices (z' = -K z) at the vertices of the slope box."""
        (x0, x1), (y0, y1), (s0, s1), (g0, g1) = self.secant_ranges()
        Ks = []
        for b01, b02, b12 in self.MODES:
            for x, y, sg, gm in product((x0, x1) if b01 else (0.0,), (y0, y1) if b02 else (0.0,),
                                        (s0, s1) if b12 else (0.0,), (g0, g1) if b12 else (0.0,)):
                Ks.append(np.array([[x + sg + gm, -(sg + gm)], [gm - sg, y + sg - gm]]) / self.D)
        return Ks

    def label(self):
        return (f"lam={self.lam:g} G={self.G:g} gmax={self.gmax:g} tmax={self.tmax:g} D={self.D:g}")


class SM2Model:
    """Second-order single machine (Benchmark 2 model, optional loss term)."""

    kind = "sm2"

    def __init__(self, M=1.0, D=1.5, dstar=0.9, G=0.0, wd=1.2, ww=1.2, B=1.0):
        self.M, self.D, self.dstar, self.G, self.wd, self.ww, self.B = M, D, dstar, G, wd, ww, B
        self.pstar = self.pe(dstar)
        self.faces = [
            (np.array([1.0, 0.0]), wd - dstar), (np.array([-1.0, 0.0]), wd + dstar),
            (np.array([0.0, 1.0]), ww), (np.array([0.0, -1.0]), ww),
        ]

    def pe(self, d):
        return self.B * np.sin(d) + self.G * (1 - np.cos(d))

    def fields(self, z, w):
        return [(w, (self.pstar - self.pe(self.dstar + z) - self.D * w) / self.M)]

    def fault_path(self, t):
        t = np.asarray(t, dtype=float)
        a = self.D / self.M
        e = -np.expm1(-a * t)  # 1 - exp(-a t)
        w = -(self.pstar / self.D) * e
        z = -(self.pstar / self.D) * (t - e / a)
        return z, w

    def ray(self):
        return None

    def secant_ranges(self, n=20001):
        d = np.linspace(-self.wd, self.wd, n)
        h = d - self.dstar
        with np.errstate(divide="ignore", invalid="ignore"):
            s = (self.pe(d) - self.pstar) / h
        s = np.where(np.abs(h) < 1e-9, self.B * math.cos(self.dstar) + self.G * math.sin(self.dstar), s)
        span = float(s.max() - s.min())
        return [(float(s.min()) - 1e-3 * span - 1e-6, float(s.max()) + 1e-3 * span + 1e-6)]

    def secant_vertices(self):
        (s0, s1), = self.secant_ranges()
        # z' = -K z with K = [[0, -1], [s/M, D/M]]
        return [np.array([[0.0, -1.0], [s / self.M, self.D / self.M]]) for s in (s0, s1)]

    def label(self):
        return (f"M={self.M:g} D={self.D:g} d*={self.dstar:g} G={self.G:g} "
                f"box=({self.wd:g},{self.ww:g})")


def jacobians(model, h=1e-6):
    """Jacobian of each mode's vector field at z = 0 (central differences)."""
    Js = []
    n_modes = len(model.fields(np.zeros(1), np.zeros(1)))
    for m in range(n_modes):
        J = np.zeros((2, 2))
        for j in range(2):
            e = np.zeros(2)
            e[j] = h
            fp = model.fields(np.array([e[0]]), np.array([e[1]]))[m]
            fm = model.fields(np.array([-e[0]]), np.array([-e[1]]))[m]
            J[:, j] = [(fp[0][0] - fm[0][0]) / (2 * h), (fp[1][0] - fm[1][0]) / (2 * h)]
        Js.append(J)
    return Js


# ---------------------------------------------------------------------------
# Certificate geometry: set {N <= c L} with N = z^T Q z, L = 1 - w^T z
# ---------------------------------------------------------------------------

def ellipse(Q, w, c):
    """Return centre z0 and R with set = {(z - z0)^T Q (z - z0) <= R}."""
    Qi = np.linalg.inv(Q)
    z0 = -0.5 * c * Qi @ w
    R = c + 0.25 * c * c * float(w @ Qi @ w)
    return z0, R, Qi


def area(Q, w, c):
    _, R, _ = ellipse(Q, w, c)
    return math.pi * R / math.sqrt(np.linalg.det(Q))


def contained(model, Q, w, c, tol=0.0):
    z0, R, Qi = ellipse(Q, w, c)
    for a, b in model.faces:
        if a @ z0 + math.sqrt(R * float(a @ Qi @ a)) > b - tol:
            return False
    return True


def set_points(Q, w, c, n_theta, n_r):
    z0, R, _ = ellipse(Q, w, c)
    Lc = np.linalg.cholesky(np.linalg.inv(Q))  # Q^{-1} = Lc Lc^T maps unit disk to {x^T Q x <= 1}
    th = np.linspace(0.0, 2 * np.pi, n_theta, endpoint=False)
    r = np.linspace(1.0 / n_r, 1.0, n_r)
    T, Rr = np.meshgrid(th, r)
    u = np.stack([np.cos(T).ravel(), np.sin(T).ravel()]) * Rr.ravel() * math.sqrt(R)
    pts = z0[:, None] + Lc @ u
    return pts[0], pts[1]


def phi_normalised(model, Q, w, z1, z2):
    """max over modes of L^2 dV/dt / |z|^2 at the given points."""
    N = Q[0, 0] * z1 * z1 + 2 * Q[0, 1] * z1 * z2 + Q[1, 1] * z2 * z2
    L = 1.0 - w[0] * z1 - w[1] * z2
    g1 = 2 * (Q[0, 0] * z1 + Q[0, 1] * z2)
    g2 = 2 * (Q[0, 1] * z1 + Q[1, 1] * z2)
    r2 = np.maximum(z1 * z1 + z2 * z2, 1e-14)
    worst = None
    for f1, f2 in model.fields(z1, z2):
        phi = (L * (g1 * f1 + g2 * f2) + N * (w[0] * f1 + w[1] * f2)) / r2
        worst = phi if worst is None else np.maximum(worst, phi)
    return worst


def linear_ok(Js, Q, margin=1e-9):
    for A in Js:
        S = Q @ A + A.T @ Q
        if np.linalg.eigvalsh(S).max() >= -margin:
            return False
    return True


def decay_ok(model, Q, w, c, n_theta=96, n_r=24, refine=False):
    z1, z2 = set_points(Q, w, c, n_theta, n_r)
    phi = phi_normalised(model, Q, w, z1, z2)
    if phi.max() >= 0.0:
        return False
    if not refine:
        return True
    # Local maximisation from the worst grid points (falsification step).
    z0, R, _ = ellipse(Q, w, c)
    Lc = np.linalg.cholesky(np.linalg.inv(Q))
    sR = math.sqrt(R)

    def neg_phi(p):
        rho = 1.0 / (1.0 + math.exp(-p[0]))  # radius fraction in (0, 1)
        u = rho * sR * np.array([math.cos(p[1]), math.sin(p[1])])
        z = z0 + Lc @ u
        return -float(phi_normalised(model, Q, w, np.array([z[0]]), np.array([z[1]]))[0])

    idx = np.argsort(phi)[-12:]
    for k in idx:
        z = np.array([z1[k], z2[k]]) - z0
        u = np.linalg.solve(Lc, z) / sR
        rho = min(max(np.linalg.norm(u), 1e-6), 1 - 1e-9)
        p0 = [math.log(rho / (1 - rho)), math.atan2(u[1], u[0])]
        res = minimize(neg_phi, p0, method="Nelder-Mead", options={"xatol": 1e-9, "fatol": 1e-12, "maxiter": 400})
        if -res.fun >= 0.0:
            return False
    return True


def max_level(model, Q, w, Js, fine=False):
    """Largest c (to bisection accuracy) with the set inside S and decay on it."""
    if not linear_ok(Js, Q):
        return 0.0
    lo, hi = 0.0, 1.0
    while contained(model, Q, w, hi) and hi < 1e6:
        lo, hi = hi, 2 * hi
    for _ in range(50):
        mid = 0.5 * (lo + hi)
        if contained(model, Q, w, mid):
            lo = mid
        else:
            hi = mid
    c_cont = lo
    kw = dict(n_theta=720, n_r=240, refine=True) if fine else {}
    if decay_ok(model, Q, w, c_cont, **kw):
        return c_cont
    lo, hi = 0.0, c_cont
    for _ in range(22 if fine else 14):
        mid = 0.5 * (lo + hi)
        if decay_ok(model, Q, w, mid, **kw):
            lo = mid
        else:
            hi = mid
    return lo


def entry_time(model, Q, w, c):
    """First exit time (model units) of the fault-on path from {N <= c L}."""
    if c <= 0:
        return 0.0
    v = model.ray()
    if v is not None:  # straight ray z = -t v: a t^2 - b t - c = 0 with root > 0
        a = float(v @ Q @ v)
        b = c * float(w @ v)  # on the ray L = 1 + t w.v, so N - cL = a t^2 - b t - c
        return (b + math.sqrt(b * b + 4 * a * c)) / (2 * a)

    def gfun(t):
        z1, z2 = model.fault_path(np.atleast_1d(t))
        N = Q[0, 0] * z1 * z1 + 2 * Q[0, 1] * z1 * z2 + Q[1, 1] * z2 * z2
        L = 1.0 - w[0] * z1 - w[1] * z2
        return N - c * L

    ts = np.linspace(0.0, 20.0, 20001)
    vals = gfun(ts)
    k = np.argmax(vals > 0)
    if vals[k] <= 0:
        return float("inf")
    return brentq(lambda t: float(gfun(t)[0]), ts[k - 1], ts[k], xtol=1e-12)


def safe_exit_time(model):
    """Time at which the fault-on path leaves the safe region: an upper bound on any
    certificate's entry limit (the certified set lies inside the safe region)."""
    ts = np.linspace(0.0, 20.0, 200001)
    z1, z2 = model.fault_path(ts)
    ok = np.ones_like(ts, dtype=bool)
    for a, b in model.faces:
        ok &= a[0] * z1 + a[1] * z2 <= b
    k = np.argmin(ok)
    return float(ts[k]) if not ok[k] else float("inf")


def symmetric_bound_time(model):
    """Upper bound on the entry limit of any centred quadratic: its set is symmetric
    under z -> -z, so it must also contain the reflected path -z(t), which must stay
    in the safe region as well."""
    ts = np.linspace(0.0, 20.0, 200001)
    z1, z2 = model.fault_path(ts)
    ok = np.ones_like(ts, dtype=bool)
    for a, b in model.faces:
        ok &= (a[0] * z1 + a[1] * z2 <= b) & (-(a[0] * z1 + a[1] * z2) <= b)
    k = np.argmin(ok)
    return float(ts[k]) if not ok[k] else float("inf")


def simulate_check(model, Q, w, c, n_pts=32, t_end=20.0):
    """Independent check: from boundary points of the set, integrate each mode and
    confirm V never exceeds c (up to 1e-6 relative) and the state stays in S."""
    from scipy.integrate import solve_ivp
    z1, z2 = set_points(Q, w, c, n_pts, 1)
    n_modes = len(model.fields(np.zeros(1), np.zeros(1)))
    for m in range(n_modes):
        def rhs(t, z, m=m):
            f = model.fields(np.array([z[0]]), np.array([z[1]]))[m]
            return [f[0][0], f[1][0]]
        for p in zip(z1, z2):
            sol = solve_ivp(rhs, [0, t_end], list(p), max_step=0.05, rtol=1e-9, atol=1e-11)
            y1, y2 = sol.y
            N = Q[0, 0] * y1 * y1 + 2 * Q[0, 1] * y1 * y2 + Q[1, 1] * y2 * y2
            L = 1.0 - w[0] * y1 - w[1] * y2
            if np.any(L <= 0) or np.any(N > c * L * (1 + 1e-6) + 1e-12):
                return False
            for a, b in model.faces:
                if np.any(a[0] * y1 + a[1] * y2 > b + 1e-9):
                    return False
    return True


# ---------------------------------------------------------------------------
# Optimisers
# ---------------------------------------------------------------------------

def q_from_params(a, b):
    return np.array([[1.0, a], [a, a * a + math.exp(2 * b)]])


def params_from_q(Q):
    Q = Q / Q[0, 0]
    a = Q[0, 1]
    return [a, 0.5 * math.log(max(Q[1, 1] - a * a, 1e-12))]


def score(objective, model, Q, w, c):
    if objective == "entry":
        return entry_time(model, Q, w, c)
    return area(Q, w, c)


def optimise_grid(model, objective, seeds, projective, maxfev):
    """Nelder-Mead over the shape; the level is set by max_level (grid standard)."""
    Js = jacobians(model)
    best = (-1.0, None)
    cache = {}

    def unpack(p):
        Q = q_from_params(p[0], p[1])
        w = np.array([p[2], p[3]]) if projective else np.zeros(2)
        return Q, w

    def obj(p):
        key = tuple(np.round(p, 10))
        if key in cache:
            return cache[key]
        if abs(p[1]) > 6 or (projective and (abs(p[2]) > 20 or abs(p[3]) > 20)):
            return 1e3
        Q, w = unpack(p)
        c = max_level(model, Q, w, Js)
        val = -score(objective, model, Q, w, c) if c > 0 else 1e3
        cache[key] = val
        return val

    def simplex(p0):
        # scipy's default simplex uses a 0.00025 step for zero entries (e.g. w = 0),
        # which leaves the projective direction unexplored; use fixed steps instead.
        steps = [0.3, 0.3] + ([0.75, 0.75] if projective else [])
        return np.array([p0] + [p0 + np.eye(len(p0))[i] * steps[i] for i in range(len(p0))])

    for Q0, w0 in seeds:
        p0 = np.array(params_from_q(Q0) + ([w0[0], w0[1]] if projective else []), dtype=float)
        res = minimize(obj, p0, method="Nelder-Mead",
                       options={"maxfev": maxfev, "xatol": 1e-4, "fatol": 1e-6,
                                "initial_simplex": simplex(p0)})
        if -res.fun > best[0]:
            best = (-res.fun, res.x)
    if best[1] is not None:  # one restart from the best point (standard Nelder-Mead remedy)
        res = minimize(obj, best[1], method="Nelder-Mead",
                       options={"maxfev": maxfev, "xatol": 1e-4, "fatol": 1e-6,
                                "initial_simplex": simplex(best[1])})
        if -res.fun > best[0]:
            best = (-res.fun, res.x)
    if best[1] is None:
        return None
    # Final validation on the fine grid, for the optimum and for every seed.
    cands = [unpack(best[1])] + [(Q0 / Q0[0, 0], (w0 if projective else np.zeros(2))) for Q0, w0 in seeds]
    out = None
    for Q, w in cands:
        c = max_level(model, Q, w, Js, fine=True)
        if c > 0 and (out is None or score(objective, model, Q, w, c) > out[0]):
            out = (score(objective, model, Q, w, c), (Q, w, c))
    return None if out is None else out[1]


def optimise_secant(model, objective):
    """Best centred quadratic under the secant-polytope LMI standard (SDP in H = P^{-1})."""
    import cvxpy as cp
    Ks = model.secant_vertices()
    H = cp.Variable((2, 2), symmetric=True)
    eps = 1e-6
    cons = [H >> eps * np.eye(2)]
    for K in Ks:
        cons.append(K @ H + H @ K.T >> eps * np.eye(2))
    for a, b in model.faces:
        cons.append(a @ H @ a <= b * b)
    if objective == "entry":
        v = model.ray()
        if v is None:
            return None  # sm2 path is curved: handled by direction search below
        s = cp.Variable()
        cons.append(cp.bmat([[cp.reshape(s, (1, 1), order="C"), v.reshape(1, 2)], [v.reshape(2, 1), H]]) >> 0)
        prob = cp.Problem(cp.Minimize(s), cons)
    else:
        prob = cp.Problem(cp.Maximize(cp.log_det(H)), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception:
        return None
    if prob.status not in ("optimal", "optimal_inaccurate") or H.value is None:
        return None
    return sym_check_secant(model, H.value)


def sym_check_secant(model, Hval):
    """Post-check of a secant certificate; shrink H slightly into strict feasibility."""
    Hval = 0.5 * (Hval + Hval.T)
    for K in model.secant_vertices():
        if np.linalg.eigvalsh(K @ Hval + Hval @ K.T).min() <= 0:
            return None
    scale = min(1.0, min(b * b / float(a @ Hval @ a) for a, b in model.faces))
    Hval = Hval * scale * (1 - 1e-9)
    P = np.linalg.inv(Hval)
    return P, np.zeros(2), 1.0


def optimise_secant_curved(model, objective):
    """sm2 entry objective: maximise entry time over SDP solutions that minimise
    d^T H^{-1} d for a family of directions d (curved fault path)."""
    import cvxpy as cp
    best = None
    Ks = model.secant_vertices()
    for ang in np.linspace(0, np.pi, 37, endpoint=False):
        v = np.array([math.cos(ang), math.sin(ang)])
        H = cp.Variable((2, 2), symmetric=True)
        s = cp.Variable()
        cons = [H >> 1e-6 * np.eye(2)]
        cons += [K @ H + H @ K.T >> 1e-6 * np.eye(2) for K in Ks]
        cons += [a @ H @ a <= b * b for a, b in model.faces]
        cons.append(cp.bmat([[cp.reshape(s, (1, 1), order="C"), v.reshape(1, 2)], [v.reshape(2, 1), H]]) >> 0)
        prob = cp.Problem(cp.Minimize(s), cons)
        try:
            prob.solve(solver=cp.CLARABEL)
        except Exception:
            continue
        if H.value is None:
            continue
        cert = sym_check_secant(model, H.value)
        if cert is None:
            continue
        t = entry_time(model, *cert)
        if best is None or t > best[0]:
            best = (t, cert)
    return None if best is None else best[1]


# ---------------------------------------------------------------------------
# One sweep point
# ---------------------------------------------------------------------------

def run_point(spec):
    kind, varied, params, objectives, budget = spec
    model = N1Model(**params) if kind == "n1" else SM2Model(**params)
    t0 = time.time()
    row = {"model": kind, "varied": varied, "params": model.label()}
    for k in ("lam", "G", "gmax", "tmax", "D", "M", "dstar", "wd", "ww"):
        row[k] = getattr(model, k, "")
    row["P_inj"] = round(float(model.p1 if kind == "n1" else model.pstar), 6)
    row["safe_exit_ms"] = round(MS_PER_UNIT * safe_exit_time(model), 3)
    row["quad_symmetric_bound_ms"] = round(MS_PER_UNIT * symmetric_bound_time(model), 3)
    Js = jacobians(model)
    paper_proj = N1_PROJ_PAPER if kind == "n1" else SM2_PROJ_PAPER

    # Fixed repository certificates at this point (for reference).
    Qp, wp, cp_ = paper_proj
    c_fixed = max_level(model, Qp, wp, Js, fine=True)
    c_fixed = min(c_fixed, cp_)  # never larger than the Lean level
    row["proj_repo_valid_level"] = round(c_fixed, 6)
    row["proj_repo_entry_ms"] = round(MS_PER_UNIT * entry_time(model, Qp, wp, c_fixed), 3)

    for objective in objectives:
        sfx = "" if objective == "entry" else "_areaopt"
        if objective == "entry" and kind == "sm2":
            sec = optimise_secant_curved(model, objective)
        else:
            sec = optimise_secant(model, objective)
        seeds_q = [(np.eye(2), np.zeros(2)), (Qp, np.zeros(2))]
        if sec is not None:
            seeds_q.insert(0, (sec[0], np.zeros(2)))
        qg = optimise_grid(model, objective, seeds_q, projective=False, maxfev=budget)
        seeds_p = [(qg[0], np.zeros(2))] if qg is not None else []
        if qg is not None:  # small tilts of the best quadratic in four directions
            seeds_p += [(qg[0], np.array(dw)) for dw in ((0.5, 0), (-0.5, 0), (0, 0.5), (0, -0.5))]
        seeds_p += [(Qp, wp)]
        if kind == "n1":
            seeds_p.append((np.eye(2), 1.5 * D0_N1 / np.linalg.norm(D0_N1)))
        pg = optimise_grid(model, objective, seeds_p, projective=True, maxfev=budget)
        for name, cert in (("quad_sec", sec), ("quad_grid", qg), ("proj_grid", pg)):
            if cert is None or cert[2] <= 0:
                row[f"{name}_entry_ms{sfx}"] = ""
                row[f"{name}_area{sfx}"] = ""
                if objective == "entry":
                    row[f"{name}_cert"] = ""
                continue
            Q, w, c = cert
            row[f"{name}_entry_ms{sfx}"] = round(MS_PER_UNIT * entry_time(model, Q, w, c), 3)
            row[f"{name}_area{sfx}"] = round(area(Q, w, c), 5)
            if name != "quad_sec":
                row[f"{name}_simcheck{sfx}"] = simulate_check(model, Q, w, c)
            if objective == "entry":
                # Full precision (repr), so a saved certificate re-checks exactly as found.
                row[f"{name}_cert"] = (f"Q=[[{Q[0,0]!r},{Q[0,1]!r}],[{Q[1,0]!r},{Q[1,1]!r}]] "
                                       f"w=[{w[0]!r},{w[1]!r}] c={c!r}")
        # Winner on the best value of each family.
        def val(name):
            x = row[f"{name}_{'entry_ms' if objective == 'entry' else 'area'}{sfx}"]
            return float(x) if x != "" else 0.0
        q_best = max(val("quad_sec"), val("quad_grid"))
        p_best = val("proj_grid")
        tag = "entry" if objective == "entry" else "area"
        if q_best <= 0 and p_best <= 0:
            win = "none"
        elif p_best > 1.005 * q_best:
            win = "projective"
        elif q_best > 1.005 * p_best:
            win = "quadratic"
        else:
            win = "tie(<0.5%)"
        row[f"winner_{tag}"] = win
        row[f"proj_over_quad_{tag}_pct"] = round(100 * (p_best / q_best - 1), 2) if q_best > 0 else ""
    row["seconds"] = round(time.time() - t0, 1)
    return row


def sweep_specs(objectives, budget):
    specs = []
    n1_base = dict(lam=1.0, G=0.4, gmax=1.2, tmax=None, D=1.0)
    specs.append(("n1", "baseline", dict(n1_base)))
    for lam in (0.5, 1.5, 2.0):
        specs.append(("n1", "lam", dict(n1_base, lam=lam)))
    for G in (0.0, 0.2, 0.6, 0.8):
        specs.append(("n1", "G", dict(n1_base, G=G)))
    for gm in (0.9, 1.5):
        specs.append(("n1", "gmax(=tie limit)", dict(n1_base, gmax=gm)))
    for tm in (0.8, 1.6):
        specs.append(("n1", "tie limit", dict(n1_base, tmax=tm)))
    for D in (0.5, 2.0):
        specs.append(("n1", "D", dict(n1_base, D=D)))
    for lam, G in ((0.5, 0.0), (0.5, 0.8), (1.5, 0.0), (1.5, 0.8)):
        specs.append(("n1", "lam x G", dict(n1_base, lam=lam, G=G)))

    sm_base = dict(M=1.0, D=1.5, dstar=0.9, G=0.0, wd=1.2, ww=1.2)
    specs.append(("sm2", "baseline", dict(sm_base)))
    for M in (0.5, 2.0, 4.0):
        specs.append(("sm2", "M", dict(sm_base, M=M)))
    for D in (0.75, 3.0):
        specs.append(("sm2", "D", dict(sm_base, D=D)))
    for ds in (0.3, 0.6):
        specs.append(("sm2", "d*", dict(sm_base, dstar=ds)))
    for G in (0.2, 0.4):
        specs.append(("sm2", "G", dict(sm_base, G=G)))
    for ww in (0.6, 2.4):
        specs.append(("sm2", "omega half-width", dict(sm_base, ww=ww)))
    for wd in (1.05, 1.5):
        specs.append(("sm2", "angle half-width", dict(sm_base, wd=wd)))
    for M, D in ((0.5, 0.75), (4.0, 3.0), (4.0, 0.75)):
        specs.append(("sm2", "M x D", dict(sm_base, M=M, D=D)))
    return [(k, v, p, objectives, budget) for k, v, p in specs]


# ---------------------------------------------------------------------------
# Baseline reproduction
# ---------------------------------------------------------------------------

def baseline_reproduction():
    """Recompute the repository's 98.09 / 103.85 ms with the generic code here."""
    n1c.verify_certificate()  # exact vertex checks of the paper's quadratic
    ref = n1c.entry_limits_ms(n1cct.P1_STAR)
    m = N1Model()
    assert abs(m.p1 - n1cct.P1_STAR) < 1e-12
    # Same vector field as n_minus_1_cct.postfault_ode in every mode.
    rng = np.random.default_rng(0)
    pts = rng.uniform(-0.5, 0.5, size=(50, 2))
    for (b01, b02, b12), (f1, f2) in zip(N1Model.MODES, m.fields(pts[:, 0], pts[:, 1])):
        ode = n1cct.postfault_ode(b01, b02, b12)
        ref_f = np.array([ode(0, p) for p in pts])
        assert np.allclose(ref_f[:, 0], f1) and np.allclose(ref_f[:, 1], f2)
    Qp, wp, cpj = N1_PROJ_PAPER
    t_proj = MS_PER_UNIT * entry_time(m, Qp, wp, cpj)
    t_quad = MS_PER_UNIT * entry_time(m, np.linalg.inv(H_PAPER), np.zeros(2), 1.0)
    Js = jacobians(m)
    proj_ok = contained(m, Qp, wp, cpj) and linear_ok(Js, Qp) and decay_ok(m, Qp, wp, cpj, 720, 240, True)
    quad_ok = (contained(m, np.linalg.inv(H_PAPER), np.zeros(2), 1.0)
               and decay_ok(m, np.linalg.inv(H_PAPER), np.zeros(2), 1.0, 720, 240, True))
    # Paper's quadratic also passes the secant LMI with the sampled slope ranges.
    sec_ok = sym_check_secant(m, H_PAPER) is not None
    return {
        "repo_projective_ms": ref[1], "repo_quadratic_ms": ref[2],
        "generic_projective_ms": t_proj, "generic_quadratic_ms": t_quad,
        "projective_passes_grid_check": proj_ok, "quadratic_passes_grid_check": quad_ok,
        "quadratic_passes_sampled_secant_lmi": sec_ok,
        "secant_ranges": m.secant_ranges(),
    }


def write_outputs(rows, base, out_dir, elapsed):
    os.makedirs(out_dir, exist_ok=True)
    keys = []
    for r in rows:
        for k in r:
            if k not in keys:
                keys.append(k)
    with open(os.path.join(out_dir, "sweep.csv"), "w", newline="") as f:
        wr = csv.DictWriter(f, fieldnames=keys)
        wr.writeheader()
        for r in rows:
            wr.writerow(r)
    lines = ["| model | varied | parameters | safe-region exit ms | centred-quad bound ms | quad_sec ms | quad_grid ms | proj_grid ms "
             "| repo proj ms | winner (entry) | proj vs quad (entry) | max area quad / proj "
             "| winner (area) |",
             "|---|---|---|---|---|---|---|---|---|---|---|---|---|"]
    for r in rows:
        qs = [r.get(k, "") for k in ("quad_sec_area_areaopt", "quad_grid_area_areaopt")]
        qs = [float(x) for x in qs if x != ""]
        qa = max(qs) if qs else ""
        lines.append(
            f"| {r['model']} | {r['varied']} | {r['params']} | {r.get('safe_exit_ms', '')} "
            f"| {r.get('quad_symmetric_bound_ms', '')} | {r.get('quad_sec_entry_ms', '')} "
            f"| {r.get('quad_grid_entry_ms', '')} | {r.get('proj_grid_entry_ms', '')} "
            f"| {r.get('proj_repo_entry_ms', '')} | {r.get('winner_entry', '')} "
            f"| {r.get('proj_over_quad_entry_pct', '')}% "
            f"| {qa} / {r.get('proj_grid_area_areaopt', '')} "
            f"| {r.get('winner_area', '')} |")
    with open(os.path.join(out_dir, "table.md"), "w") as f:
        f.write("\n".join(lines) + "\n")
    with open(os.path.join(out_dir, "baseline.txt"), "w") as f:
        for k, v in base.items():
            f.write(f"{k}: {v}\n")
        f.write(f"sweep wall time: {elapsed:.0f} s\n")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--out", default=os.path.join(os.path.dirname(HERE), "results", "family_sweep"))
    ap.add_argument("--procs", type=int, default=2)
    ap.add_argument("--budget", type=int, default=120, help="Nelder-Mead evaluations per seed (quadratic)")
    ap.add_argument("--objectives", default="entry,area")
    ap.add_argument("--baseline", action="store_true", help="only reproduce the baseline numbers")
    ap.add_argument("--limit", type=int, default=0, help="run only the first N sweep points")
    args = ap.parse_args()

    base = baseline_reproduction()
    for k, v in base.items():
        print(f"{k}: {v}")
    if args.baseline:
        return
    specs = sweep_specs(tuple(args.objectives.split(",")), args.budget)
    if args.limit:
        specs = specs[:args.limit]
    t0 = time.time()
    if args.procs > 1:
        from multiprocessing import Pool
        with Pool(args.procs) as pool:
            rows = []
            for r in pool.imap(run_point, specs):
                print(f"[{time.time() - t0:6.0f} s] {r['model']} {r['params']}: "
                      f"sec={r.get('quad_sec_entry_ms')} qgrid={r.get('quad_grid_entry_ms')} "
                      f"proj={r.get('proj_grid_entry_ms')} -> {r.get('winner_entry')} "
                      f"(area: {r.get('winner_area', '')})", flush=True)
                rows.append(r)
    else:
        rows = []
        for s in specs:
            r = run_point(s)
            print(f"[{time.time() - t0:6.0f} s] {r['model']} {r['params']}: "
                  f"sec={r.get('quad_sec_entry_ms')} qgrid={r.get('quad_grid_entry_ms')} "
                  f"proj={r.get('proj_grid_entry_ms')} -> {r.get('winner_entry')}", flush=True)
            rows.append(r)
    write_outputs(rows, base, args.out, time.time() - t0)
    print(f"wrote {args.out}/sweep.csv, table.md, baseline.txt")


if __name__ == "__main__":
    main()
