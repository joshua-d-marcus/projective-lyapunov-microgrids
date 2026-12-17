#!/usr/bin/env python3
"""
Degree-4 SOS baseline for Benchmarks 1-3 (issue #7).

Searches over quartic Lyapunov candidates
    V4(z) = m2(z)^T (L L^T) m2(z),   z = x - x*,
    m2(z) = (z1, z2, z1^2, z1 z2, z2^2),
with L lower-triangular 5x5 (15 parameters), using
scipy.optimize.differential_evolution with fixed seeds. The objective is the
area of the largest sublevel set {V4 <= c} (connected component containing x*)
that, on a collocation grid,
  (a) contains no grid point outside the safe set S, and
  (b) contains no grid point with |z| >= r0 at which dV4/dt >= -eps.
A candidate is also rejected unless the quadratic part P = G[:2,:2] satisfies
lambda_max(P J + J^T P) < 0 at x* (local decay; mirrors penalty (b) of the
paper's projective synthesis, Section "Systematic Synthesis Methodology").

What this does and does not show:
  * The area is a grid estimate (cell count times cell area) and decay is
    checked only at grid points. Nothing here is a proof; a reported V4 is a
    numerical candidate, not a certificate.
  * Differential evolution is a heuristic. The best area found is a lower
    bound on what degree-4 SOS can achieve under these rules, not the optimum.
  * The best parameters found on the search grid are re-evaluated on a finer
    grid; the fine-grid area is the reported number.
  * As a check that the grid evaluator is comparable with the closed-form
    projective areas used in the paper (eq. area_formula), the same evaluator
    is applied to the paper's projective certificate (Q, w) for each benchmark
    and the result is written next to the closed-form area.

Usage (the committed results/sos_deg4/bench{1,2,3}.json came from the second line):
    python3 scripts/sos_deg4_baseline.py --bench all
    python3 scripts/sos_deg4_baseline.py --bench all --seeds 0,1,2,3 --maxiter 400 \
        --popsize 15 --grid 121 --final-grid 401 --workers 1 --out results/sos_deg4/
Optional: --face-margin m accepts only grid points with slack >= m on every face
of S (default 0, plain S).
"""

import argparse
import json
import math
import os
import platform
import time

import numpy as np
import scipy
from scipy import ndimage
from scipy.optimize import differential_evolution

GAMMA = 1.2

# ============================================================================
# 1. BENCHMARK DEFINITIONS (paper Sections 2, 6, 7; Lean modules cited)
# ============================================================================
_P02 = math.sin(0.7) + 2 * math.sin(0.9) + math.sin(0.2)
_P12 = -math.sin(0.7) + math.sin(0.9) + 2 * math.sin(0.2)


def f_bench1(x1, x2):
    """3-bus lossless first-order ring, eqs. (f1)-(f2); ProjectiveCertificate.lean."""
    s12 = np.sin(x1 - x2)
    return (_P02 - s12 - 2 * np.sin(x1) - np.sin(x2),
            _P12 + s12 - np.sin(x1) - 2 * np.sin(x2))


_PSTAR2 = math.sin(0.9)


def f_bench2(x1, x2):
    """2-bus second-order inverter, M = 1, D = 3/2, B = 1; SecondOrderCertificate.lean."""
    return (x2 + 0.0 * x1, _PSTAR2 - np.sin(x1) - 1.5 * x2)


def _lossy_g1(u1, u2):
    u12 = u1 - u2
    return (3 * np.sin(u1) + 0.4 * np.cos(u1) + np.sin(u2) - 0.4 * np.cos(u2)
            + 2 * np.sin(u12) + 0.8 * np.cos(u12))


def _lossy_g2(u1, u2):
    u12 = u1 - u2
    return (np.sin(u1) - 0.4 * np.cos(u1) + 1.5 * np.sin(u2) - 0.2 * np.cos(u2)
            - 0.5 * np.sin(u12) + 0.2 * np.cos(u12))


_C1 = float(_lossy_g1(0.9, 0.2))
_C2 = float(_lossy_g2(0.9, 0.2))


def f_bench3(x1, x2):
    """3-bus lossy heterogeneous ring, eqs. (lossy_f1)-(lossy_f2); LossyRingCertificate.lean."""
    return (_C1 - _lossy_g1(x1, x2), _C2 - _lossy_g2(x1, x2))


def in_hexagon(x1, x2, g=GAMMA):
    return (np.abs(x1) <= g) & (np.abs(x2) <= g) & (np.abs(x1 - x2) <= g)


def in_box(x1, x2, g=GAMMA):
    return (np.abs(x1) <= g) & (np.abs(x2) <= g)


BENCHMARKS = {
    1: {"name": "Benchmark 1: 3-bus first-order lossless ring",
        "f": f_bench1, "xstar": (0.9, 0.2), "safe": in_hexagon, "area_S": 3 * GAMMA ** 2,
        "r0": 0.01, "paper_sos_area": 1.8544, "paper_sos_pct": 42.93,
        # Paper eq. (params1); closed-form area 2.694767.
        "proj": {"Q": [[0.75, -0.35], [-0.35, 1.5]], "w": [3.0, -0.1], "c": 0.38}},
    2: {"name": "Benchmark 2: 2-bus second-order virtual-inertia inverter",
        "f": f_bench2, "xstar": (0.9, 0.0), "safe": in_box, "area_S": (2 * GAMMA) ** 2,
        "r0": 0.02, "paper_sos_area": 1.5827, "paper_sos_pct": 27.48,
        # Paper eq. (params2); closed-form area 2.461534.
        "proj": {"Q": [[1.0, 0.35], [0.35, 1.9]], "w": [3.1, 0.5], "c": 0.48}},
    3: {"name": "Benchmark 3: 3-bus lossy heterogeneous ring",
        "f": f_bench3, "xstar": (0.9, 0.2), "safe": in_hexagon, "area_S": 3 * GAMMA ** 2,
        "r0": 0.01, "paper_sos_area": 1.9045, "paper_sos_pct": 44.09,
        # Paper eq. (params3); closed-form area 3.3245.
        "proj": {"Q": [[1.0, -0.5], [-0.5, 1.2]], "w": [3.5, -0.9], "c": 0.43}},
}


def jacobian(f, xstar, h=1e-6):
    J = np.zeros((2, 2))
    for j in range(2):
        e = np.zeros(2)
        e[j] = h
        fp = np.array(f(xstar[0] + e[0], xstar[1] + e[1]), dtype=float)
        fm = np.array(f(xstar[0] - e[0], xstar[1] - e[1]), dtype=float)
        J[:, j] = (fp - fm) / (2 * h)
    return J


# ============================================================================
# 2. COLLOCATION GRID AND AREA EVALUATOR
# ============================================================================
class Grid:
    """Uniform n x n grid on [-GAMMA - pad, GAMMA + pad]^2 with precomputed
    z = x - x*, f(x), the monomials m2(z) and g = Dm2(z) f(x)."""

    def __init__(self, bench, n, pad=0.05, face_margin=0.0):
        self.n = n
        lo, hi = -GAMMA - pad, GAMMA + pad
        ax = np.linspace(lo, hi, n)
        self.h = ax[1] - ax[0]
        X1, X2 = np.meshgrid(ax, ax, indexing="ij")
        self.X1, self.X2 = X1, X2
        xs = bench["xstar"]
        z1, z2 = X1 - xs[0], X2 - xs[1]
        self.z1, self.z2 = z1, z2
        F1, F2 = bench["f"](X1, X2)
        self.F1, self.F2 = np.asarray(F1, float), np.asarray(F2, float)
        # Optional face clearance: accept only points with slack >= face_margin.
        self.safe = bench["safe"](X1, X2, GAMMA - face_margin)
        self.r2 = z1 ** 2 + z2 ** 2
        self.ball = self.r2 < bench["r0"] ** 2
        self.idx0 = np.unravel_index(np.argmin(self.r2), self.r2.shape)
        z1f, z2f = z1.ravel(), z2.ravel()
        F1f, F2f = self.F1.ravel(), self.F2.ravel()
        self.m = np.vstack([z1f, z2f, z1f ** 2, z1f * z2f, z2f ** 2])
        # d m2 / dt = Dm2(z) f
        self.g = np.vstack([F1f, F2f, 2 * z1f * F1f, z2f * F1f + z1f * F2f, 2 * z2f * F2f])
        self.J = jacobian(bench["f"], xs)
        self.cell_area = self.h ** 2


def largest_safe_component(V, Vdot, grid, eps=0.0):
    """Largest c such that the connected component (4-neighbour) of {V <= c}
    containing the grid point nearest x* has no bad grid point, where bad means
    outside S, or |z| >= r0 with Vdot >= -eps. Returns (c, mask) or (None, None)."""
    bad = (~grid.safe) | ((~grid.ball) & (Vdot >= -eps))
    if bad[grid.idx0]:
        return None, None
    Vs = np.sort(V.ravel())
    v0 = V[grid.idx0]
    # Below min(V on bad points) no bad point can be in any sublevel set.
    vbad = V[bad].min() if bad.any() else np.inf
    lo = max(int(np.searchsorted(Vs, v0, side="right")) - 1,
             int(np.searchsorted(Vs, vbad, side="left")) - 1)
    hi = Vs.size  # exclusive upper bound on a feasible index

    def comp(k):
        lab, _ = ndimage.label(V <= Vs[k])
        m = lab == lab[grid.idx0]
        return m, not np.any(bad & m)

    m_lo, ok = comp(lo)
    if not ok:
        return None, None
    while hi - lo > 1:
        mid = (lo + hi) // 2
        m_mid, ok = comp(mid)
        if ok:
            lo, m_lo = mid, m_mid
        else:
            hi = mid
    return float(Vs[lo]), m_lo


def unpack_L(theta):
    L = np.zeros((5, 5))
    L[np.tril_indices(5)] = theta
    return L


def eval_V4(L, grid):
    """V4 and dV4/dt on the grid for Gram matrix G = L L^T."""
    y = L.T @ grid.m
    V = np.sum(y * y, axis=0).reshape(grid.n, grid.n)
    Vdot = 2.0 * np.sum(y * (L.T @ grid.g), axis=0).reshape(grid.n, grid.n)
    return V, Vdot


def local_decay_margin(L, J):
    """lambda_max(P J + J^T P) / lambda_max(P) for the quadratic part P of V4."""
    P = (L @ L.T)[:2, :2]
    lp = np.linalg.eigvalsh(P).max()
    if lp <= 0:
        return np.inf
    return float(np.linalg.eigvalsh(P @ J + J.T @ P).max() / lp)


def evaluate(theta, grid, eps=0.0, details=False):
    L = unpack_L(np.asarray(theta, float))
    loc = local_decay_margin(L, grid.J)
    if not loc < 0:
        return (0.0, None) if details else 0.0
    V, Vdot = eval_V4(L, grid)
    c, mask = largest_safe_component(V, Vdot, grid, eps)
    if c is None:
        return (0.0, None) if details else 0.0
    area = float(mask.sum()) * grid.cell_area
    if not details:
        return area
    outer = mask & ~grid.ball
    info = {"c": c, "area": area, "cells": int(mask.sum()),
            "max_vdot_on_set_outside_ball": float(Vdot[outer].max()) if outer.any() else None,
            "local_margin_lambda_max_PJ_JtP_over_lambda_max_P": loc}
    return area, info


# ============================================================================
# 3. PROJECTIVE REFERENCE (same grid evaluator applied to V = N / L)
# ============================================================================
def projective_reference(bench, grid):
    p = bench["proj"]
    Q, w, c = np.array(p["Q"]), np.array(p["w"]), p["c"]
    z1, z2 = grid.z1, grid.z2
    N = Q[0, 0] * z1 ** 2 + 2 * Q[0, 1] * z1 * z2 + Q[1, 1] * z2 ** 2
    Ld = 1.0 - (w[0] * z1 + w[1] * z2)
    gN1 = 2 * (Q[0, 0] * z1 + Q[0, 1] * z2)
    gN2 = 2 * (Q[0, 1] * z1 + Q[1, 1] * z2)
    Phi = Ld * (gN1 * grid.F1 + gN2 * grid.F2) + N * (w[0] * grid.F1 + w[1] * grid.F2)
    # Omega_c = {N <= c L}; the evaluator works on E = N - c L directly.
    detQ = np.linalg.det(Q)
    R2 = c + 0.25 * c * c * float(w @ np.linalg.solve(Q, w))
    closed = math.pi * R2 / math.sqrt(detQ)
    in_omega = (N - c * Ld) <= 0
    grid_area_at_paper_c = float((in_omega & grid.safe).sum()) * grid.cell_area
    # Largest sublevel by the same rule as for V4 (V = N/L on L > 0, +inf elsewhere).
    with np.errstate(divide="ignore", invalid="ignore"):
        V = np.where(Ld > 0, N / Ld, np.inf)
    cg, mask = largest_safe_component(V, np.where(Ld > 0, Phi, np.inf), grid, 0.0)
    return {"Q": p["Q"], "w": p["w"], "c_paper": c,
            "closed_form_area_at_paper_c": closed,
            "grid_area_at_paper_c": grid_area_at_paper_c,
            "grid_largest_c_same_rule": cg,
            "grid_largest_area_same_rule": float(mask.sum()) * grid.cell_area if mask is not None else 0.0}


# ============================================================================
# 4. SEARCH
# ============================================================================
def lyapunov_x0(J, diag_rest=0.05):
    """Warm start: P solving P J + J^T P = -I, quartic block small."""
    from scipy.linalg import solve_continuous_lyapunov
    P = solve_continuous_lyapunov(J.T, -np.eye(2))
    P = P / np.linalg.eigvalsh(P).max()
    L = np.zeros((5, 5))
    L[:2, :2] = np.linalg.cholesky(P)
    for i in range(2, 5):
        L[i, i] = diag_rest
    return L[np.tril_indices(5)]


def make_bounds(bound, diag_min):
    rows, cols = np.tril_indices(5)
    return [(diag_min, bound) if r == c else (-bound, bound) for r, c in zip(rows, cols)]


def run_bench(k, args):
    bench = BENCHMARKS[k]
    t_all = time.time()
    g_search = Grid(bench, args.grid, face_margin=args.face_margin)
    g_final = Grid(bench, args.final_grid, face_margin=args.face_margin)
    bounds = make_bounds(args.bound, args.diag_min)
    x0 = np.clip(lyapunov_x0(g_search.J), [b[0] for b in bounds], [b[1] for b in bounds])
    x0_area = evaluate(x0, g_search, args.eps)
    print(f"\n=== {bench['name']} ===")
    print(f"  grid {args.grid} (h = {g_search.h:.4f}), final grid {args.final_grid} "
          f"(h = {g_final.h:.5f}), r0 = {bench['r0']}, warm-start area = {x0_area:.4f}")
    runs = []
    for seed in args.seeds:
        t0 = time.time()
        res = differential_evolution(
            lambda th: -evaluate(th, g_search, args.eps), bounds,
            seed=seed, maxiter=args.maxiter, popsize=args.popsize, tol=0.0, atol=0.0,
            mutation=(0.5, 1.0), recombination=0.7, polish=False, init="latinhypercube",
            x0=x0 if args.warm_start else None, workers=args.workers,
            updating="deferred" if args.workers != 1 else "immediate")
        area_s = -float(res.fun)
        area_f, info = evaluate(res.x, g_final, args.eps, details=True)
        dt = time.time() - t0
        print(f"  seed {seed}: search-grid area {area_s:.4f}, final-grid area {area_f:.4f} "
              f"({100 * area_f / bench['area_S']:.2f}% of S), nfev {res.nfev}, {dt:.1f}s")
        runs.append({"seed": seed, "search_grid_area": area_s, "final_grid_area": area_f,
                     "final_pct_of_S": 100 * area_f / bench["area_S"],
                     "nfev": int(res.nfev), "nit": int(res.nit), "wall_time_s": dt,
                     "theta": res.x.tolist(), "L": unpack_L(res.x).tolist(),
                     "final_grid_details": info})
    best = max(runs, key=lambda r: r["final_grid_area"])
    proj = projective_reference(bench, Grid(bench, args.final_grid))
    L = np.array(best["L"])
    out = {
        "benchmark": k, "name": bench["name"],
        "model": {"xstar": bench["xstar"], "safe_set": bench["safe"].__name__,
                  "gamma_max": GAMMA, "area_S": bench["area_S"], "r0": bench["r0"],
                  "J_at_xstar": g_search.J.tolist()},
        "candidate_form": "V4(z) = m2(z)^T (L L^T) m2(z), m2 = (z1, z2, z1^2, z1 z2, z2^2), z = x - x*",
        "acceptance_rule": ("connected component of {V4 <= c} containing x* (4-neighbour grid "
                            "connectivity) has no grid point outside S and no grid point with "
                            "|z| >= r0 and dV4/dt >= -eps; lambda_max(P J + J^T P) < 0 for P = G[:2,:2]"),
        "area_method": "cell count of the accepted component times h^2 on the final grid",
        "config": {"seeds": args.seeds, "maxiter": args.maxiter, "popsize": args.popsize,
                   "search_grid": args.grid, "final_grid": args.final_grid, "grid_pad": 0.05,
                   "eps": args.eps, "face_margin": args.face_margin, "bound": args.bound, "diag_min": args.diag_min,
                   "warm_start": args.warm_start, "workers": args.workers,
                   "de": {"strategy": "best1bin", "mutation": [0.5, 1.0], "recombination": 0.7,
                          "tol": 0.0, "polish": False, "init": "latinhypercube"},
                   "python": platform.python_version(), "numpy": np.__version__,
                   "scipy": scipy.__version__},
        "warm_start_search_grid_area": x0_area,
        "runs": runs,
        "best": {"seed": best["seed"], "L": best["L"], "G": (L @ L.T).tolist(),
                 "c": best["final_grid_details"]["c"] if best["final_grid_details"] else None,
                 "area": best["final_grid_area"], "pct_of_S": best["final_pct_of_S"],
                 "grid_decay_margin_max_vdot": (best["final_grid_details"] or {}).get(
                     "max_vdot_on_set_outside_ball")},
        "paper": {"sos_area": bench["paper_sos_area"], "sos_pct": bench["paper_sos_pct"]},
        "projective_reference_same_evaluator": proj,
        "wall_time_s": time.time() - t_all,
        "limits": ("Grid estimate only: decay and containment are checked at grid points, "
                   "not proved. Differential evolution is heuristic; a smaller area than the "
                   "paper's is not evidence that a larger degree-4 SOS set does not exist."),
    }
    print(f"  BEST seed {best['seed']}: area {best['final_grid_area']:.4f} "
          f"({best['final_pct_of_S']:.2f}% of S); paper {bench['paper_sos_area']:.4f} "
          f"({bench['paper_sos_pct']:.2f}%)")
    print(f"  projective check: closed form {proj['closed_form_area_at_paper_c']:.4f}, grid at "
          f"paper c {proj['grid_area_at_paper_c']:.4f}, grid largest same rule "
          f"{proj['grid_largest_area_same_rule']:.4f}")
    os.makedirs(args.out, exist_ok=True)
    path = os.path.join(args.out, f"bench{k}.json")
    with open(path, "w") as fh:
        json.dump(out, fh, indent=2)
    print(f"  wrote {path} ({out['wall_time_s']:.1f}s)")
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--bench", default="all", choices=["1", "2", "3", "all"])
    ap.add_argument("--seeds", default="0,1,2,3", help="comma-separated DE seeds")
    ap.add_argument("--maxiter", type=int, default=400)
    ap.add_argument("--popsize", type=int, default=15)
    ap.add_argument("--grid", type=int, default=121, help="search collocation grid points per axis")
    ap.add_argument("--final-grid", type=int, default=401, help="re-evaluation grid points per axis")
    ap.add_argument("--eps", type=float, default=0.0, help="require dV/dt < -eps off the ball")
    ap.add_argument("--face-margin", type=float, default=0.0,
                    help="shrink S by this slack on every face (0 = plain S)")
    ap.add_argument("--bound", type=float, default=3.0, help="|L_ij| <= bound")
    ap.add_argument("--diag-min", type=float, default=1e-3, help="L_ii >= diag_min (G positive definite)")
    ap.add_argument("--no-warm-start", dest="warm_start", action="store_false")
    ap.add_argument("--workers", type=int, default=1)
    ap.add_argument("--out", default="results/sos_deg4/")
    args = ap.parse_args(argv)
    args.seeds = [int(s) for s in args.seeds.split(",") if s.strip()]
    benches = [1, 2, 3] if args.bench == "all" else [int(args.bench)]
    return [run_bench(k, args) for k in benches]


if __name__ == "__main__":
    main()
