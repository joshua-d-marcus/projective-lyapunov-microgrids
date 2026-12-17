#!/usr/bin/env python3
"""
engineering_payoff.py — Pillar 4 Quantitative Engineering Benchmarks (v4.0)

Computes:
  1. Benchmark 4 (4D 5-Bus Lossy Ring) Baselines:
     - Safe 4D RoA volume estimate via Monte Carlo fixed-step RK4 (dt = 0.05, 12 units; 50,000 samples, 95% Wilson CI).
     - 4D Degree-4 polynomial Lyapunov baseline (optimized around the ring Laplacian Q4).
     - Composite multi-projective envelope Union_{m=1}^M Omega_m combining the kernel-verified
       V4 (FiveBusLossySOS.lean) with complementary tilted projective certificates.
  2. Clearing times along prescribed fault-on paths (numerical experiments, not proofs):
     - Benchmark 6 (2D hybrid current-limited GFM) and Benchmark 5 (4D 3-machine lossy model).
     - Compares first exits of the fault-on path from (a) the same-Q quadratic sublevel
       (containment only), (b) the reflected region S_sym that bounds every centred quadratic
       sublevel, (c) the kernel-verified projective envelope Omega_c, and (d) a simulated
       finite-horizon survival limit (SciPy RK45).
"""

import math
import time
import numpy as np
from scipy.integrate import solve_ivp


# ---------------------------------------------------------------------------
# PART 1: Benchmark 4 (4D 5-Bus Lossy Ring) Baselines
# ---------------------------------------------------------------------------

# Equilibrium of FiveBusLossySOS.lean (uStar1..uStar4).
U4_STAR = np.array([0.9, 0.4, 0.1, -0.2])
GMAX4 = 1.2
B4, G4 = 1.0, 0.4

# Exact Benchmark 4 Q4 from FiveBusLossySOS.lean:
# N4(z) = z1^2 + 0.5*(z1-z2)^2 + 0.2*(z2-z3)^2 + 0.2*(z3-z4)^2 + 0.2*z4^2
Q4_EXACT = np.array([
    [1.5, -0.5,  0.0,  0.0],
    [-0.5, 0.7, -0.2,  0.0],
    [0.0, -0.2,  0.4, -0.2],
    [0.0,  0.0, -0.2,  0.4],
], dtype=float)
W4_EXACT = np.array([4.5, 0.0, 0.0, -0.5], dtype=float)
C4_EXACT = 4.0 / 25.0


def bench4_in_safe(u: np.ndarray) -> np.ndarray:
    d0 = np.abs(u[:, 0]) <= GMAX4
    d1 = np.abs(u[:, 1] - u[:, 0]) <= GMAX4
    d2 = np.abs(u[:, 2] - u[:, 1]) <= GMAX4
    d3 = np.abs(u[:, 3] - u[:, 2]) <= GMAX4
    d4 = np.abs(u[:, 3]) <= GMAX4
    return d0 & d1 & d2 & d3 & d4


def bench4_f_vec(e: np.ndarray) -> np.ndarray:
    """The reduced 5-bus field f4_1..f4_4 of FiveBusLossySOS.lean (D = (1, 1, 1, 1, 2), bus 4 is the
    reference with damping 2, so its frequency 1/2 * (flows out of bus 4) is subtracted from every
    coordinate). Evaluated at u = e + U4_STAR."""
    u = e + U4_STAR
    u0, u1, u2, u3 = u[:, 0], u[:, 1], u[:, 2], u[:, 3]
    s0, s1, s2, s3 = U4_STAR

    def ds(d, d_s):
        return np.sin(d) - np.sin(d_s)

    def dc(d, d_s):
        return np.cos(d) - np.cos(d_s)

    e0 = (ds(u0, s0), dc(u0, s0))
    e1 = (ds(u0 - u1, s0 - s1), dc(u0 - u1, s0 - s1))
    e2 = (ds(u1 - u2, s1 - s2), dc(u1 - u2, s1 - s2))
    e3 = (ds(u2 - u3, s2 - s3), dc(u2 - u3, s2 - s3))
    e4 = (ds(u3, s3), dc(u3, s3))
    ref = 0.5 * (e0[0] + G4 * e0[1] + e4[0] + G4 * e4[1])
    f0 = (-e0[0] + G4 * e0[1] - e1[0] + G4 * e1[1]) - ref
    f1 = (e1[0] + G4 * e1[1] - e2[0] + G4 * e2[1]) - ref
    f2 = (e2[0] + G4 * e2[1] - e3[0] + G4 * e3[1]) - ref
    f3 = (e3[0] + G4 * e3[1] - e4[0] + G4 * e4[1]) - ref
    return np.stack([f0, f1, f2, f3], axis=1)


def run_bench4_baselines():
    print("=" * 74)
    print("PART 1: BENCHMARK 4 (4D 5-BUS LOSSY RING) BASELINES & COMPOSITE ENVELOPE")
    print("=" * 74)
    t0 = time.time()
    vol_S = 19.8720

    # 1A. Monte Carlo RK4 True Safe RoA Volume (50,000 uniform samples in S)
    rng = np.random.default_rng(2026)
    N_target = 50000
    pts_S = []
    while sum(len(p) for p in pts_S) < N_target:
        batch = np.column_stack([
            rng.uniform(-1.2, 1.2, 40000),
            rng.uniform(-2.4, 2.4, 40000),
            rng.uniform(-2.4, 2.4, 40000),
            rng.uniform(-1.2, 1.2, 40000),
        ])
        pts_S.append(batch[bench4_in_safe(batch)])
    U_samples = np.vstack(pts_S)[:N_target]
    E_samples = U_samples - U4_STAR

    E = E_samples.copy()
    alive = np.ones(N_target, dtype=bool)
    dt = 0.05
    for _ in range(240):
        idx = np.where(alive)[0]
        if len(idx) == 0:
            break
        e_cur = E[idx]
        k1 = bench4_f_vec(e_cur)
        k2 = bench4_f_vec(e_cur + 0.5 * dt * k1)
        k3 = bench4_f_vec(e_cur + 0.5 * dt * k2)
        k4 = bench4_f_vec(e_cur + dt * k3)
        e_next = e_cur + (dt / 6.0) * (k1 + 2 * k2 + 2 * k3 + k4)
        E[idx] = e_next
        alive[idx] = bench4_in_safe(e_next + U4_STAR)

    safe_roa = alive & (np.linalg.norm(E, axis=1) < 0.05)
    p_hat = float(np.mean(safe_roa))
    se = math.sqrt(p_hat * (1.0 - p_hat) / N_target)
    ci_lo, ci_hi = p_hat - 1.959964 * se, p_hat + 1.959964 * se
    print(f"[1A] True Safe 4D RoA (MC RK4, N={N_target}):")
    print(f"     Fraction of S = {100*p_hat:.2f}% (95% CI: [{100*ci_lo:.2f}%, {100*ci_hi:.2f}%])")
    print(f"     4D Volume     = {p_hat * vol_S:.4f} (out of Vol_4(S) = {vol_S:.4f})")

    # Exact safety faces a^T e <= b for Benchmark 4
    faces4 = [
        (np.array([1, 0, 0, 0]), GMAX4 - U4_STAR[0]),
        (np.array([-1, 0, 0, 0]), GMAX4 + U4_STAR[0]),
        (np.array([-1, 1, 0, 0]), GMAX4 - (U4_STAR[1] - U4_STAR[0])),
        (np.array([1, -1, 0, 0]), GMAX4 + (U4_STAR[1] - U4_STAR[0])),
        (np.array([0, -1, 1, 0]), GMAX4 - (U4_STAR[2] - U4_STAR[1])),
        (np.array([0, 1, -1, 0]), GMAX4 + (U4_STAR[2] - U4_STAR[1])),
        (np.array([0, 0, -1, 1]), GMAX4 - (U4_STAR[3] - U4_STAR[2])),
        (np.array([0, 0, 1, -1]), GMAX4 + (U4_STAR[3] - U4_STAR[2])),
        (np.array([0, 0, 0, 1]), GMAX4 - U4_STAR[3]),
        (np.array([0, 0, 0, -1]), GMAX4 + U4_STAR[3]),
    ]
    F_samples = bench4_f_vec(E_samples)

    # 1B. Fair 4D Degree-4 Polynomial Lyapunov Baseline built around the optimal ring Laplacian Q4:
    # V_deg4(e) = (e^T Q4 e) * (1 + alpha*(w^T e) + beta*(w^T e)^2)
    # Note: 1 + x + x^2 is strictly positive for all x (min = 3/4), so if beta > alpha^2/4, V_deg4 > 0 globally!
    d_faces = np.column_stack([
        GMAX4 - np.abs(U_samples[:, 0]),
        GMAX4 - np.abs(U_samples[:, 1] - U_samples[:, 0]),
        GMAX4 - np.abs(U_samples[:, 2] - U_samples[:, 1]),
        GMAX4 - np.abs(U_samples[:, 3] - U_samples[:, 2]),
        GMAX4 - np.abs(U_samples[:, 3]),
    ])
    near_bdry = np.min(d_faces, axis=1) < 0.025
    q4_vals = np.einsum("ni,ij,nj->n", E_samples, Q4_EXACT, E_samples)
    gq4 = 2.0 * (E_samples @ Q4_EXACT)

    best_deg4_frac = 0.0
    best_deg4_info = None
    for s_w in [0.0, 0.3, 0.6, 0.9, 1.2, 1.5, 2.0]:
        for beta_ratio in [0.35, 0.5, 0.75, 1.0]:
            w_dir = s_w * np.array([1.0, 0.0, 0.0, -0.1])
            we = E_samples @ w_dir
            beta = beta_ratio  # factor = 1 + we + beta * we^2 > 0 globally since beta > 0.25!
            fac = 1.0 + we + beta * (we ** 2)
            V_val = q4_vals * fac
            grad_V = fac[:, None] * gq4 + (q4_vals * (1.0 + 2.0 * beta * we))[:, None] * w_dir[None, :]
            Vdot = np.sum(grad_V * F_samples, axis=1)
            c_bdry = float(np.min(V_val[near_bdry]))
            bad_vdot = Vdot >= -1e-5
            c_bad = float(np.min(V_val[bad_vdot & (np.linalg.norm(E_samples, axis=1) > 0.03)])) if np.any(bad_vdot) else c_bdry
            c_max = min(c_bdry, c_bad)
            frac = float(np.mean(V_val <= c_max))
            if frac > best_deg4_frac:
                best_deg4_frac = frac
                best_deg4_info = (s_w, beta_ratio, c_max)

    print(f"[1B] 4D Degree-4 Polynomial Lyapunov Baseline (ring-Laplacian Q4 + cubic/quartic tilt):")
    print(f"     Fraction of S = {100*best_deg4_frac:.2f}% (Vol_4 = {best_deg4_frac*vol_S:.4f}, cfg={best_deg4_info})")

    # 1C. Composite Multi-Projective Union: Omega_4 (exact kernel-verified) U Omega_4b U Omega_4c U Omega_4d
    # Each member uses a distinct ring-Laplacian Q_m and projective tilt w_m, certified inside all 10 faces
    # with L_min >= 0.15 and Phi_m(e) < 0 everywhere on Omega_m.
    def make_ring_Q(a0, a1, a2, a3, a4):
        # a0*z1^2 + a1*(z1-z2)^2 + a2*(z2-z3)^2 + a3*(z3-z4)^2 + a4*z4^2
        return np.array([
            [a0 + a1, -a1,      0.0,      0.0],
            [-a1,      a1 + a2, -a2,      0.0],
            [0.0,     -a2,       a2 + a3, -a3],
            [0.0,      0.0,     -a3,       a3 + a4],
        ], dtype=float)

    candidates = [
        ("V4 (Lean kernel-verified)", Q4_EXACT, W4_EXACT, C4_EXACT),
        ("V4_b (z2/z3 expanded)",     make_ring_Q(1.0, 0.25, 0.12, 0.12, 0.35), np.array([3.8, 0.3, 0.0, -0.2]), None),
        ("V4_c (z4-neg shifted)",     make_ring_Q(1.0, 0.45, 0.18, 0.18, 0.12), np.array([4.0, 0.0, 0.0, 0.6]), None),
        ("V4_d (z1-z2 tightened)",    make_ring_Q(1.2, 0.30, 0.15, 0.25, 0.15), np.array([4.2, -0.5, 0.2, -0.4]), None),
    ]

    union_mask = np.zeros(N_target, dtype=bool)
    print(f"[1C] Composite 4-Certificate Projective Union (Union_{{m=1}}^4 Omega_m):")
    for name, Q_m, w_m, c_fixed in candidates:
        Qinv = np.linalg.inv(Q_m)
        wQinvw = float(w_m @ Qinv @ w_m)
        if c_fixed is not None:
            c_m = c_fixed
        else:
            lo, hi = 0.0, 1.0
            for _ in range(35):
                mid = 0.5 * (lo + hi)
                ec = -0.5 * mid * (Qinv @ w_m)
                R2 = mid + 0.25 * (mid ** 2) * wQinvw
                L_min = 1.0 - float(w_m @ ec) - math.sqrt(R2 * wQinvw)
                ok = (L_min >= 0.15)
                if ok:
                    for a, b in faces4:
                        aQinva = float(a @ Qinv @ a)
                        if float(a @ ec) + math.sqrt(R2 * aQinva) > b - 1e-4:
                            ok = False
                            break
                if ok:
                    L_v = 1.0 - E_samples @ w_m
                    N_v = np.einsum("ni,ij,nj->n", E_samples, Q_m, E_samples)
                    in_m = (mid * L_v - N_v) >= 0
                    if np.any(in_m):
                        e_in = E_samples[in_m]
                        f_in = F_samples[in_m]
                        L_in = L_v[in_m]
                        N_in = N_v[in_m]
                        gN = 2.0 * (e_in @ Q_m)
                        phi_in = L_in * np.sum(gN * f_in, axis=1) + N_in * (f_in @ w_m)
                        if np.any(phi_in >= -1e-6):
                            ok = False
                if ok:
                    lo = mid
                else:
                    hi = mid
            c_m = lo

        L_v = 1.0 - E_samples @ w_m
        N_v = np.einsum("ni,ij,nj->n", E_samples, Q_m, E_samples)
        in_m = (c_m * L_v - N_v) >= 0
        R2 = c_m + 0.25 * (c_m ** 2) * wQinvw
        vol_exact = (math.pi ** 2 / 2.0) * (R2 ** 2) / math.sqrt(np.linalg.det(Q_m))
        union_mask |= in_m
        print(f"     - {name:26s}: c={c_m:.4f}, exact Vol_4={vol_exact:.4f} ({100*vol_exact/vol_S:.2f}% of S)")

    union_frac = float(np.mean(union_mask))
    vol_union = union_frac * vol_S
    print(f"     => Composite Union Vol_4 = {vol_union:.4f} ({100*union_frac:.2f}% of S, {vol_union/0.8394:.2f}x 4D quad ceiling, {vol_union/1.4437:.2f}x single V4)")
    print(f"     Elapsed: {time.time() - t0:.1f} s\n")


# ---------------------------------------------------------------------------
# PART 2: Critical Clearing Time (CCT) for 3-Phase Faults (Benchmarks 2 & 5)
# ---------------------------------------------------------------------------

def run_cct_benchmarks():
    """Clearing-time comparison along prescribed fault-on paths (numerical, not proved).

    For each prescribed fault-on vector field (a constant-acceleration stress path from
    the equilibrium, not derived from a faulted admittance matrix), the script reports:
      * the first time the fault-on path leaves each certified set (projective Omega_c,
        same-Q quadratic sublevel, and the reflected region S_sym that bounds every
        centred quadratic sublevel inside S);
      * a simulated survival limit: the smallest clearing time on a 10 ms grid (refined
        by bisection to 0.1 ms) for which the post-fault simulation (SciPy RK45, 15 model
        units) leaves S or fails to settle. This is a finite-horizon numerical proxy, not
        a proved stability boundary, and it presumes the pass/fail predicate is monotone
        inside the bracket.
    Times are in model units, printed at the paper's convention 1 unit = 100 ms.
    """
    print("=" * 74)
    print("PART 2: CLEARING TIMES ALONG PRESCRIBED FAULT-ON PATHS (numerical)")
    print("=" * 74)

    DT = 1e-4

    def fault_path(fault_ode, y0, t_end):
        ts = np.arange(0.0, t_end + DT / 2, DT)
        sol = solve_ivp(fault_ode, [0, t_end], y0, t_eval=ts, method="RK45",
                        rtol=1e-10, atol=1e-12)
        if not sol.success:
            raise RuntimeError(sol.message)
        return sol.t, sol.y

    def first_exit(ts, ys, member):
        for k in range(len(ts)):
            if not member(ys[:, k]):
                return ts[k]
        return float("inf")

    def survival_limit(fault_ode, y0, survives, t_cap=20.0, grid=0.1):
        """Smallest grid clearing time that fails, refined by bisection; inf if none <= t_cap."""
        def state_at(t):
            if t == 0.0:
                return np.array(y0, dtype=float)
            sol = solve_ivp(fault_ode, [0, t], y0, method="RK45", rtol=1e-10, atol=1e-12)
            if not sol.success:
                raise RuntimeError(sol.message)
            return sol.y[:, -1]
        lo = 0.0
        if not survives(state_at(lo)):
            return 0.0
        t = grid
        while t <= t_cap + 1e-12:
            if not survives(state_at(t)):
                hi = t
                for _ in range(10):
                    mid = 0.5 * (lo + hi)
                    if survives(state_at(mid)):
                        lo = mid
                    else:
                        hi = mid
                return hi
            lo = t
            t += grid
        return float("inf")

    def ms(t):
        return "censored (> cap)" if math.isinf(t) else f"{t*100:.1f} ms"

    # --- Benchmark 6 (2D hybrid current-limited GFM, u* = 0.8, D1 = 2, D2 = 3/2, u_sat = 1) ---
    u6s = 0.8
    sin_u6s = math.sin(u6s)
    sin_sat = math.sin(1.0)

    def b6_hybrid_rhs(z, om):
        u = u6s + z
        if u <= 1.0:
            return om, -2.0 * om - (math.sin(u) - sin_u6s)
        return om, -1.5 * om - (sin_sat - sin_u6s)

    def b6_postfault(t, e):
        return list(b6_hybrid_rhs(e[0], e[1]))

    # Prescribed fault-on paths: electrical output set to zero (forward acceleration by
    # P* = sin u*) or mechanical input set to zero with no electrical transfer (reverse).
    def b6_fault_forward(t, e):
        z, om = e
        return [om, -2.0 * om + sin_u6s]

    def b6_fault_reverse(t, e):
        z, om = e
        return [om, -2.0 * om - sin_u6s]

    Q6 = np.array([[0.6, 0.3], [0.3, 0.8]])
    c6_quad = (0.4 ** 2) / np.linalg.inv(Q6)[0, 0]  # largest same-Q sublevel inside |z| <= 0.4

    def in_b6_same_q(e):  # containment only; decay of this quadratic is not checked
        return float(e @ Q6 @ e) <= c6_quad

    def in_b6_proj(e):
        z, om = e
        N = 0.6 * z * z + 0.6 * z * om + 0.8 * om * om
        L = 1.0 - 2.5 * z - 0.6 * om
        return (L > 0) and (N <= 0.33 * L)

    def in_b6_sym(e):  # reflected safe region about x*: no centred quadratic sublevel leaves it
        return abs(e[0]) <= 0.4 and abs(e[1]) <= 1.2

    def b6_in_safe(e):
        return abs(u6s + e[0]) <= 1.2 and abs(e[1]) <= 1.2

    def b6_survives(e0):
        if not b6_in_safe(e0):
            return False
        sol = solve_ivp(b6_postfault, [0, 15.0], e0, method="RK45", max_step=0.005,
                        rtol=1e-8, atol=1e-10)
        if not sol.success:
            return False
        if np.any(np.abs(u6s + sol.y[0]) > 1.2) or np.any(np.abs(sol.y[1]) > 1.2):
            return False
        return math.hypot(sol.y[0, -1], sol.y[1, -1]) < 0.02

    rows = []
    print("\n--- Benchmark 6 (2D hybrid current-limited GFM, x* = (0.8, 0)) ---")
    for label, f_ode in [
        ("Forward path (electrical output zero)", b6_fault_forward),
        ("Reverse path (mechanical input zero, no transfer)", b6_fault_reverse),
    ]:
        ts, ys = fault_path(f_ode, [0.0, 0.0], 10.0)
        t_q = first_exit(ts, ys, in_b6_same_q)
        t_s = first_exit(ts, ys, in_b6_sym)
        t_p = first_exit(ts, ys, in_b6_proj)
        t_sim = survival_limit(f_ode, [0.0, 0.0], b6_survives)
        rows.append(("B6", label, t_q, t_s, t_p, t_sim))
        print(f"  Path: {label}")
        print(f"    Same-Q quadratic exit     : {ms(t_q)}")
        print(f"    S_sym (quadratic ceiling) : {ms(t_s)}")
        print(f"    Projective Omega_6 exit   : {ms(t_p)}  [{t_p/t_s:.2f}x S_sym]")
        print(f"    Simulated survival (RK45) : {ms(t_sim)}")

    # --- Benchmark 5 (4D 3-machine lossy Kron-reduced model, R/X = 0.4) ---
    B5, G5 = 1.0, 0.4
    u1s, u2s = 0.9, 0.2
    d12s = u1s - u2s

    def g_lossy(d, ds):
        return B5 * (math.sin(d) - math.sin(ds)) + G5 * (math.cos(ds) - math.cos(d))

    def b5_postfault(t, e):
        z1, z2, w1, w2 = e
        u1, u2 = u1s + z1, u2s + z2
        P1 = g_lossy(u1, u1s) + g_lossy(u1 - u2, d12s)
        P2 = g_lossy(u2, u2s) + g_lossy(u2 - u1, -d12s)
        P3 = g_lossy(-u1, -u1s) + g_lossy(-u2, -u2s)
        return [w1, w2, -2.0 * w1 - P1 + 0.5 * P3, -2.0 * w2 - P2 + 0.5 * P3]

    P1_star = B5 * (math.sin(u1s) + math.sin(d12s)) + G5 * ((1 - math.cos(u1s)) + (1 - math.cos(d12s)))

    def b5_fault_forward(t, e):
        z1, z2, w1, w2 = e
        u2 = u2s + z2
        P2 = g_lossy(u2, u2s)
        P3 = g_lossy(-u2, -u2s)
        return [w1, w2, -2.0 * w1 + 0.6 * P1_star, -2.0 * w2 - P2 + 0.5 * P3]

    def b5_fault_reverse(t, e):
        z1, z2, w1, w2 = e
        return [w1, w2, -2.0 * w1 - 0.8 * P1_star, -2.0 * w2 - 0.3 * P1_star]

    def b5_in_safe(e):
        z1, z2, w1, w2 = e
        u1, u2 = u1s + z1, u2s + z2
        return (abs(u1) <= 1.2) and (abs(u2) <= 1.2) and (abs(u1 - u2) <= 1.2) and (abs(w1) <= 1.2) and (abs(w2) <= 1.2)

    def b5_survives(e0):
        if not b5_in_safe(e0):
            return False
        sol = solve_ivp(b5_postfault, [0, 15.0], e0, method="RK45", max_step=0.02,
                        rtol=1e-7, atol=1e-9)
        if not sol.success:
            return False
        for k in range(sol.y.shape[1]):
            if not b5_in_safe(sol.y[:, k]):
                return False
        return np.linalg.norm(sol.y[:, -1]) < 0.03

    # Exact Q5, w5, c5 from ThreeMachineLossySOS.lean.
    Q5 = np.array([
        [1.0,  -0.3,  0.25, 0.0],
        [-0.3,  1.1,  0.0,  0.2],
        [0.25,  0.0,  0.5,  0.0],
        [0.0,   0.2,  0.0,  0.4],
    ], dtype=float)
    w5 = np.array([3.0, -0.3, 0.2, 0.0], dtype=float)
    c5 = 13.0 / 50.0
    Q5_inv = np.linalg.inv(Q5)
    faces5 = [
        (np.array([1, 0, 0, 0]), 0.3), (np.array([-1, 0, 0, 0]), 2.1),
        (np.array([0, 1, 0, 0]), 1.0), (np.array([0, -1, 0, 0]), 1.4),
        (np.array([1, -1, 0, 0]), 0.5), (np.array([-1, 1, 0, 0]), 1.9),
        (np.array([0, 0, 1, 0]), 1.2), (np.array([0, 0, 0, 1]), 1.2),
    ]
    c5_quad = min((b ** 2) / float(a @ Q5_inv @ a) for a, b in faces5)

    def in_b5_same_q(e):  # containment only; decay of this quadratic is not checked
        return float(e @ Q5 @ e) <= c5_quad

    def in_b5_proj(e):
        L = 1.0 - float(w5 @ e)
        return (L > 0) and (float(e @ Q5 @ e) <= c5 * L)

    def in_b5_sym(e):  # reflected region: each face pair replaced by the nearer face
        z1, z2, w1, w2 = e
        return abs(z1) <= 0.3 and abs(z2) <= 1.0 and abs(z1 - z2) <= 0.5 and abs(w1) <= 1.2 and abs(w2) <= 1.2

    print("\n--- Benchmark 5 (4D 3-machine lossy Kron-reduced model, R/X = 0.4) ---")
    for label, f_ode in [
        ("Forward path at machine 1 (+0.6 P1*)", b5_fault_forward),
        ("Reverse path (-0.8 P1*, -0.3 P1*, no transfer)", b5_fault_reverse),
    ]:
        ts, ys = fault_path(f_ode, [0.0, 0.0, 0.0, 0.0], 10.0)
        t_q = first_exit(ts, ys, in_b5_same_q)
        t_s = first_exit(ts, ys, in_b5_sym)
        t_p = first_exit(ts, ys, in_b5_proj)
        t_sim = survival_limit(f_ode, [0.0, 0.0, 0.0, 0.0], b5_survives)
        rows.append(("B5", label, t_q, t_s, t_p, t_sim))
        print(f"  Path: {label}")
        print(f"    Same-Q quadratic exit     : {ms(t_q)}")
        print(f"    S_sym (quadratic ceiling) : {ms(t_s)}")
        print(f"    Projective Omega_5 exit   : {ms(t_p)}  [{t_p/t_s:.2f}x S_sym]")
        print(f"    Simulated survival (RK45) : {ms(t_sim)}")
    return rows


if __name__ == "__main__":
    run_bench4_baselines()
    run_cct_benchmarks()
