#!/usr/bin/env python3
"""
n_minus_1_cct.py — Simultaneous N-1 Contingency & FRT Benchmark (Ext 4, v5.0)

Evaluates the kernel-verified common N-1 projective Lyapunov envelope
`NMinus1ContingencyCert.lean`:
  V(z1, z2) = (z1^2 + z2^2) / (1 - 1.5 z1) <= 1/4
across all 4 post-fault topologies of the 3-bus lossy ring (R/X = 0.4):
  - Mode 0: Intact ring (b01=1, b02=1, b12=1)
  - Mode 1: N-1 outage of tie-line (1,2) (b01=1, b02=1, b12=0)
  - Mode 2: N-1 outage of line (0,2) (b01=1, b02=0, b12=1)
  - Mode 3: N-1 outage of line (0,1) (b01=0, b02=1, b12=1)

Computes:
  1. Exact 2D area of Omega_N1 vs safe region S_N1 and geometric reference disk Q_N1 (containment only).
  2. Critical Clearing Time (CCT, 1 pu = 100 ms) for:
     (a) Bolted 3-phase fault at Bus 1 cleared by tripping each line (Modes 0-3)
     (b) Bus 1 generation-trip / load-rejection step (-P1*) cleared into each mode.
"""

import math

from scipy.integrate import solve_ivp

from n_minus_1_comparison import entry_limits_ms, verify_certificate

B, G = 1.0, 0.4
U1S, U2S = 0.5, 0.2
D12S = U1S - U2S
GMAX = 1.2


def g_lossy(d, ds):
    return B * (math.sin(d) - math.sin(ds)) + G * (math.cos(ds) - math.cos(d))


def in_safe_n1(z1, z2):
    return (
        abs(U1S + z1) <= GMAX
        and abs(U2S + z2) <= GMAX
        and abs(D12S + (z1 - z2)) <= GMAX
    )


def in_omega_n1(z1, z2):
    L = 1.0 - 1.5 * z1
    return (L > 0.0) and ((z1 * z1 + z2 * z2) <= 0.25 * L)


# Largest circle z1^2 + z2^2 <= c_q inside S_N1:
# Faces: z1 <= 0.7, z1 >= -1.7, z2 <= 1.0, z2 >= -1.4, z1 - z2 <= 0.9, z2 - z1 <= 1.5
# Tightest distance to origin is 0.9 / sqrt(2) on z1 - z2 = 0.9 => c_q = 0.405.
C_QUAD = (0.9 / math.sqrt(2.0)) ** 2


def in_quad_n1(z1, z2):
    return (z1 * z1 + z2 * z2) <= C_QUAD


def postfault_ode(b01, b02, b12):
    def f(t, z):
        z1, z2 = z
        f1 = -(b01 * g_lossy(U1S + z1, U1S) + b12 * g_lossy(D12S + z1 - z2, D12S))
        f2 = -(b02 * g_lossy(U2S + z2, U2S) + b12 * g_lossy(-(D12S + z1 - z2), -D12S))
        return [f1, f2]
    return f


P1_STAR = B * (math.sin(U1S) + math.sin(D12S)) + G * ((1.0 - math.cos(U1S)) + (1.0 - math.cos(D12S)))
P2_STAR = B * (math.sin(U2S) - math.sin(D12S)) + G * ((1.0 - math.cos(U2S)) - (1.0 - math.cos(D12S)))


def fault_bolted_bus1(t, z):
    # Bolted fault at Bus 1: Bus 1 voltage collapses -> P_e1 = 0, P_e2 drops to 0.5*g_lossy
    z1, z2 = z
    dz1 = P1_STAR
    dz2 = -g_lossy(U2S + z2, U2S) + 0.3 * P2_STAR
    return [dz1, dz2]


def fault_gen_trip(t, z):
    # Reverse deceleration disturbance (generation trip / load rejection)
    return [-0.8 * P1_STAR, -0.3 * P1_STAR]


def find_cct(fault_ode, check_fn, t_max=5.0):
    lo, hi = 0.0, t_max
    for _ in range(32):
        mid = 0.5 * (lo + hi)
        sol = solve_ivp(fault_ode, [0, mid], [0.0, 0.0], max_step=0.005, rtol=1e-9, atol=1e-11)
        if check_fn(sol.y[0, -1], sol.y[1, -1]):
            lo = mid
        else:
            hi = mid
    return lo


def is_truly_safe_mode(b01, b02, b12):
    ode = postfault_ode(b01, b02, b12)
    def chk(z1, z2):
        if not in_safe_n1(z1, z2):
            return False
        sol = solve_ivp(ode, [0, 20.0], [z1, z2], max_step=0.02, rtol=1e-8, atol=1e-10)
        for k in range(sol.y.shape[1]):
            if not in_safe_n1(sol.y[0, k], sol.y[1, k]):
                return False
        return math.hypot(sol.y[0, -1], sol.y[1, -1]) < 0.02
    return chk


def main():
    print("=" * 74)
    print("EXTENSION 4: SIMULTANEOUS N-1 CONTINGENCY & FRT BENCHMARK (v5.0)")
    print("=" * 74)

    # 1. Exact 2D Areas
    # S_N1 = {(u1, u2) in [-1.2, 1.2]^2 : |u1 - u2| <= 1.2}
    # Area of [-1.2, 1.2]^2 minus two corner triangles of leg 1.2: 2.4^2 - 1.2^2 = 5.76 - 1.44 = 4.32
    area_S = 2.4 ** 2 - 1.2 ** 2
    # Omega_N1: (z1 + 3/16)^2 + z2^2 <= (1/4 + 9/256) = 73/256 (exact disk of radius sqrt(73)/16!)
    # Wait: N <= c*(1 - 1.5*z1) <=> z1^2 + (3/8)z1 + z2^2 <= 1/4 <=> (z1 + 3/16)^2 + z2^2 <= 1/4 + 9/256 = 73/256
    r_omega = math.sqrt(73.0) / 16.0
    area_omega = math.pi * (r_omega ** 2)
    area_quad = math.pi * C_QUAD
    print(f"Exact 2D Safe Region Area Vol_2(S_N1)      : {area_S:.4f}")
    print(f"Exact 2D Geometric Disk Area Vol_2(Q_N1)   : {area_quad:.4f} ({100*area_quad/area_S:.2f}% of S_N1)")
    print(f"Exact 2D Common N-1 Envelope Vol_2(Om_N1)  : {area_omega:.4f} ({100*area_omega/area_S:.2f}% of S_N1, {area_omega/area_quad:.2f}x geometric disk)")
    print(f"  z1 interval in Omega_N1: [{-3/16 - r_omega:.4f}, {-3/16 + r_omega:.4f}]")
    print(f"  z1 interval in Q_N1    : [{-math.sqrt(C_QUAD):.4f}, {math.sqrt(C_QUAD):.4f}]")

    modes = [
        ("Mode 0: Intact ring (all 3 lines)", 1, 1, 1),
        ("Mode 1: N-1 Line (1,2) out",        1, 1, 0),
        ("Mode 2: N-1 Line (0,2) out",        1, 0, 1),
        ("Mode 3: N-1 Line (0,1) out",        0, 1, 1),
    ]

    for dist_name, f_ode in [
        ("Bolted 3-phase fault at Bus 1 (forward accel.)", fault_bolted_bus1),
        ("Bus 1 generation-trip step (reverse decel.)", fault_gen_trip),
    ]:
        print(f"\n--- Disturbance: {dist_name} (1 pu = 100 ms) ---")
        cct_q = find_cct(f_ode, in_quad_n1)
        cct_p = find_cct(f_ode, in_omega_n1)
        print(f"  Geometric Disk Entry Limit    : {cct_q:.4f} pu ({cct_q*100:.1f} ms)")
        print(f"  Common Kernel-Verified N-1   : {cct_p:.4f} pu ({cct_p*100:.1f} ms)")
        if f_ode is fault_gen_trip:
            verify_certificate()
            cct_analytic_ms = entry_limits_ms(P1_STAR)[2]
            print(f"  Analytically Certified Quad : {cct_analytic_ms:.2f} ms (same four modes)")
        for mname, b01, b02, b12 in modes:
            cct_true = find_cct(f_ode, is_truly_safe_mode(b01, b02, b12))
            print(f"    {mname:34s} Numerical RK45 safety proxy: {cct_true:.4f} pu ({cct_true*100:.1f} ms)  [Om_N1 covers {100*cct_p/cct_true:.1f}%]")


if __name__ == "__main__":
    main()
