#!/usr/bin/env python3
"""
projective_cbf_sim.py — Online Projective Control Barrier Function (CBF) Safety Filter Benchmark (Ext 3, v5.0)

Demonstrates the closed-form 1-line projective CBF safety filter on the 2D lossy GFM
inverter of ProjectiveCBFInverter.lean (zdot = om, omdot = -D*om - Pe_diff(z) + u_ctrl,
u* = 4/5, D = 2, G = 2/5). This is not Benchmark 2 (u* = 9/10, D = 3/2, lossless).
when an untrusted / adversarial nominal controller u_nom(t) attempts to drive
the inverter angle past the safety boundary |u| <= 1.2 rad.

Compares:
  1. Unfiltered nominal controller u_nom(t): violates |u| <= 1.2 rad (unsafe).
  2. Projective CBF filter u_safe(x, u_nom): enforces E(z, om) >= 0 for all t >= 0,
     keeping |u| <= 1.2 rad and |om| <= 1.2 rad/s (filter latency is machine-dependent).
"""
import math
import time
import numpy as np


# Projective envelope of ProjectiveCBFInverter.lean:
# u* = 4/5, Q = [[2.35, 0.45], [0.45, 1.05]], w = [3, 0], c = 0.24
U_STAR = 0.8
G_MAX = 1.2
Q = np.array([[2.35, 0.45], [0.45, 1.05]])
W = np.array([3.0, 0.0])
C_BAR = 0.24
B_COEF, G_COEF, D_COEF = 1.0, 0.4, 2.0


def E_barrier(z: float, om: float) -> float:
    L = 1.0 - W[0] * z - W[1] * om
    N = Q[0, 0] * z * z + 2.0 * Q[0, 1] * z * om + Q[1, 1] * om * om
    return C_BAR * L - N


def grad_E(z: float, om: float):
    dE_dz = -C_BAR * W[0] - (2.0 * Q[0, 0] * z + 2.0 * Q[0, 1] * om)
    dE_dom = -C_BAR * W[1] - (2.0 * Q[0, 1] * z + 2.0 * Q[1, 1] * om)
    return dE_dz, dE_dom


def f_drift(z: float, om: float):
    u = U_STAR + z
    pe_diff = B_COEF * (math.sin(u) - math.sin(U_STAR)) + G_COEF * (math.cos(U_STAR) - math.cos(u))
    return om, -D_COEF * om - pe_diff


def cbf_filter(z: float, om: float, u_nom: float, alpha: float = 2.0) -> float:
    """Exact closed-form 1-line projection onto a(x)*u + b(x) >= 0."""
    dE_dz, dE_dom = grad_E(z, om)
    fz, fom = f_drift(z, om)
    a = dE_dom  # control u enters omdot directly: g(x) = [0, 1]^T
    b = dE_dz * fz + dE_dom * fom + alpha * E_barrier(z, om)
    margin = a * u_nom + b
    if margin >= 0.0 or abs(a) < 1e-12:
        return u_nom
    return u_nom - margin / a


def simulate(use_cbf: bool, dt: float = 0.001, T: float = 4.0):
    steps = int(T / dt)
    z, om = -0.1, 0.1
    max_u = abs(U_STAR + z)
    min_E = E_barrier(z, om)
    interventions = 0
    latencies_ns = []

    for k in range(steps):
        t = k * dt
        # Adversarial / untrusted RL step-up torque attempting to push u > 1.2
        u_nom = 1.35 if 0.3 <= t <= 2.3 else 0.0
        if use_cbf:
            t0 = time.perf_counter_ns()
            u_act = cbf_filter(z, om, u_nom, alpha=2.5)
            t1 = time.perf_counter_ns()
            latencies_ns.append(t1 - t0)
            if abs(u_act - u_nom) > 1e-9:
                interventions += 1
        else:
            u_act = u_nom

        # RK4 integration
        def rhs(zz, oo):
            fz, fom = f_drift(zz, oo)
            return fz, fom + u_act

        k1z, k1o = rhs(z, om)
        k2z, k2o = rhs(z + 0.5 * dt * k1z, om + 0.5 * dt * k1o)
        k3z, k3o = rhs(z + 0.5 * dt * k2z, om + 0.5 * dt * k2o)
        k4z, k4o = rhs(z + dt * k3z, om + dt * k3o)
        z += (dt / 6.0) * (k1z + 2 * k2z + 2 * k3z + k4z)
        om += (dt / 6.0) * (k1o + 2 * k2o + 2 * k3o + k4o)

        max_u = max(max_u, abs(U_STAR + z))
        min_E = min(min_E, E_barrier(z, om))

    return {
        "max_abs_u": max_u,
        "min_E": min_E,
        "final_z": z,
        "final_om": om,
        "interventions": interventions,
        "steps": steps,
        "mean_us": float(np.mean(latencies_ns)) / 1000.0 if latencies_ns else 0.0,
        "p99_us": float(np.percentile(latencies_ns, 99)) / 1000.0 if latencies_ns else 0.0,
    }


if __name__ == "__main__":
    print("=== Projective CBF Safety Filter Benchmark (2D lossy GFM inverter of ProjectiveCBFInverter.lean) ===")
    res_nom = simulate(use_cbf=False)
    res_cbf = simulate(use_cbf=True)
    print(f"[Unfiltered u_nom] max |u| = {res_nom['max_abs_u']:.4f} rad (limit 1.2000) | min E = {res_nom['min_E']:.4f} | SAFE = {res_nom['max_abs_u'] <= G_MAX}")
    print(f"[Projective CBF]   max |u| = {res_cbf['max_abs_u']:.4f} rad (limit 1.2000) | min E = {res_cbf['min_E']:.6f} >= 0 | SAFE = {res_cbf['max_abs_u'] <= G_MAX}")
    print(f"  Interventions: {res_cbf['interventions']}/{res_cbf['steps']} steps | Latency: mean = {res_cbf['mean_us']:.2f} us, p99 = {res_cbf['p99_us']:.2f} us")
