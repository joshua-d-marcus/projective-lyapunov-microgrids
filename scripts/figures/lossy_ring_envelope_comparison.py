#!/usr/bin/env python3
"""Figure 'fig:bench3' (paper/lossy_ring_envelope_comparison.png), redrawn.

Benchmark 3 phase plane: safe hexagon, S_sym(u*), the quadratic ceiling
ellipse, the degree-4 SOS candidate from results/sos_deg4/bench3.json (the
connected component of {V4 <= c} containing u* on a grid; grid-checked, not
proved), the projective envelope Omega_c3, the pole line L3 = 0, boundary
points where the outward flow is positive, and a few RK4 trajectories.
Writes results/reproduce/figures/lossy_ring_envelope_comparison.png.
"""

import json
import math
import os
import sys

import numpy as np
from scipy import ndimage

from _common import HEX_VERTS, ROOT, finish, inscribed_ellipse_xy, omega_xy, parallelogram_xy, plt, pn


def field(u1, u2):
    s, c = np.sin, np.cos

    def g(a, b):
        ab = a - b
        return (3 * s(a) + 0.4 * c(a) + s(b) - 0.4 * c(b) + 2 * s(ab) + 0.8 * c(ab),
                s(a) - 0.4 * c(a) + 1.5 * s(b) - 0.2 * c(b) - 0.5 * s(ab) + 0.2 * c(ab))

    g1s, g2s = g(0.9, 0.2)
    g1, g2 = g(u1, u2)
    return g1s - g1, g2s - g2


def sos_component(G, c, xstar, n=801):
    g = np.linspace(-1.3, 1.3, n)
    X1, X2 = np.meshgrid(g, g, indexing="ij")
    z1, z2 = X1 - xstar[0], X2 - xstar[1]
    m = np.stack([z1, z2, z1 ** 2, z1 * z2, z2 ** 2], axis=-1)
    V = np.einsum("...i,ij,...j->...", m, np.array(G), m)
    lab, _ = ndimage.label(V <= c)
    i0, j0 = np.argmin(np.abs(g - xstar[0])), np.argmin(np.abs(g - xstar[1]))
    comp = lab == lab[i0, j0]
    return g, comp, float(comp.sum()) * (g[1] - g[0]) ** 2


def main(out_dir=None):
    B = pn.B3
    S = pn.hexagon_area(pn.GAMMA)
    ceil = 3 * math.pi / 20
    with open(os.path.join(ROOT, "results", "sos_deg4", "bench3.json")) as f:
        best = json.load(f)["best"]
    fig, ax = plt.subplots(figsize=(7.0, 7.6))
    ax.fill(HEX_VERTS[:, 0], HEX_VERTS[:, 1], color="#f3f4f6", ec="#222222", lw=2.0, label="Safe polytope $\\mathcal{S}$ (area 4.32)")
    A = [[1.0, 0.0], [1.0, -1.0]]
    px, py = parallelogram_xy(B.xstar, A, (0.3, 0.5))
    ax.fill(px, py, color="#fde7c8", alpha=0.8, ec="#e7a95b", ls="--", lw=1.4, label="Symmetrized $\\mathcal{S} \\cap (2u^* - \\mathcal{S})$")
    ex, ey = inscribed_ellipse_xy(B.xstar, A, (0.3, 0.5))
    ax.plot(ex, ey, "-.", color="#b45309", lw=2.0, label=f"Quadratic ceiling ({100*ceil/S:.2f}%)")
    g, comp, a_sos = sos_component(best["G"], best["c"], B.xstar)
    ax.contourf(g, g, comp.T.astype(float), levels=[0.5, 1.5], colors=["#4338ca"], alpha=0.18)
    ax.contour(g, g, comp.T.astype(float), levels=[0.5], colors="#4338ca", linestyles="--", linewidths=2.0)
    ax.plot([], [], "--", color="#4338ca", lw=2.0,
            label=f"Degree-4 SOS candidate, results/sos_deg4 ({100*best['area']/S:.2f}%, grid-checked)")
    ox, oy = omega_xy(B)
    ax.fill(ox, oy, color="#047857", alpha=0.22)
    ax.plot(ox, oy, color="#047857", lw=2.8, label=f"Projective $\\Omega_{{c_3}}$ ({100*B.volume/S:.2f}%)")
    # Pole line L3 = 0: 1 - 3.5 (u1 - 0.9) + 0.9 (u2 - 0.2) = 0
    u2 = np.linspace(-1.4, 1.0, 50)
    u1 = 0.9 + (1 + 0.9 * (u2 - 0.2)) / 3.5
    ax.plot(u1, u2, ":", color="#7f1d1d", lw=1.8, label=f"Pole line $L_3 = 0$ ($L_3 \\geq$ {B.min_L():.4f} on $\\Omega_{{c_3}}$)")
    # outward flow on u1 - u2 = 1.2
    t = np.linspace(0.0, 1.2, 241)
    f1, f2 = field(t, t - 1.2)
    out = (f1 - f2) > 0
    ax.plot(t[out], (t - 1.2)[out], "o", color="#dc2626", ms=3, label="Outward flow $\\dot u \\cdot n > 0$ on $\\partial\\mathcal{S}$")
    for x0 in [(-0.95, -0.55), (-0.65, 0.35), (0.25, 0.95), (-0.15, -0.95), (0.45, -0.55)]:
        x = np.array(x0, dtype=float)
        path = [x.copy()]
        dt = 0.01
        for _ in range(800):
            k1 = np.array(field(*x)); k2 = np.array(field(*(x + 0.5 * dt * k1)))
            k3 = np.array(field(*(x + 0.5 * dt * k2))); k4 = np.array(field(*(x + dt * k3)))
            x = x + dt / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
            path.append(x.copy())
        path = np.array(path)
        ax.plot(path[:, 0], path[:, 1], color="#0f766e", lw=1.0, alpha=0.8)
    ax.plot(*B.xstar, "*", color="#111827", ms=13, label="$u^* = (0.9, 0.2)$")
    ax.set_xlim(-1.35, 1.4)
    ax.set_ylim(-1.35, 1.3)
    ax.set_xlabel("$u_1 = \\theta_2 - \\theta_0$ (rad)")
    ax.set_ylabel("$u_2 = \\theta_2 - \\theta_1$ (rad)")
    ax.set_title("Benchmark 3: 3-bus lossy ring ($R/X = 0.4$, $D = (1/2, 2, 1)$, mirrored coordinates)")
    ax.set_aspect("equal")
    ax.grid(ls=":", lw=0.5)
    ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.09), ncol=1, fontsize=8.5)
    print(f"  SOS component area on this grid: {a_sos:.4f} (results/sos_deg4: {best['area']:.4f})")
    return finish(fig, "lossy_ring_envelope_comparison.png", out_dir)


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else None)
