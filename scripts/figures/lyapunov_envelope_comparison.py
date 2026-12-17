#!/usr/bin/env python3
"""Figure 'fig:bench1' (paper/lyapunov_envelope_comparison.png), redrawn.

Benchmark 1 phase plane: safe hexagon S, symmetrized set S_sym(u*), its
maximum-area inscribed ellipse (the quadratic ceiling 3*pi/20), the Bregman-
cosine sublevel set at c_Breg, the projective envelope Omega_c and u*.
Writes results/reproduce/figures/lyapunov_envelope_comparison.png.
"""

import math
import sys

import numpy as np

from _common import HEX_VERTS, finish, inscribed_ellipse_xy, omega_xy, parallelogram_xy, plt, pn


def main(out_dir=None):
    B = pn.B1
    area_S = pn.hexagon_area(pn.GAMMA)
    ceil = 3 * math.pi / 20
    br = pn.bregman_bench1()
    fig, ax = plt.subplots(figsize=(7.2, 7.4))
    ax.fill(HEX_VERTS[:, 0], HEX_VERTS[:, 1], color="#eef2f8", ec="#111827", lw=2.0,
            label=f"Safe polytope $\\mathcal{{S}}$ / true safe RoA (area {area_S:.2f}, 100%)")
    # S_sym: 0.6 <= u1 <= 1.2, 0.2 <= u1 - u2 <= 1.2  -> |A (u - u*)| <= (0.3, 0.5), A = [[1,0],[1,-1]]
    A = [[1.0, 0.0], [1.0, -1.0]]
    px, py = parallelogram_xy(B.xstar, A, (0.3, 0.5))
    ax.fill(px, py, color="#fdf3d0", alpha=0.8, ec="#d08a1a", ls="--", lw=1.5,
            label="Symmetrized bound $\\mathcal{S}_{\\rm sym}(u^*)$ (area 0.60)")
    ex, ey = inscribed_ellipse_xy(B.xstar, A, (0.3, 0.5))
    ax.plot(ex, ey, "-.", color="#d62728", lw=2.2,
            label=f"Max quadratic ellipse (area $3\\pi/20 \\approx$ {ceil:.3f}, {100*ceil/area_S:.1f}%)")
    g = np.linspace(-1.25, 1.25, 601)
    U1, U2 = np.meshgrid(g, g)
    VB = sum(math.cos(s) - np.cos(e) - (e - s) * math.sin(s) for e, s in ((U1, 0.9), (U2, 0.2), (U1 - U2, 0.7)))
    ax.contour(U1, U2, VB, levels=[br["c"]], colors="#0a8a5a", linestyles=":", linewidths=2.4)
    ax.plot([], [], ":", color="#0a8a5a", lw=2.4,
            label=f"Bregman-cosine sublevel (area {br['area']:.3f}, {100*br['area']/area_S:.1f}%)")
    ox, oy = omega_xy(B)
    ax.fill(ox, oy, color="#1d4ed8", alpha=0.2)
    ax.plot(ox, oy, color="#1d4ed8", lw=2.6,
            label=f"Projective $\\Omega_c$ (area {B.volume:.3f}, {100*B.volume/area_S:.1f}% of $\\mathcal{{S}}$, "
                  f"{B.volume/ceil:.2f}x ceiling)")
    # vector field
    a = math.sin(0.7) + 2 * math.sin(0.9) + math.sin(0.2)
    b = -math.sin(0.7) + math.sin(0.9) + 2 * math.sin(0.2)
    q = np.linspace(-1.1, 1.1, 17)
    Q1, Q2 = np.meshgrid(q, q)
    inside = (np.abs(Q1 - Q2) <= 1.15)
    F1 = a - np.sin(Q1 - Q2) - 2 * np.sin(Q1) - np.sin(Q2)
    F2 = b + np.sin(Q1 - Q2) - np.sin(Q1) - 2 * np.sin(Q2)
    nrm = np.hypot(F1, F2) + 1e-12
    ax.quiver(Q1[inside], Q2[inside], (F1 / nrm)[inside], (F2 / nrm)[inside], color="#94a3b8", alpha=0.7,
              scale=30, width=0.003)
    ax.plot(*B.xstar, "o", color="#111827", ms=8, label="Equilibrium $u^* = (0.9, 0.2)$")
    ax.set_xlabel("$u_1 = \\theta_0 - \\theta_2$ (rad)")
    ax.set_ylabel("$u_2 = \\theta_1 - \\theta_2$ (rad)")
    ax.set_title("Benchmark 1: 3-bus cyclic droop ring ($u^* = (0.9, 0.2)$, $\\gamma_{\\max} = 1.2$)")
    ax.set_aspect("equal")
    ax.grid(ls=":", lw=0.5)
    ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.09), ncol=1, fontsize=8.5, frameon=True)
    return finish(fig, "lyapunov_envelope_comparison.png", out_dir)


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else None)
