#!/usr/bin/env python3
"""Figure 'fig:bench2' (paper/second_order_envelope_comparison.png), redrawn.

Benchmark 2 phase plane: safe box, RK4 grid of states that leave S (same
simulation as paper_numbers.bench2_rk4_grid), S_sym(x*), its maximum inscribed
ellipse (9*pi/25), the energy sublevel set at c_E, the projective envelope
Omega_c2 and the outward field on delta = 1.2, omega > 0.
Writes results/reproduce/figures/second_order_envelope_comparison.png.
"""

import math
import sys

import numpy as np

from _common import BOX_VERTS, finish, inscribed_ellipse_xy, omega_xy, parallelogram_xy, plt, pn


def unsafe_mask(n=401):
    g = np.linspace(-1.2, 1.2, n)
    D, W = np.meshgrid(g, g, indexing="ij")
    d, w = D.ravel().copy(), W.ravel().copy()
    P = math.sin(0.9)
    f = lambda d, w: (w, P - np.sin(d) - 1.5 * w)
    alive = np.ones(d.size, dtype=bool)
    dt = 0.025
    for _ in range(600):
        k1 = f(d, w)
        k2 = f(d + 0.5 * dt * k1[0], w + 0.5 * dt * k1[1])
        k3 = f(d + 0.5 * dt * k2[0], w + 0.5 * dt * k2[1])
        k4 = f(d + dt * k3[0], w + dt * k3[1])
        d = d + dt / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        w = w + dt / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
        alive &= (np.abs(d) <= 1.2) & (np.abs(w) <= 1.2)
    return g, (~alive).reshape(D.shape)


def main(out_dir=None):
    B = pn.B2
    S = 5.76
    ceil = 9 * math.pi / 25
    en = pn.energy_bench2()
    fig, ax = plt.subplots(figsize=(7.2, 7.4))
    ax.fill(BOX_VERTS[:, 0], BOX_VERTS[:, 1], color="#eef2f8", ec="#111827", lw=1.8)
    g, bad = unsafe_mask()
    frac = bad.mean()
    ax.contourf(g, g, bad.T.astype(float), levels=[0.5, 1.5], colors=["#f8c9c4"], alpha=0.8)
    ax.plot([], [], "s", color="#f8c9c4", ms=10, label=f"Leaves $\\mathcal{{S}}$ (RK4 grid): {100*frac:.2f}% of $\\mathcal{{S}}$")
    ax.plot([], [], "s", color="#eef2f8", mec="#111827", ms=10,
            label=f"True safe RoA (RK4 grid): {(1-frac)*S:.4f} ({100*(1-frac):.2f}%)")
    A = np.eye(2)
    px, py = parallelogram_xy(B.xstar, A, (0.3, 1.2))
    ax.fill(px, py, color="#fdf3d0", alpha=0.7, ec="#b7791f", ls="--", lw=1.4,
            label="Symmetrized core $\\mathcal{S}_{\\rm sym}(x^*)$: 1.44")
    ex, ey = inscribed_ellipse_xy(B.xstar, A, (0.3, 1.2))
    ax.plot(ex, ey, "-.", color="#d62728", lw=2.2, label=f"Max quadratic ellipse $9\\pi/25 \\approx$ {ceil:.4f} ({100*ceil/S:.2f}%)")
    gg = np.linspace(-1.25, 1.25, 701)
    DD, WW = np.meshgrid(gg, gg)
    E = 0.5 * WW ** 2 + (math.cos(0.9) - np.cos(DD) - (DD - 0.9) * math.sin(0.9))
    Em = np.where(DD >= en["lo"] - 0.05, E, np.inf)  # component around x* only
    ax.contour(DD, WW, Em, levels=[en["c"]], colors="#0a8a5a", linestyles=":", linewidths=2.4)
    ax.plot([], [], ":", color="#0a8a5a", lw=2.4, label=f"Energy sublevel $E \\leq c_E$: {en['area']:.4f} ({100*en['area']/S:.2f}%)")
    ox, oy = omega_xy(B)
    ax.fill(ox, oy, color="#1d4ed8", alpha=0.2)
    ax.plot(ox, oy, color="#1d4ed8", lw=2.6,
            label=f"Projective $V_2 \\leq 0.48$: {B.volume:.4f} ({100*B.volume/S:.2f}%, {B.volume/ceil:.2f}x ceiling)")
    for w0 in (0.3, 0.55, 0.8, 1.05):  # field on delta = 1.2, omega > 0 points out of S
        fd, fw = w0, math.sin(0.9) - math.sin(1.2) - 1.5 * w0
        n = math.hypot(fd, fw)
        ax.annotate("", xy=(1.2 + 0.15 * fd / n, w0 + 0.15 * fw / n), xytext=(1.2, w0),
                    arrowprops=dict(arrowstyle="->", color="#b91c1c", lw=1.8))
    q = np.linspace(-1.1, 1.1, 15)
    Q1, Q2 = np.meshgrid(q, q)
    F1, F2 = Q2, math.sin(0.9) - np.sin(Q1) - 1.5 * Q2
    nrm = np.hypot(F1, F2) + 1e-12
    ax.quiver(Q1, Q2, F1 / nrm, F2 / nrm, color="#9ca3af", alpha=0.7, scale=30, width=0.003)
    ax.plot(*B.xstar, "*", color="#111827", ms=13, label="$x^* = (0.9, 0)$")
    ax.set_xlabel("Angle difference $\\delta$ (rad)")
    ax.set_ylabel("Frequency deviation $\\omega$ (rad/s)")
    ax.set_title("Benchmark 2: second-order droop ($M = 1$, $D = 1.5$)")
    ax.set_aspect("equal")
    ax.set_xlim(-1.3, 1.4)
    ax.grid(ls=":", lw=0.5)
    ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.09), ncol=1, fontsize=8.5)
    return finish(fig, "second_order_envelope_comparison.png", out_dir)


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else None)
