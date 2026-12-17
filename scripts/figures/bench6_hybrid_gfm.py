#!/usr/bin/env python3
"""Figure 'fig:bench6' (paper/bench6_hybrid_gfm.png), redrawn.

Benchmark 6 phase plane: safe box, S_sym(x*), current-limited Mode 2 region
u >= 1, the switching line, the projective envelope Omega_c6 and a few
trajectories of the hybrid field (RK4 with the mode chosen by the sign of
u - 1 at each stage).
Writes results/reproduce/figures/bench6_hybrid_gfm.png.
"""

import math
import sys

import numpy as np

from _common import BOX_VERTS, finish, omega_xy, parallelogram_xy, plt, pn


def hybrid(x):
    u, w = x
    ps = math.sin(0.8)
    if u <= 1.0:
        return np.array([w, -2.0 * w - (math.sin(u) - ps)])
    return np.array([w, -1.5 * w - (math.sin(1.0) - ps)])


def main(out_dir=None):
    B = pn.B6
    S = 5.76
    ceil = math.pi / 4 * 0.8 * 2.4
    fig, ax = plt.subplots(figsize=(6.6, 7.2))
    ax.fill(BOX_VERTS[:, 0], BOX_VERTS[:, 1], color="#f4f6fa", ec="#1f2937", lw=2.0, label="Safe box $\\mathcal{S} = [-1.2, 1.2]^2$")
    px, py = parallelogram_xy(B.xstar, np.eye(2), (0.4, 1.2))
    ax.fill(px, py, color="#f5e6c8", alpha=0.7, ec="#d4a65a", ls="--", lw=1.4,
            label=f"$\\mathcal{{S}}_{{\\rm sym}}(x^*)$ (area 1.92; max ellipse {ceil:.4f})")
    ax.axvspan(1.0, 1.2, color="#fbd5d5", alpha=0.5, label="Current-limited Mode 2 ($u \\geq 1$)")
    ax.axvline(1.0, color="#c0392b", ls="-.", lw=2.0, label="Switching surface $u_{\\rm sat} = 1$")
    ox, oy = omega_xy(B)
    ax.fill(ox, oy, color="#1e4f8c", alpha=0.25)
    ax.plot(ox, oy, color="#1e4f8c", lw=2.8,
            label=f"Projective $\\Omega_{{c_6}}$ ({B.volume:.4f} = {100*B.volume/S:.2f}%, {B.volume/ceil:.2f}x ceiling)")
    for x0 in [(-0.7, 0.3), (0.1, 0.7), (-0.4, -0.5), (1.05, -0.45), (1.06, 0.12)]:
        x = np.array(x0, dtype=float)
        path = [x.copy()]
        dt = 0.01
        for _ in range(1500):
            k1 = hybrid(x); k2 = hybrid(x + 0.5 * dt * k1); k3 = hybrid(x + 0.5 * dt * k2); k4 = hybrid(x + dt * k3)
            x = x + dt / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
            path.append(x.copy())
        path = np.array(path)
        ax.plot(path[:, 0], path[:, 1], color="#4a72a8", lw=1.2)
        ax.plot(*x0, "o", color="#1e4f8c", ms=4)
    ax.plot(*B.xstar, "*", color="black", ms=13, label="$x^* = (0.8, 0)$")
    ax.set_xlabel("Angle $u = \\delta$ (rad)")
    ax.set_ylabel("Frequency deviation $\\omega$ (rad/s)")
    ax.set_title("Benchmark 6: hybrid current-limited GFM inverter")
    ax.set_aspect("equal")
    ax.grid(ls=":", lw=0.5)
    ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.09), ncol=1, fontsize=8.5)
    return finish(fig, "bench6_hybrid_gfm.png", out_dir)


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else None)
