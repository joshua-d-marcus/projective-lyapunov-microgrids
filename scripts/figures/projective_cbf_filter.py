#!/usr/bin/env python3
"""Figure 'fig:cbf' (paper/projective_cbf_filter.png), redrawn.

Uses the model, barrier and closed-form filter of scripts/projective_cbf_sim.py
(imported, not copied) and the same simulation settings (dt = 1e-3, T = 4 s,
x(0) = (-0.1, 0.1) in deviation coordinates, alpha = 2.5, nominal input 1.35
on 0.3 <= t <= 2.3), recording the trajectories.  Left: phase plane with the
safe box and Omega_c = {E >= 0}; right: E(x(t)).
Writes results/reproduce/figures/projective_cbf_filter.png.
"""

import sys

import numpy as np

from _common import BOX_VERTS, finish, plt
import projective_cbf_sim as cbf


def run(use_cbf, dt=0.001, T=4.0):
    z, om = -0.1, 0.1
    traj = [(0.0, z, om, cbf.E_barrier(z, om))]
    for k in range(int(T / dt)):
        t = k * dt
        u_nom = 1.35 if 0.3 <= t <= 2.3 else 0.0
        u_act = cbf.cbf_filter(z, om, u_nom, alpha=2.5) if use_cbf else u_nom

        def rhs(zz, oo):
            fz, fom = cbf.f_drift(zz, oo)
            return fz, fom + u_act

        k1 = rhs(z, om); k2 = rhs(z + 0.5 * dt * k1[0], om + 0.5 * dt * k1[1])
        k3 = rhs(z + 0.5 * dt * k2[0], om + 0.5 * dt * k2[1]); k4 = rhs(z + dt * k3[0], om + dt * k3[1])
        z += dt / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        om += dt / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
        traj.append(((k + 1) * dt, z, om, cbf.E_barrier(z, om)))
    return np.array(traj)


def main(out_dir=None):
    nom, fil = run(False), run(True)
    us = cbf.U_STAR
    fig, (a1, a2) = plt.subplots(1, 2, figsize=(11, 4.2))
    a1.fill(BOX_VERTS[:, 0], BOX_VERTS[:, 1], color="#f3f4f8", ec="black", lw=1.5, label="Safe box $\\mathcal{S}$")
    g = np.linspace(-1.3, 1.3, 501)
    Z, W = np.meshgrid(g - us, g)
    E = cbf.C_BAR * (1 - cbf.W[0] * Z - cbf.W[1] * W) - (cbf.Q[0, 0] * Z ** 2 + 2 * cbf.Q[0, 1] * Z * W + cbf.Q[1, 1] * W ** 2)
    a1.contourf(g, g, E, levels=[0, np.inf], colors=["#c8e6d4"])
    a1.contour(g, g, E, levels=[0], colors="#1b7f4a", linewidths=2)
    a1.plot([], [], color="#1b7f4a", lw=2, label="Projective CBF $\\Omega_c$ ($E \\geq 0$)")
    a1.plot(us + nom[:, 1], nom[:, 2], "--", color="#c0392b", lw=1.8,
            label=f"Unfiltered nominal (max $|x_1|$ = {np.max(np.abs(us + nom[:, 1])):.4f})")
    a1.plot(us + fil[:, 1], fil[:, 2], color="#1b7f4a", lw=1.8,
            label=f"CBF filtered (max $|x_1|$ = {np.max(np.abs(us + fil[:, 1])):.4f})")
    a1.plot(us, 0, "*", color="black", ms=11)
    a1.set_xlabel("$x_1$ (rad)"); a1.set_ylabel("$x_2$ (rad/s)")
    a1.set_title("Phase-plane trajectory"); a1.grid(ls=":", lw=0.5); a1.legend(fontsize=8, loc="lower left")
    a2.plot(nom[:, 0], nom[:, 3], "--", color="#c0392b", lw=1.8, label=f"Unfiltered (min $E$ = {nom[:, 3].min():.4f})")
    a2.plot(fil[:, 0], fil[:, 3], color="#1b7f4a", lw=1.8, label=f"Projective CBF (min $E$ = {fil[:, 3].min():.6f})")
    a2.axhline(0, color="black", ls=":", lw=1)
    a2.set_xlabel("Time $t$ (s)"); a2.set_ylabel("Barrier value $E(x(t)) = cL(x) - N(x)$")
    a2.set_title("Barrier value over time")
    a2.grid(ls=":", lw=0.5); a2.legend(fontsize=8, loc="lower left")
    fig.tight_layout()
    return finish(fig, "projective_cbf_filter.png", out_dir)


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else None)
