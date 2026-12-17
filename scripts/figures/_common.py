"""Shared helpers for the figure scripts (GitHub issue #11).

The figure scripts redraw the manuscript figures from the certificate data in
scripts/paper_numbers.py.  They write to results/reproduce/figures/ and never
touch paper/*.png.
"""

import os
import sys

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPTS = os.path.dirname(HERE)
ROOT = os.path.dirname(SCRIPTS)
OUT_DIR = os.path.join(ROOT, "results", "reproduce", "figures")
if SCRIPTS not in sys.path:
    sys.path.insert(0, SCRIPTS)

import paper_numbers as pn  # noqa: E402

plt.rcParams.update({"font.family": "serif", "font.size": 10, "mathtext.fontset": "dejavusans"})

HEX_VERTS = np.array([(1.2, 0.0), (1.2, 1.2), (0.0, 1.2), (-1.2, 0.0), (-1.2, -1.2), (0.0, -1.2), (1.2, 0.0)])
BOX_VERTS = np.array([(-1.2, -1.2), (1.2, -1.2), (1.2, 1.2), (-1.2, 1.2), (-1.2, -1.2)])


def ellipse_xy(centre, Qinv, R, n=721):
    """Boundary of {x : (x-centre)' Qinv^{-1} (x-centre) <= R^2} for a 2x2 Qinv."""
    L = np.linalg.cholesky(np.array(Qinv, dtype=float))
    t = np.linspace(0, 2 * np.pi, n)
    circ = np.vstack([np.cos(t), np.sin(t)])
    pts = np.array(centre, dtype=float)[:, None] + R * (L @ circ)
    return pts[0], pts[1]


def omega_xy(ell, n=721):
    return ellipse_xy(ell.centre, ell.Qinv, ell.R, n)


def inscribed_ellipse_xy(centre, A, half_widths, n=721):
    """Max-area ellipse in the parallelogram {x : |A (x - centre)| <= half_widths} (A 2x2)."""
    t = np.linspace(0, 2 * np.pi, n)
    y = np.vstack([half_widths[0] * np.cos(t), half_widths[1] * np.sin(t)])
    pts = np.array(centre, dtype=float)[:, None] + np.linalg.solve(np.array(A, dtype=float), y)
    return pts[0], pts[1]


def parallelogram_xy(centre, A, half_widths):
    corners = [(1, 1), (-1, 1), (-1, -1), (1, -1), (1, 1)]
    pts = [np.array(centre) + np.linalg.solve(np.array(A, dtype=float), [s * half_widths[0], r * half_widths[1]])
           for s, r in corners]
    return np.array(pts)[:, 0], np.array(pts)[:, 1]


def finish(fig, name, out_dir=None):
    out_dir = out_dir or OUT_DIR
    os.makedirs(out_dir, exist_ok=True)
    path = os.path.join(out_dir, name)
    fig.savefig(path, dpi=200, bbox_inches="tight")
    plt.close(fig)
    print(f"wrote {os.path.relpath(path, ROOT)}")
    return path
