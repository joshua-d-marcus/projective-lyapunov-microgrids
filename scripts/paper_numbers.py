#!/usr/bin/env python3
"""Recompute the manuscript's table and key in-text numbers and compare them.

GitHub issue #11.  For every number listed in ``build_rows`` this script
records the value printed in ``paper/marcus_2026_projective_lyapunov_microgrids.tex``,
the value regenerated here or by a repository script, and a status:

* ``matched``           regenerated value equals the printed fraction or
                        rounds to the printed value (half a last digit);
* ``mismatched``        it does not;
* ``superseded``        degree-4 SOS numbers (and quantities derived from
                        them) that are being replaced by ``results/sos_deg4``;
                        the regenerated column holds the results/sos_deg4 value;
* ``no generator``      no script in the repository produces the number and
                        it is not recomputed here;
* ``machine-dependent`` timing figures (CBF latency); recorded, not compared;
* ``not run``           the number comes from a script log that is absent
                        (run ``scripts/reproduce_all.py`` first).

Sources of regenerated values:

* ``closed form``  computed in this file from the certificate data (Q, w, c),
  the safe sets and the equilibria (the same data as the Lean modules), in
  floating point (numpy) or exact rationals (fractions);
* ``numeric (this file)``  short numerical recomputations done in this file
  from the definitions stated in the paper (RK4 grids, sublevel-set areas,
  outward normal flow, fault-on exit times); these are numerical estimates,
  not proofs;
* ``<script>.py log``  parsed from the stdout of an existing script, saved by
  ``reproduce_all.py`` in ``results/reproduce/logs/``;
* ``results/...``  committed outputs of the slow scripts (not rerun here).

Output: ``results/reproduce/paper_numbers.csv``.  Exit status 1 if any row is
``mismatched`` or a printed value cannot be located in the .tex file (and, with
``--require-logs``, if any row is ``not run``).

Usage:
    python scripts/paper_numbers.py [--logs DIR] [--out CSV] [--require-logs]
"""

import argparse
import csv
import json
import math
import os
import re
import sys
from fractions import Fraction as F

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
TEX = os.path.join(ROOT, "paper", "marcus_2026_projective_lyapunov_microgrids.tex")
DEFAULT_LOGS = os.path.join(ROOT, "results", "reproduce", "logs")
DEFAULT_OUT = os.path.join(ROOT, "results", "reproduce", "paper_numbers.csv")

STATUSES = ("matched", "mismatched", "superseded", "no generator", "machine-dependent", "not run")
LOCATOR_WINDOW = 25  # lines searched around the expected tex line


# ---------------------------------------------------------------------------
# Geometry of projective sublevel sets  {z : z'Qz <= c (1 - w'z)}
# ---------------------------------------------------------------------------

def monomial_basis_size(d, deg, constant=True):
    """Monomials of total degree <= deg in d variables (degree >= 1 if constant is False)."""
    return math.comb(d + deg, deg) - (0 if constant else 1)


def gram_entries(n):
    """Independent entries of a symmetric n x n Gram matrix."""
    return n * (n + 1) // 2


def unit_ball_volume(d):
    return math.pi ** (d / 2) / math.gamma(d / 2 + 1)


class Ellipsoid:
    """Omega_c = {x : (x-x*)'Q(x-x*) <= c (1 - w'(x-x*))} as an off-centre ellipsoid."""

    def __init__(self, Q, w, c, xstar):
        self.Q = np.array(Q, dtype=float)
        self.w = np.array(w, dtype=float)
        self.c = float(c)
        self.xstar = np.array(xstar, dtype=float)
        self.Qinv = np.linalg.inv(self.Q)
        self.d = self.Q.shape[0]
        self.R2 = self.c + self.c ** 2 / 4.0 * float(self.w @ self.Qinv @ self.w)
        self.R = math.sqrt(self.R2)
        self.shift = -self.c / 2.0 * (self.Qinv @ self.w)  # centre minus x*
        self.centre = self.xstar + self.shift
        self.detQ = float(np.linalg.det(self.Q))

    @property
    def volume(self):
        return unit_ball_volume(self.d) * self.R ** self.d / math.sqrt(self.detQ)

    def support(self, a):
        """max over Omega_c of a'x (absolute coordinates)."""
        a = np.array(a, dtype=float)
        return float(a @ self.centre) + self.R * math.sqrt(float(a @ self.Qinv @ a))

    def coord_range(self, i):
        e = np.zeros(self.d)
        e[i] = 1.0
        return -self.support(-e), self.support(e)

    def min_L(self):
        """min over Omega_c of L = 1 - w'(x - x*)."""
        return 1.0 - float(self.w @ self.shift) - self.R * math.sqrt(float(self.w @ self.Qinv @ self.w))

    def face_slacks(self, faces):
        """faces: list of (a, b) meaning a'x <= b; returns list of b - max a'x."""
        return [b - self.support(a) for a, b in faces]


def sym_faces(rows, gamma):
    """|a'x| <= gamma for each row a, as a list of (a, b) half-spaces."""
    out = []
    for a in rows:
        a = np.array(a, dtype=float)
        out.append((a, gamma))
        out.append((-a, gamma))
    return out


HEX = [(1, 0), (0, 1), (1, -1)]
GAMMA = 1.2

# Certificates, as in the paper's equations and the Lean modules.
B1 = Ellipsoid([[0.75, -0.35], [-0.35, 1.5]], [3.0, -0.1], 0.38, [0.9, 0.2])
B2 = Ellipsoid([[1.0, 0.35], [0.35, 1.9]], [3.1, 0.5], 0.48, [0.9, 0.0])
B3 = Ellipsoid([[1.0, -0.5], [-0.5, 1.2]], [3.5, -0.9], 0.43, [0.9, 0.2])
Q4 = [[1.5, -0.5, 0, 0], [-0.5, 0.7, -0.2, 0], [0, -0.2, 0.4, -0.2], [0, 0, -0.2, 0.4]]
B4 = Ellipsoid(Q4, [4.5, 0, 0, -0.5], 0.16, [0.9, 0.4, 0.1, -0.2])
B4_EDGES = [(1, 0, 0, 0), (1, -1, 0, 0), (0, 1, -1, 0), (0, 0, 1, -1), (0, 0, 0, 1)]
# State (u1, u2, w1, w2); N5 = z1^2 - 3/5 z1 z2 + 11/10 z2^2 + 1/2 z1 w1 + 1/2 w1^2 + 2/5 z2 w2 + 2/5 w2^2
Q5 = [[1.0, -0.3, 0.25, 0], [-0.3, 1.1, 0, 0.2], [0.25, 0, 0.5, 0], [0, 0.2, 0, 0.4]]
B5 = Ellipsoid(Q5, [3.0, -0.3, 0.2, 0.0], 0.26, [0.9, 0.2, 0.0, 0.0])
B5_ROWS = [(1, 0, 0, 0), (0, 1, 0, 0), (1, -1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
B6 = Ellipsoid([[0.6, 0.3], [0.3, 0.8]], [2.5, 0.6], 0.33, [0.8, 0.0])
Q7 = np.diag([1, 0.6, 0.5, 0.4, 0.5, 0.4, 0.5, 0.4])
B7 = Ellipsoid(Q7, [3, 0, 0, 0, 0, 0, 0, 0], 0.24, [0] * 8)  # coordinates are edge deviations e
D7_STAR = [0.9, 0.4, 0.3, 0.2, 0.3, 0.2, 0.2, 0.1]
PQVF = Ellipsoid([[0.6, 0.3, 0], [0.3, 0.8, 0], [0, 0, 36]], [2.0, 0.5, 0.0], 0.2, [0, 0, 0])
N1 = Ellipsoid(np.eye(2), [1.5, 0.0], 0.25, [0, 0])


def hexagon_area(g):
    return 3.0 * g * g


# ---------------------------------------------------------------------------
# Numerical recomputations stated in the paper (not produced by any script)
# ---------------------------------------------------------------------------

def bench1_rk4_grid():
    """401x401 grid on [-1.2,1.2]^2, RK4 dt=0.02, T=12 (paper line 253)."""
    g = np.linspace(-1.2, 1.2, 401)
    U1, U2 = np.meshgrid(g, g, indexing="ij")
    # Points kept with plain floating comparisons (as a numpy grid would): this
    # reproduces the paper's count; the exact lattice count is 3*200^2+3*200+1.
    inside = (np.abs(U1) <= 1.2) & (np.abs(U2) <= 1.2) & (np.abs(U1 - U2) <= 1.2)
    x, y = U1[inside].copy(), U2[inside].copy()
    a = math.sin(0.7) + 2 * math.sin(0.9) + math.sin(0.2)
    b = -math.sin(0.7) + math.sin(0.9) + 2 * math.sin(0.2)

    def f(x, y):
        return (a - np.sin(x - y) - 2 * np.sin(x) - np.sin(y),
                b + np.sin(x - y) - np.sin(x) - 2 * np.sin(y))

    alive = np.ones(x.size, dtype=bool)
    dt = 0.02
    tol = 1e-9
    for _ in range(600):
        k1 = f(x, y)
        k2 = f(x + 0.5 * dt * k1[0], y + 0.5 * dt * k1[1])
        k3 = f(x + 0.5 * dt * k2[0], y + 0.5 * dt * k2[1])
        k4 = f(x + dt * k3[0], y + dt * k3[1])
        x = x + dt / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        y = y + dt / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
        alive &= (np.abs(x) <= 1.2 + tol) & (np.abs(y) <= 1.2 + tol) & (np.abs(x - y) <= 1.2 + tol)
    conv = alive & (np.hypot(x - 0.9, y - 0.2) < 1e-3)
    return {"n_points": int(inside.sum()), "safe_frac": float(conv.mean())}


def bench2_rk4_grid():
    """401x401 grid on [-1.2,1.2]^2, RK4 dt=0.025, T=15 (paper line 295)."""
    g = np.linspace(-1.2, 1.2, 401)
    D, W = np.meshgrid(g, g, indexing="ij")
    d, w = D.ravel().copy(), W.ravel().copy()
    P = math.sin(0.9)

    def f(d, w):
        return w, P - np.sin(d) - 1.5 * w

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
    conv = alive & (np.hypot(d - 0.9, w) < 1e-2)
    return {"n_points": int(d.size), "safe_frac": float(conv.mean())}


def bregman_bench1():
    """Largest sublevel of the Bregman-cosine energy inside the hexagon (paper line 155)."""
    from scipy.optimize import brentq

    edges = ((lambda u1, u2: u1, 0.9), (lambda u1, u2: u2, 0.2), (lambda u1, u2: u1 - u2, 0.7))

    def V(u1, u2):
        return sum(math.cos(s) - np.cos(e(u1, u2)) - (e(u1, u2) - s) * math.sin(s) for e, s in edges)

    t = np.linspace(-1.2, 1.2, 240001)
    faces = [(1.2 + 0 * t, t), (-1.2 + 0 * t, t), (t, 1.2 + 0 * t), (t, -1.2 + 0 * t), (t, t - 1.2), (t, t + 1.2)]
    c = math.inf
    for a, b in faces:
        m = (np.abs(a) <= 1.2 + 1e-12) & (np.abs(b) <= 1.2 + 1e-12) & (np.abs(a - b) <= 1.2 + 1e-12)
        c = min(c, float(V(a[m], b[m]).min()))
    # Area by polar integration about u* (the sublevel set is star-shaped about u* on this grid).
    th = np.linspace(0, 2 * math.pi, 8001)[:-1]
    r2 = []
    for ang in th:
        ca, sa = math.cos(ang), math.sin(ang)
        f = lambda r: V(0.9 + r * ca, 0.2 + r * sa) - c
        hi = 0.05
        while f(hi) < 0:
            hi *= 1.5
        r2.append(brentq(f, 0.0, hi, xtol=1e-13) ** 2)
    area = 0.5 * float(np.mean(r2)) * 2 * math.pi
    return {"c": c, "area": area}


def energy_bench2():
    """Mechanical + potential energy sublevel set inside |delta| <= 1.2 (paper line 297)."""
    from scipy.integrate import quad
    from scipy.optimize import brentq

    U = lambda d: math.cos(0.9) - math.cos(d) - (d - 0.9) * math.sin(0.9)
    cE = U(1.2)
    lo = brentq(lambda d: U(d) - cE, -1.0, 0.9, xtol=1e-14)
    area = quad(lambda d: 2.0 * math.sqrt(max(0.0, 2.0 * (cE - U(d)))), lo, 1.2, limit=400, epsabs=1e-13)[0]
    return {"c": cE, "lo": lo, "area": area}


def nagumo_bench3():
    """max of f(u).n over the face u1 - u2 = 1.2 with n = (1, -1) (not normalised), paper line 353."""
    s, co = np.sin, np.cos

    def g(u1, u2):
        u12 = u1 - u2
        g1 = 3 * s(u1) + 0.4 * co(u1) + s(u2) - 0.4 * co(u2) + 2 * s(u12) + 0.8 * co(u12)
        g2 = s(u1) - 0.4 * co(u1) + 1.5 * s(u2) - 0.2 * co(u2) - 0.5 * s(u12) + 0.2 * co(u12)
        return g1, g2

    g1s, g2s = g(0.9, 0.2)
    u1 = np.linspace(0.0, 1.2, 120001)  # face u1 - u2 = 1.2 inside the hexagon
    u2 = u1 - 1.2
    g1, g2 = g(u1, u2)
    flow = (g1s - g1) - (g2s - g2)
    i = int(np.argmax(flow))
    return {"max": float(flow[i]), "at": (float(u1[i]), float(u2[i]))}


def nagumo_bench4(starts=200, seed=1):
    """Largest outward flow f_0 on the face u0 = 1.2 of S for the Lean Benchmark 4 field (local search)."""
    from scipy.optimize import minimize
    sys.path.insert(0, HERE)
    import engineering_payoff as ep

    def neg(x):
        u = np.array([[1.2, *x]])
        if not ep.bench4_in_safe(u)[0]:
            return 10.0
        return -float(ep.bench4_f_vec(u - ep.U4_STAR)[0, 0])

    rng = np.random.default_rng(seed)
    best = -math.inf
    for _ in range(starts):
        x0 = rng.uniform(-2.4, 2.4, 3)
        if neg(x0) == 10.0:
            continue
        r = minimize(neg, x0, method="Nelder-Mead", options={"xatol": 1e-9, "fatol": 1e-12})
        best = max(best, -r.fun)
    return best


def bench5_eigs():
    """Linearisation of the Lean Benchmark 5 vector field (ThreeMachineLossySOS.lean f5_*)."""
    s, co = math.sin, math.cos

    def f(x):
        u1, u2, w1, w2 = x
        ds0, dc0 = s(u1) - s(0.9), co(u1) - co(0.9)
        ds1, dc1 = s(u1 - u2) - s(0.7), co(u1 - u2) - co(0.7)
        ds2, dc2 = s(u2) - s(0.2), co(u2) - co(0.2)
        f3 = -2 * w1 - 1.5 * ds0 + 0.2 * dc0 - ds1 + 0.4 * dc1 - 0.5 * ds2 - 0.2 * dc2
        f4 = -2 * w2 - 0.5 * ds0 - 0.2 * dc0 + ds1 + 0.4 * dc1 - 1.5 * ds2 + 0.2 * dc2
        return np.array([w1, w2, f3, f4])

    x0 = np.array([0.9, 0.2, 0.0, 0.0])
    h = 1e-6
    J = np.column_stack([(f(x0 + h * e) - f(x0 - h * e)) / (2 * h) for e in np.eye(4)])
    ev = np.linalg.eigvals(J)
    imag = sorted({round(abs(z.imag), 10) for z in ev}, reverse=True)
    return {"real": [float(z.real) for z in ev], "imag": imag}


def ssym_exit_times():
    """Time for the fault-on path from x* to leave S_sym(x*) (paper line 535, Table 'tab:cct')."""
    from scipy.integrate import solve_ivp

    def exit_ms(rhs, y0, margin):
        ev = lambda t, y: margin(y)
        ev.terminal, ev.direction = True, -1
        sol = solve_ivp(rhs, [0, 20.0], y0, events=ev, rtol=1e-11, atol=1e-12, max_step=0.01)
        return 100.0 * float(sol.t_events[0][0])

    P6 = math.sin(0.8)
    box6 = lambda y: min(0.4 - abs(y[0]), 1.2 - abs(y[1]))  # S_sym about x* = (0.8, 0)
    fwd6 = exit_ms(lambda t, e: [e[1], -2.0 * e[1] + P6], [0.0, 0.0], box6)
    rev6 = exit_ms(lambda t, e: [e[1], -2.0 * e[1] - P6], [0.0, 0.0], box6)
    # Benchmark 5 fault-on paths as in engineering_payoff.py (b5_fault_3phase, b5_fault_load_step).
    g = lambda d, ds: (math.sin(d) - math.sin(ds)) + 0.4 * (math.cos(ds) - math.cos(d))
    P1 = (math.sin(0.9) + math.sin(0.7)) + 0.4 * ((1 - math.cos(0.9)) + (1 - math.cos(0.7)))

    def f3(t, e):
        u2 = 0.2 + e[1]
        return [e[2], e[3], -2.0 * e[2] + 0.6 * P1, -2.0 * e[3] - g(u2, 0.2) + 0.5 * g(-u2, -0.2)]

    def fl(t, e):
        return [e[2], e[3], -2.0 * e[2] - 0.8 * P1, -2.0 * e[3] - 0.3 * P1]

    box5 = lambda y: min(0.3 - abs(y[0]), 1.0 - abs(y[1]), 0.5 - abs(y[0] - y[1]), 1.2 - abs(y[2]), 1.2 - abs(y[3]))
    return {"b6_fwd": fwd6, "b6_rev": rev6,
            "b5_fault": exit_ms(f3, [0, 0, 0, 0], box5), "b5_trip": exit_ms(fl, [0, 0, 0, 0], box5)}


# ---------------------------------------------------------------------------
# Script logs and committed results
# ---------------------------------------------------------------------------

def read_log(logs, name):
    p = os.path.join(logs, name + ".txt")
    if not os.path.exists(p):
        return None
    with open(p, encoding="utf-8") as f:
        return f.read()


def grab(text, pattern, group=1, conv=float):
    if text is None:
        return None
    m = re.search(pattern, text, re.S)
    if not m:
        return None
    return conv(m.group(group).replace(",", ""))


def load_sos_deg4():
    out = {}
    for b in (1, 2, 3):
        p = os.path.join(ROOT, "results", "sos_deg4", f"bench{b}.json")
        with open(p) as f:
            d = json.load(f)
        out[b] = {"area": d["best"]["area"], "pct": d["best"]["pct_of_S"]}
    return out


def load_family_sweep():
    p = os.path.join(ROOT, "results", "family_sweep", "sweep.csv")
    with open(p, newline="") as f:
        rows = list(csv.DictReader(f))

    def read_time(row, key, line):
        # certificate_family_sweep.py records an absent certificate as an empty cell.
        raw = row.get(key)
        if raw == "" and key.endswith("_entry_ms"):
            return 0.0
        try:
            value = float(raw)
            if not math.isfinite(value) or value < 0:
                raise ValueError
        except (TypeError, ValueError):
            context = " for winner_entry" if key.endswith("_entry_ms") else ""
            raise ValueError(f"sweep.csv:{line}: invalid {key}={raw!r}{context}") from None
        return value

    projective_wins = 0
    baseline = None
    for line, row in enumerate(rows, 2):
        proj = read_time(row, "proj_grid_entry_ms", line)
        quad = max(read_time(row, "quad_sec_entry_ms", line), read_time(row, "quad_grid_entry_ms", line))
        if proj == quad == 0:
            winner = "none"
        elif proj > 1.005 * quad:
            winner = "projective"
        elif quad > 1.005 * proj:
            winner = "quadratic"
        else:
            winner = "tie(<0.5%)"
        if row.get("winner_entry") != winner:
            raise ValueError(f"sweep.csv:{line}: winner_entry={row.get('winner_entry')!r}, expected {winner!r} "
                             f"(projective {proj} ms, best quadratic {quad} ms)")
        projective_wins += winner == "projective"
        if row.get("model") == "n1" and row.get("varied") == "baseline":
            if baseline is not None:
                raise ValueError("sweep.csv: duplicate n1 baseline")
            baseline = {"proj": proj, "exit": read_time(row, "safe_exit_ms", line),
                        "bound": read_time(row, "quad_symmetric_bound_ms", line)}
    if baseline is None:
        raise ValueError("sweep.csv: missing n1 baseline")
    return {"n_points": len(rows), "projective_wins": projective_wins, **baseline}


# ---------------------------------------------------------------------------
# Comparison
# ---------------------------------------------------------------------------

def decimals_of(s):
    s = s.replace(",", "").lstrip("+-")
    return len(s.split(".")[1]) if "." in s else 0


def parse_num(s):
    return float(s.replace(",", "").replace("+", ""))


def compare(paper, regen, cmp="round"):
    if regen is None:
        return None
    p = parse_num(paper)
    if cmp == "ge":  # paper states a lower bound ("over 23x")
        return regen >= p
    tol = 0.5 * 10 ** (-decimals_of(paper))
    return abs(regen - p) <= tol * (1 + 1e-9) + 1e-12


def fmt(v):
    if v is None:
        return ""
    if isinstance(v, (str, F)):
        return str(v)
    if float(v).is_integer() and abs(v) >= 1:
        return str(int(v))
    return f"{v:.6g}" if abs(v) >= 1e-3 else f"{v:.4e}"


def tex_lines():
    with open(TEX, encoding="utf-8") as f:
        return f.read().split("\n")


def locate(lines, hint, literal):
    """Line number (1-based) nearest to hint that contains literal, or None."""
    best = None
    for ln in range(max(1, hint - LOCATOR_WINDOW), min(len(lines), hint + LOCATOR_WINDOW) + 1):
        if literal in lines[ln - 1]:
            if best is None or abs(ln - hint) < abs(best - hint):
                best = ln
    return best


SIGNED_TABLE_LABELS = {
    "breg": "Bregman--Cosine Sublevel", "E": "Classical Energy", "true": "True Safe RoA",
    "sdp": "Degree-4 SOS (V--s SDP", "sos": "Degree-4 SOS (best found",
    "proj": r"\textbf{Projective ", "nagumo": "Nagumo ", "deg4": "4D Degree-4 Polynomial",
    "union": "Composite 4-Projective Union",
}


def locate_signed(lines, hint, literal, rid):
    """Check the expected line only, and the intended cell for a signed table value."""
    if not 1 <= hint <= len(lines):
        return None
    line = lines[hint - 1]
    if not rid.startswith("t"):
        token = r"(?<![\d.+-])" + re.escape(literal) + r"(?!\d|\.\d)"
        return hint if re.search(token, line) else None

    # Tables 1-4 put gains over quadratic in column 4 (sometimes bold).
    # SOS comparisons, Nagumo flows and master-table gains are in column 5.
    cells = line.split(r"\\", 1)[0].split("&")
    # IDs use t<number>_<method>_... or t_master_b<number>_....
    parts = rid.split("_")
    label = "Bench.~" + parts[2][1:] + " " if parts[1] == "master" else SIGNED_TABLE_LABELS[parts[1]]
    if len(cells) < 5 or not cells[0].lstrip().startswith(label):
        return None
    if rid.endswith("_vsq") and not rid.startswith("t_master_"):
        pct = literal + r"\%"
        return hint if cells[3].strip() in ("$" + pct + "$", r"$\mathbf{" + pct + "}$") else None
    # A ratio may precede the percentage in the master table.
    pattern = (r"([+-]?\d+\.\d+) > 0" if rid.endswith("_nagumo")
               else r"\$([+-]?\d+\.\d+)\\%\$")
    values = re.findall(pattern, cells[4])
    return hint if values == [literal] else None


def build_rows(logs=DEFAULT_LOGS, numeric=True):
    """Return the list of row dicts (without the tex location check)."""
    rows = []

    def row(rid, line, paper, regen, source, status=None, note="", tex=None, cmp="round", what=""):
        rows.append({"id": rid, "tex_line": line, "what": what, "paper": paper, "regen": regen,
                     "source": source, "preset": status, "note": note,
                     "tex_literal": tex if tex is not None else paper, "cmp": cmp})

    CF = "closed form"
    NUM = "numeric (this file)"
    pi = math.pi
    S_hex = hexagon_area(GAMMA)
    S_box = 2.4 * 2.4
    ceil1 = pi / 4 * 0.6
    ceil2 = pi / 4 * 1.44
    sos = load_sos_deg4()
    SUP = None  # degree-4 SOS numbers now come from results/sos_deg4 and are compared normally
    SOSSRC = "results/sos_deg4/bench{}.json"

    a1, a2, a3 = B1.volume, B2.volume, B3.volume
    v4, v5, a6, v7, vpq, a_n1 = B4.volume, B5.volume, B6.volume, B7.volume, PQVF.volume, N1.volume

    # --- Abstract / introduction -------------------------------------------------
    row("abs_b3_ratio", 71, "7.05", a3 / ceil1, CF, what="Bench 3 area / quadratic ceiling")
    gains = [100 * (a / sos[k]["area"] - 1) for k, a in ((1, a1), (2, a2), (3, a3))]
    row("abs_sos_gain", 71, "10", min(gains), "results/sos_deg4", what="projective vs deg-4 SOS, abstract low end")
    row("abs_sos_gain_hi", 71, "63", max(gains), "results/sos_deg4", what="projective vs deg-4 SOS, abstract high end")
    row("intro_b1_pct", 106, "62.38", 100 * a1 / S_hex, CF, what="Bench 1 % of S")
    row("intro_b2_pct", 106, "42.73", 100 * a2 / S_box, CF, what="Bench 2 % of S")
    row("intro_b3_pct", 106, "76.95", 100 * a3 / S_hex, CF, what="Bench 3 % of S")
    ceil4 = pi ** 2 / 32 * (0.6 * 1.4 * 1.8 * 1.8)
    ceil5 = pi ** 2 / 32 * (0.6 * 1.0 * 2.4 * 2.4)
    ceil6 = pi / 4 * (0.8 * 2.4)
    ceil7 = unit_ball_volume(8) * float(np.prod([GAMMA - abs(d) for d in D7_STAR]))
    row("intro_b4_ratio", 106, "1.72", v4 / ceil4, CF, what="Bench 4 vol / 4D ceiling")
    row("intro_b5_ratio", 106, "2.19", v5 / ceil5, CF, what="Bench 5 vol / 4D ceiling")
    row("intro_b6_ratio", 107, "2.11", a6 / ceil6, CF, what="Bench 6 area / 2D ceiling")
    row("intro_b7_gram", 107, "246", gram_entries(monomial_basis_size(8, 3, False)) / gram_entries(
        monomial_basis_size(2, 3, True)), CF,
        note="13,530 dense independent Gram entries / 55 in the largest clique block", what="largest-block reduction")

    # --- Benchmark 1 -------------------------------------------------------------------
    row("b1_area_S", 132, "4.32", S_hex, CF, what="Area(S) hexagon")
    row("b1_dist_u1", 137, "0.3", GAMMA - 0.9, CF, what="distance u* to u1=1.2")
    row("b1_dist_u12", 137, "0.5", GAMMA - 0.7, CF, what="distance u* to u1-u2=1.2")
    row("b1_dist_u1_opp", 137, "2.1", GAMMA + 0.9, CF, what="distance to opposite face u1=-1.2")
    row("b1_dist_u12_opp", 137, "1.9", GAMMA + 0.7, CF, what="distance to opposite face u1-u2=-1.2")
    if numeric:
        br = bregman_bench1()
        row("b1_breg_c", 155, "0.0429", br["c"], NUM, what="c_Breg (min of V_Breg on boundary of S)")
        row("b1_breg_area", 155, "0.2012", br["area"], NUM, what="Bregman sublevel area")
        row("b1_breg_pct", 155, "4.66", 100 * br["area"] / S_hex, NUM, what="Bregman % of S")
        row("t1_breg_area", 265, "0.2012", br["area"], NUM, what="Table 1 Bregman area")
        row("t1_breg_pct", 265, "4.66", 100 * br["area"] / S_hex, NUM, what="Table 1 Bregman %")
        row("t1_breg_vsq", 265, "-57.30", 100 * (br["area"] / ceil1 - 1), NUM, what="Table 1 Bregman vs quad",
            note="paper's own rounded inputs give 0.2012/0.4712-1 = -57.30%")
        row("f1_breg_pct", 279, "4.7", 100 * br["area"] / S_hex, NUM, what="Fig 1 caption Bregman %")
    row("cor_b1_ceiling", 177, "0.471239", ceil1, CF, what="3pi/20")
    row("cor_b1_ceiling_pct", 177, "10.91", 100 * ceil1 / S_hex, CF, what="ceiling % of S")
    row("cor_b2_ssym", 180, "1.44", 0.6 * 2.4, CF, what="S_sym area Bench 2")
    row("cor_b2_ceiling", 182, "1.130973", ceil2, CF, what="9pi/25")
    row("cor_b2_ceiling_pct", 182, "19.63", 100 * ceil2 / S_box, CF, what="ceiling % of S")
    row("b1_detQ", 250, "401/400", F(3, 4) * F(3, 2) - F(7, 20) ** 2, CF,
        tex=r"\det Q = \frac{401}{400}", cmp="exact", what="det Q (exact rational)")
    row("b1_uc1", 250, "0.05377", B1.centre[0], CF, what="centre u_c[0]")
    row("b1_uc2", 250, "0.01521", B1.centre[1], CF, what="centre u_c[1]")
    row("b1_R2", 250, "0.858843", B1.R2, CF, what="R^2")
    row("b1_area", 250, "2.694767", a1, CF, what="Area(Omega_c)")
    row("b1_pct", 250, "62.38", 100 * a1 / S_hex, CF, what="% of S")
    hexv = [(1.2, 0), (1.2, 1.2), (0, 1.2), (-1.2, 0), (-1.2, -1.2), (0, -1.2)]
    row("b1_Lmin_S", 250, "0.08", min(1 - 3 * (x - 0.9) + 0.1 * (y - 0.2) for x, y in hexv), CF,
        what="min of L over the hexagon S")
    sl1 = B1.face_slacks(sym_faces(HEX, GAMMA))
    row("b1_slack", 250, "0.009107", min(sl1), CF, what="tightest face slack",
        note=f"attained on face index {int(np.argmin(sl1))} (0..5 = +u1,-u1,+u2,-u2,+(u1-u2),-(u1-u2))")
    if numeric:
        rk1 = bench1_rk4_grid()
        row("b1_rk4_safe", 253, "100", 100 * rk1["safe_frac"], NUM, what="true safe RoA % (RK4)")
    # Table 1
    row("t1_ceil_area", 266, "0.4712", ceil1, CF, what="Table 1 ceiling area")
    row("t1_ceil_pct", 266, "10.91", 100 * ceil1 / S_hex, CF, what="Table 1 ceiling %")
    row("t1_sdp_area", 267, "0.3307", None, "none", "no generator",
        note=f"V-s SDP baseline; internal check: 0.3307/4.32 = {100*0.3307/4.32:.2f}%, vs quad {100*(0.3307/ceil1-1):.2f}%",
        what="Table 1 deg-4 SOS (V-s SDP) area")
    row("t1_sdp_pct", 267, "7.66", None, "none", "no generator", what="Table 1 V-s SDP %")
    row("t1_sdp_vsq", 267, "-29.82", None, "none", "no generator", what="Table 1 V-s SDP vs quad")
    row("t1_sos_area", 268, "1.9809", sos[1]["area"], SOSSRC.format(1), SUP, what="Table 1 deg-4 SOS best found")
    row("t1_sos_pct", 268, "45.85", sos[1]["pct"], SOSSRC.format(1), SUP, what="Table 1 deg-4 SOS %")
    row("t1_sos_vsq", 268, "+320.35", 100 * (sos[1]["area"] / ceil1 - 1), SOSSRC.format(1), SUP,
        what="Table 1 deg-4 SOS vs quad")
    row("t1_proj_area", 269, "2.6948", a1, CF, what="Table 1 projective area")
    row("t1_proj_pct", 269, "62.38", 100 * a1 / S_hex, CF, what="Table 1 projective %")
    row("t1_proj_vsq", 269, "+471.85", 100 * (a1 / ceil1 - 1), CF, what="Table 1 projective vs quad")
    row("t1_proj_vsos", 269, "+36.0", 100 * (a1 / sos[1]["area"] - 1), SOSSRC.format(1), SUP,
        what="Table 1 projective vs deg-4 SOS")
    row("t1_true_area", 271, "4.3200", S_hex, CF, note="S is positively invariant (paper's argument); equals Area(S)",
        what="Table 1 true safe RoA area")
    row("t1_true_vsq", 271, "+816.73", 100 * (S_hex / ceil1 - 1), CF, what="Table 1 true RoA vs quad")
    row("f1_ceil_pct", 279, "10.9", 100 * ceil1 / S_hex, CF, what="Fig 1 caption ceiling %")
    row("f1_pct", 279, "62.38", 100 * a1 / S_hex, CF, what="Fig 1 caption projective %")
    row("f1_ratio", 279, "5.72", a1 / ceil1, CF, what="Fig 1 caption ratio")

    # --- Benchmark 2 -------------------------------------------------------------------
    wn = math.sqrt(math.cos(0.9))
    row("b2_area_S", 295, "5.76", S_box, CF, what="Area(S) box")
    row("b2_wn", 295, "0.788", wn, CF, what="omega_n")
    row("b2_dcrit", 295, "1.577", 2 * wn, CF, what="D_crit")
    row("b2_zeta", 295, "0.95", 1.5 / (2 * wn), CF, what="zeta")
    if numeric:
        rk2 = bench2_rk4_grid()
        row("b2_rk4_npts", 295, "160,801", rk2["n_points"], NUM, tex="160{,}801", what="grid states")
        row("b2_rk4_exit", 295, "8.75", 100 * (1 - rk2["safe_frac"]), NUM, what="% of S exiting")
        row("b2_rk4_area", 295, "5.2560", rk2["safe_frac"] * S_box, NUM, what="true safe RoA area")
        row("b2_rk4_pct", 295, "91.25", 100 * rk2["safe_frac"], NUM, what="true safe RoA %")
        row("t2_true_area", 327, "5.2560", rk2["safe_frac"] * S_box, NUM, what="Table 2 true RoA area")
        row("t2_true_pct", 327, "91.25", 100 * rk2["safe_frac"], NUM, what="Table 2 true RoA %")
        row("t2_true_vsq", 327, "+364.74", 100 * (rk2["safe_frac"] * S_box / ceil2 - 1), NUM,
            what="Table 2 true RoA vs quad", note="the rounded area 5.2560 gives +364.73; the unrounded grid area gives +364.74")
        row("t2_exit_pct", 327, "8.75", 100 * (1 - rk2["safe_frac"]), NUM, what="Table 2 exit %")
        row("f2_exit_pct", 335, "8.75", 100 * (1 - rk2["safe_frac"]), NUM, what="Fig 2 caption exit %")
    row("b2_ssym", 297, "1.44", 1.44, CF, what="S_sym area")
    row("b2_ceil", 297, "1.1310", ceil2, CF, what="9pi/25")
    row("b2_ceil_pct", 297, "19.63", 100 * ceil2 / S_box, CF, what="ceiling %")
    if numeric:
        en = energy_bench2()
        row("b2_cE", 297, "0.024254", en["c"], NUM, what="c_E")
        row("b2_E_area", 297, "0.1951", en["area"], NUM, what="energy sublevel area")
        row("b2_E_pct", 297, "3.39", 100 * en["area"] / S_box, NUM, what="energy %")
        row("b2_E_ratio", 297, "12.6", a2 / en["area"], NUM, what="Omega_c2 area / energy area")
        row("b2_E_lo", 297, "0.634", en["lo"], NUM, what="U(delta)<=c_E interval, lower end")
        row("b2_E_width", 297, "0.566", 1.2 - en["lo"], NUM, what="width of that interval")
        row("t2_E_area", 321, "0.1951", en["area"], NUM, what="Table 2 energy area")
        row("t2_E_pct", 321, "3.39", 100 * en["area"] / S_box, NUM, what="Table 2 energy %")
        row("t2_E_vsq", 321, "-82.75", 100 * (en["area"] / ceil2 - 1), NUM, what="Table 2 energy vs quad")
        row("f2_E_pct", 335, "3.4", 100 * en["area"] / S_box, NUM, what="Fig 2 caption energy %")
        row("t_master_b2_energy", 624, "12.6", a2 / en["area"], NUM, what="master table x energy")
    # Omega_c2 on omega = 0: (d-0.9)^2 = 0.48 (1 - 3.1 (d-0.9))
    r = np.roots([1.0, 0.48 * 3.1, -0.48])
    lo2, hi2 = 0.9 + min(r), 0.9 + max(r)
    row("b2_span_lo", 297, "-0.861", lo2, CF, what="Omega_c2 on omega=0, lower")
    row("b2_span_hi", 297, "1.173", hi2, CF, what="Omega_c2 on omega=0, upper")
    row("b2_span_w", 297, "2.033", hi2 - lo2, CF, what="width")
    if numeric:
        row("b2_span_ratio", 297, "3.6", (hi2 - lo2) / (1.2 - en["lo"]), NUM, what="width ratio")
    row("b2_detQ", 305, "711/400", F(1) * F(19, 10) - F(7, 20) ** 2, CF,
        tex=r"\det Q_2 = \frac{711}{400}", cmp="exact", what="det Q2")
    row("b2_xc1", 305, "0.12835", B2.centre[0], CF, what="centre[0]")
    row("b2_xc2", 305, "0.07899", B2.centre[1], CF, what="centre[1]")
    row("b2_R2", 305, "1.04463", B2.R2, CF, what="R^2")
    row("b2_area", 307, "2.461534", a2, CF, what="Area(Omega_c2)")
    row("b2_pct", 307, "42.73", 100 * a2 / S_box, CF, what="% of S")
    row("b2_vsq", 307, "+117.65", 100 * (a2 / ceil2 - 1), CF, what="+% over ceiling")
    row("b2_ratio", 307, "2.18", a2 / ceil2, CF, what="ratio to ceiling")
    sl2 = B2.face_slacks(sym_faces([(1, 0), (0, 1)], GAMMA))
    row("b2_slack", 309, "0.014944", min(sl2), CF, what="tightest face slack",
        note=f"attained on face index {int(np.argmin(sl2))} (0 = delta<=1.2)")
    row("b2_Lmin", 309, "0.152611", B2.min_L(), CF, what="min L2 on Omega")
    row("t2_ceil_area", 322, "1.1310", ceil2, CF, what="Table 2 ceiling")
    row("t2_ceil_pct", 322, "19.63", 100 * ceil2 / S_box, CF, what="Table 2 ceiling %")
    row("t2_sdp_area", 323, "0.7473", None, "none", "no generator",
        note=f"internal check: 0.7473/5.76 = {100*0.7473/5.76:.2f}%, vs quad {100*(0.7473/ceil2-1):.2f}%",
        what="Table 2 V-s SDP area")
    row("t2_sdp_pct", 323, "12.97", None, "none", "no generator", what="Table 2 V-s SDP %")
    row("t2_sdp_vsq", 323, "-33.92", None, "none", "no generator", what="Table 2 V-s SDP vs quad")
    row("t2_sos_area", 324, "2.2453", sos[2]["area"], SOSSRC.format(2), SUP, what="Table 2 deg-4 SOS")
    row("t2_sos_pct", 324, "38.98", sos[2]["pct"], SOSSRC.format(2), SUP, what="Table 2 deg-4 SOS %")
    row("t2_sos_vsq", 324, "+98.53", 100 * (sos[2]["area"] / ceil2 - 1), SOSSRC.format(2), SUP,
        what="Table 2 deg-4 SOS vs quad")
    row("t2_proj_area", 325, "2.4615", a2, CF, what="Table 2 projective area")
    row("t2_proj_pct", 325, "42.73", 100 * a2 / S_box, CF, what="Table 2 projective %")
    row("t2_proj_vsq", 325, "+117.65", 100 * (a2 / ceil2 - 1), CF, what="Table 2 projective vs quad")
    row("t2_proj_vsos", 325, "+9.6", 100 * (a2 / sos[2]["area"] - 1), SOSSRC.format(2), SUP,
        what="Table 2 projective vs SOS")
    row("f2_ceil_pct", 335, "19.6", 100 * ceil2 / S_box, CF, what="Fig 2 caption ceiling %")
    row("f2_pct", 335, "42.73", 100 * a2 / S_box, CF, what="Fig 2 caption projective %")
    row("f2_ratio", 335, "2.18", a2 / ceil2, CF, what="Fig 2 caption ratio")

    # --- Benchmark 3 -------------------------------------------------------------------
    row("b3_area_S", 348, "4.32", S_hex, CF, what="Area(S)")
    row("b3_alpha", 348, "21.8", math.degrees(math.atan(0.4)), CF, what="arctan(0.4) in degrees")
    if numeric:
        ng = nagumo_bench3()
        row("b3_nagumo", 353, "+0.0970", ng["max"], NUM,
            note=f"max of f.n with n = (1,-1) (not unit), attained at u = {ng['at']}; with unit normal it is {ng['max']/math.sqrt(2):.4f}",
            what="outward normal flow on u1-u2=1.2")
        row("t3_nagumo", 379, "+0.0970", ng["max"], NUM, what="Table 3 outward flow")
    row("b3_ceil", 356, "0.4712", ceil1, CF, what="3pi/20")
    row("b3_ceil_pct", 356, "10.91", 100 * ceil1 / S_hex, CF, what="ceiling %")
    row("b3_sos_area", 356, "2.0377", sos[3]["area"], SOSSRC.format(3), SUP, what="deg-4 SOS area")
    row("b3_sos_pct", 356, "47.17", sos[3]["pct"], SOSSRC.format(3), SUP, what="deg-4 SOS %")
    row("b3_detQ", 362, "19/20", F(1) * F(6, 5) - F(1, 2) ** 2, CF,
        tex=r"\det Q_3 = \frac{19}{20}", cmp="exact", what="det Q3")
    row("b3_Lmin", 362, "0.1340", B3.min_L(), CF, what="min L3 on Omega",
        note="closed form min of L3 over the ellipse; dense boundary sampling agrees (0.13404); Lean proves only L3 >= 1/10")
    sl3 = B3.face_slacks(sym_faces(HEX, GAMMA))
    row("b3_slack", 362, "0.007266", min(sl3), CF, what="tightest face slack",
        note=f"all six slacks: {[round(x, 6) for x in sl3]}")
    row("b3_area", 364, "3.3245", a3, CF, what="Area(Omega_c3)")
    row("b3_pct", 364, "76.95", 100 * a3 / S_hex, CF, what="% of S")
    row("b3_ratio", 364, "7.05", a3 / ceil1, CF, what="ratio to ceiling")
    row("b3_vsos_x", 364, "1.63", a3 / sos[3]["area"], SOSSRC.format(3), SUP, what="x deg-4 SOS")
    row("b3_vsos_pct", 364, "+63.2", 100 * (a3 / sos[3]["area"] - 1), SOSSRC.format(3), SUP, what="+% vs SOS")
    row("t3_ceil", 380, "0.4712", ceil1, CF, what="Table 3 ceiling")
    row("t3_ceil_pct", 380, "10.91", 100 * ceil1 / S_hex, CF, what="Table 3 ceiling %")
    row("t3_sos_area", 381, "2.0377", sos[3]["area"], SOSSRC.format(3), SUP, what="Table 3 SOS")
    row("t3_sos_pct", 381, "47.17", sos[3]["pct"], SOSSRC.format(3), SUP, what="Table 3 SOS %")
    row("t3_sos_vsq", 381, "+332.40", 100 * (sos[3]["area"] / ceil1 - 1), SOSSRC.format(3), SUP,
        what="Table 3 SOS vs quad")
    row("t3_proj_area", 382, "3.3245", a3, CF, what="Table 3 projective")
    row("t3_proj_pct", 382, "76.95", 100 * a3 / S_hex, CF, what="Table 3 projective %")
    row("t3_proj_vsq", 382, "+605.47", 100 * (a3 / ceil1 - 1), CF, what="Table 3 projective vs quad",
        note="the rounded area 3.3245 gives +605.48; the unrounded area 3.32445 gives +605.47")
    row("t3_proj_vsos", 382, "+63.2", 100 * (a3 / sos[3]["area"] - 1), SOSSRC.format(3), SUP,
        what="Table 3 projective vs SOS")
    row("f3_ceil_pct", 390, "10.91", 100 * ceil1 / S_hex, CF, what="Fig 3 caption ceiling %")
    row("f3_sos_new_pct", 390, "47.17", sos[3]["pct"], SOSSRC.format(3), what="Fig 3 caption committed SOS %")
    row("f3_pct", 390, "76.95", 100 * a3 / S_hex, CF, what="Fig 3 caption projective %")
    row("f3_ratio", 390, "7.05", a3 / ceil1, CF, what="Fig 3 caption ratio")
    row("f3_vsos", 390, "1.63", a3 / sos[3]["area"], SOSSRC.format(3), SUP, what="Fig 3 caption x SOS")
    row("disc_b1_vsos", 395, "+36.0", 100 * (a1 / sos[1]["area"] - 1), SOSSRC.format(1), SUP, what="B1 vs SOS")
    row("disc_b2_vsos", 395, "+9.6", 100 * (a2 / sos[2]["area"] - 1), SOSSRC.format(2), SUP, what="B2 vs SOS")
    row("disc_b3_vsos", 395, "+63.2", 100 * (a3 / sos[3]["area"] - 1), SOSSRC.format(3), SUP, what="B3 vs SOS")

    # --- Benchmark 4 -------------------------------------------------------------------
    # Vol_4(S) = 2.4^4 * P(|X0 - X1 - X2 - X3| <= 1), X_i ~ U[-1, 1]  (unimodular change to edge coordinates).
    def irwin_hall_cdf(x, n):
        return sum((-1) ** k * math.comb(n, k) * (x - k) ** n for k in range(int(math.floor(x)) + 1)) / math.factorial(n)

    frac4 = F(irwin_hall_cdf(F(5, 2), 4)) - F(irwin_hall_cdf(F(3, 2), 4))
    vol_S4 = float(frac4) * 2.4 ** 4
    row("b4_volS_frac", 408, "115/192", frac4, CF, tex=r"= \frac{115}{192}",
        cmp="exact", what="Vol_4(S)/2.4^4 (exact)")
    row("b4_volS", 408, "19.8720", vol_S4, CF, what="Vol_4(S)")
    widths4 = [GAMMA - abs(a) for a in (0.9, 0.5, 0.3, 0.3)]
    row("b4_ssym_vol", 414, "2.7216", float(np.prod([2 * h for h in widths4])), CF, what="S_sym parallelepiped volume")
    row("b4_ceil", 416, "0.8394", ceil4, CF, what="4D quadratic ceiling")
    row("b4_ceil_pct", 416, "4.22", 100 * ceil4 / vol_S4, CF, what="ceiling %")
    row("b4_vol", 428, "1.4437", v4, CF, what="Vol_4(Omega_c4)")
    row("b4_pct", 428, "7.26", 100 * v4 / vol_S4, CF, what="% of S")
    row("b4_ratio", 428, "1.72", v4 / ceil4, CF, what="ratio to ceiling")
    row("b4_vsq", 428, "+72.0", 100 * (v4 / ceil4 - 1), CF, what="+% over ceiling")
    row("b4_Lmin", 430, "0.2085", B4.min_L(), CF, what="min L4 on Omega")
    row("b4_slack", 430, "0.03859", min(B4.face_slacks(sym_faces(B4_EDGES, GAMMA))), CF, what="tightest face slack",
        note=f"all ten slacks: {[round(x, 6) for x in B4.face_slacks(sym_faces(B4_EDGES, GAMMA))]}; none is 0.008509")
    if numeric:
        n4 = nagumo_bench4()
        row("b4_nagumo", 412, "+0.96", n4, NUM, what="Bench 4 max outward flow on u0 = 1.2 (sampled + Nelder-Mead)")
        row("t4_nagumo", 463, "+0.96", n4, NUM, what="Table 4 outward flow")
    row("t4_ceil", 464, "0.8394", ceil4, CF, what="Table 4 ceiling")
    row("t4_ceil_pct", 464, "4.22", 100 * ceil4 / vol_S4, CF, what="Table 4 ceiling %")
    row("t4_ceil_box", 464, "2.7216", 0.6 * 1.4 * 1.8 * 1.8, CF, what="Table 4 parallelepiped volume")
    row("t4_proj_vol", 466, "1.4437", v4, CF, what="Table 4 projective vol")
    row("t4_proj_pct", 466, "7.26", 100 * v4 / vol_S4, CF, what="Table 4 projective %")
    row("t4_proj_vsq", 466, "+71.99", 100 * (v4 / ceil4 - 1), CF, what="Table 4 projective vs quad",
        note="1.44368/0.83940 - 1 = 71.99%; line 428 prints +72.0% (one digit fewer, matched)")
    eng = read_log(logs, "engineering_payoff")
    ENG = "engineering_payoff.py log"
    deg4 = grab(eng, r"\[1B\].*?Vol_4 = ([0-9.]+)")
    deg4p = grab(eng, r"\[1B\].*?Fraction of S = ([0-9.]+)%")
    union = grab(eng, r"Composite Union Vol_4 = ([0-9.]+)")
    unionp = grab(eng, r"Composite Union Vol_4 = [0-9.]+ \(([0-9.]+)% of S")
    mc_p = grab(eng, r"\[1A\].*?Fraction of S = ([0-9.]+)%")
    mc_lo = grab(eng, r"95% CI: \[([0-9.]+)%")
    mc_hi = grab(eng, r"95% CI: \[[0-9.]+%, ([0-9.]+)%\]")
    mc_v = grab(eng, r"4D Volume\s+= ([0-9.]+)")
    eng_note = ("engineering_payoff.py uses u* = (0.9, 0.7, 0.4, 0.2) and a vector field without the "
                "reference-bus term; FiveBusLossySOS.lean uses u* = (0.9, 0.4, 0.1, -0.2) with that term")
    row("t4_deg4_vol", 465, "0.9511", deg4, ENG, note=eng_note, what="Table 4 deg-4 polynomial baseline vol")
    row("t4_deg4_pct", 465, "4.79", deg4p, ENG, what="Table 4 deg-4 %")
    row("t4_deg4_vsq", 465, "+13.31", None if deg4 is None else 100 * (deg4 / ceil4 - 1), ENG, what="Table 4 deg-4 vs quad")
    row("t4_union_vol", 467, "1.5488", union, ENG, note=eng_note, what="Table 4 composite union vol (MC estimate)")
    row("t4_union_pct", 467, "7.79", unionp, ENG, what="Table 4 union %")
    row("t4_union_vsq", 467, "+84.51", None if union is None else 100 * (union / ceil4 - 1), ENG,
        what="Table 4 union vs quad")
    row("t4_mc_vol", 468, "19.6113", mc_v, ENG, note=eng_note, what="Table 4 true safe RoA (MC)")
    row("t4_mc_pct", 468, "98.69", mc_p, ENG, what="Table 4 MC %")
    row("t4_mc_lo", 468, "98.59", mc_lo, ENG, what="Table 4 MC CI low")
    row("t4_mc_hi", 468, "98.79", mc_hi, ENG, what="Table 4 MC CI high")
    row("t4_mc_n", 468, "50,000", grab(eng, r"MC RK4, N=([0-9]+)"), ENG, tex="50{,}000", what="MC samples")
    row("t_master_b4_union", 626, "1.85", None if union is None else union / ceil4, ENG, what="master union x ceiling")

    # --- Benchmark 5 -------------------------------------------------------------------
    vol_S5 = hexagon_area(GAMMA) * 2.4 ** 2  # hexagon in (u1, u2) x box in (w1, w2)
    row("b5_volS", 475, "24.8832", vol_S5, CF, what="Vol_4(S_5)")
    eg = bench5_eigs()
    row("b5_eig_re", 475, "-1", float(np.mean(eg["real"])), CF, tex="-1 \\pm", what="eigenvalue real parts (mean)",
        note=f"real parts {', '.join(f'{x:.6f}' for x in eg['real'])}")
    row("b5_eig_im1", 475, "1.2314", eg["imag"][0], CF, what="eigenvalue imag part 1")
    row("b5_eig_im2", 475, "0.7825", eg["imag"][1], CF, what="eigenvalue imag part 2")
    row("b5_Lmin", 482, "0.2255", B5.min_L(), CF, what="min L5 on Omega")
    row("b5_slack", 482, "0.01753", min(B5.face_slacks(sym_faces(B5_ROWS, GAMMA))), CF, what="tightest face slack")
    row("b5_vol", 482, "2.3336", v5, CF, what="Vol_4(Omega_c5)")
    row("b5_pct", 482, "9.38", 100 * v5 / vol_S5, CF, what="% of S5")
    row("b5_ratio", 482, "2.19", v5 / ceil5, CF, what="ratio to ceiling")
    row("b5_vsq", 482, "+118.9", 100 * (v5 / ceil5 - 1), CF, what="+% over ceiling")
    row("b5_ceil", 482, "1.0659", ceil5, CF, note="pi^2/32 * (0.6*1.0 parallelogram in (u1,u2)) * 2.4^2",
        what="4D quadratic ceiling")
    row("b5_ceil_pct", 482, "4.28", 100 * ceil5 / vol_S5, CF, what="ceiling %")

    # --- Benchmark 6 -------------------------------------------------------------------
    row("b6_area_S", 486, "5.76", S_box, CF, what="Area(S6)")
    row("b6_damp_drop", 493, "25", 100 * (1 - 1.5 / 2), CF, what="damping drop %")
    lo6, hi6 = B6.coord_range(0)
    row("b6_u_lo", 499, "-1.1080", lo6, CF, what="u range lower")
    row("b6_u_hi", 499, "+1.1680", hi6, CF, what="u range upper")
    row("b6_cross", 499, "+0.1680", hi6 - 1.0, CF, what="crossing beyond u_sat")
    row("b6_Lmin", 499, "0.1828", B6.min_L(), CF, what="min L6 on Omega")
    row("b6_area", 499, "3.1758", a6, CF, what="Area(Omega_c6)")
    row("b6_pct", 499, "55.13", 100 * a6 / S_box, CF, what="% of S6")
    row("b6_ratio", 499, "2.11", a6 / ceil6, CF, what="ratio to ceiling")
    row("b6_vsq", 499, "+110.6", 100 * (a6 / ceil6 - 1), CF, what="+% over ceiling")
    row("b6_ceil", 499, "1.5080", ceil6, CF, what="2D quadratic ceiling (pi/4 * 0.8 * 2.4)")
    row("b6_ceil_pct", 499, "26.18", 100 * ceil6 / S_box, CF, what="ceiling %")
    z, om = F(1) - F(4, 5), F(1, 10)
    V6 = (F(3, 5) * z * z + F(3, 5) * z * om + F(4, 5) * om * om) / (1 - F(5, 2) * z - F(3, 5) * om)
    row("b6_V_at_switch", 502, "1/10", V6, CF, tex="V_6=1/10<c_6", cmp="exact", what="V6 at (1, 1/10)")
    row("b6_mode_gap", 502, "1/20", F(2) * om - F(3, 2) * om, CF, tex="differ by $1/20$", cmp="exact",
        what="difference of omega-dot between modes at (1, 1/10)")
    row("f6_area", 507, "3.1758", a6, CF, what="Fig 6 caption area")
    row("f6_pct", 507, "55.13", 100 * a6 / S_box, CF, what="Fig 6 caption %")

    # --- Benchmark 7 -------------------------------------------------------------------
    # Nonconstant degree <= 3 basis for the dense W Gram matrix (Phi vanishes to second order at
    # the equilibrium). The lateral blocks of NineBusSparseSOS.lean use the 9 nonconstant
    # monomials in 2 variables; the star-coupling block keeps the constant (10 monomials).
    n4, n8 = monomial_basis_size(4, 3, False), monomial_basis_size(8, 3, False)
    n_lat, n_star = monomial_basis_size(2, 3, False), monomial_basis_size(2, 3, True)
    g4, g8, g_lat, g_star = gram_entries(n4), gram_entries(n8), gram_entries(n_lat), gram_entries(n_star)
    g_total = 4 * g_lat + g_star  # four lateral blocks plus the star-coupling block
    row("b7_formula", 513, "1", F(math.comb(8 + 3, 3) - n8), CF, tex=r"\binom{d+3}{3}-1", cmp="exact",
        what="basis formula omits exactly the constant")
    row("b7_basis4", 513, "34", n4, CF, what="dense monomial basis d=4 (no constant)")
    row("b7_basis8", 513, "164", n8, CF, what="dense monomial basis d=8 (no constant)")
    row("b7_vars4", 513, "595", g4, CF, what="independent Gram entries d=4")
    row("b7_vars8", 513, "13,530", g8, CF, tex="13{,}530", what="independent Gram entries d=8")
    row("b7_dense_ratio", 513, "22.7", g8 / g4, CF, what="independent-entry ratio d=8 / d=4")
    row("b7_lateral_vars", 519, "45", g_lat, CF, what="lateral clique independent Gram entries")
    row("b7_star_vars", 519, "55", g_star, CF, what="star-coupling block independent Gram entries")
    row("b7_gram_red", 519, "246", g8 / g_star, CF, what="largest-block reduction")
    row("b7_total_vars", 519, "235", g_total, CF, what="independent Gram entries over the five blocks")
    row("b7_total_ratio", 519, "57.6", g8 / g_total, CF, what="total reduction")
    vol_S7 = 2.4 ** 8
    lo7, hi7 = B7.coord_range(0)
    row("b7_vol", 521, "1.0932", v7, CF, what="Vol_8(Omega_c7)")
    row("b7_pct", 521, "0.0993", 100 * v7 / vol_S7, CF, what="% of S7")
    row("b7_volS", 521, "1100.7531", vol_S7, CF, what="Vol_8(S7)")
    row("b7_ratio", 521, "1.26", v7 / ceil7, CF, what="ratio to ceiling")
    row("b7_vsq", 521, "+26.0", 100 * (v7 / ceil7 - 1), CF, what="+% over ceiling")
    row("b7_ceil", 521, "0.8679", ceil7, CF, what="8D quadratic ceiling")
    row("b7_e0_lo", 521, "-0.9679", lo7, CF, what="e0 range lower")
    row("b7_e0_hi", 521, "0.2479", hi7, CF, what="e0 range upper")
    row("b7_Lmin", 521, "0.2562", B7.min_L(), CF, what="min L7 on Omega")

    # --- Clearing times along prescribed fault-on paths ----------------------------------
    ss = ssym_exit_times()
    SS = "numeric (this file): fault-on exit time of S_sym"
    sec = lambda block, label: grab(eng, block + r".*?" + label + r"\s*:\s*([0-9.]+) ms")
    blk_f6, blk_r6 = r"Path: Forward path \(electrical", r"Path: Reverse path \(mechanical"
    blk_f5, blk_r5 = r"Path: Forward path at machine 1", r"Path: Reverse path \(-0.8"
    keys6 = ("Same-Q quadratic exit", r"S_sym \(quadratic ceiling\)", "Projective Omega_6 exit", r"Simulated survival \(RK45\)")
    keys5 = ("Same-Q quadratic exit", r"S_sym \(quadratic ceiling\)", "Projective Omega_5 exit", r"Simulated survival \(RK45\)")
    f6 = [sec(blk_f6, k) for k in keys6]
    r6 = [sec(blk_r6, k) for k in keys6]
    f5 = [sec(blk_f5, k) for k in keys5]
    r5 = [sec(blk_r5, k) for k in keys5]
    ratio = lambda a, b: None if a is None or b is None else a / b
    row("cct_text_proj_rev", 535, "433.9", r6[2], ENG, what="2D reverse-path projective exit (text)")
    row("cct_text_ssym2", 535, "159.5", ss["b6_rev"], SS, what="2D S_sym exit (text)")
    row("cct_text_ratio2", 535, "2.72", ratio(r6[2], ss["b6_rev"]), ENG + " / S_sym exit", what="2D reverse ratio (text)")
    row("cct_text_proj_4d", 535, "132.9", r5[2], ENG, what="4D reverse-path projective exit (text)")
    row("cct_text_ssym4", 535, "85.9", ss["b5_trip"], SS, what="4D S_sym exit (text)")
    row("cct_text_ratio4", 535, "1.55", ratio(r5[2], ss["b5_trip"]), ENG + " / S_sym exit", what="4D reverse ratio (text)")
    row("cct_text_fwd2", 535, "0.57", ratio(f6[2], ss["b6_fwd"]), ENG + " / S_sym exit", what="2D forward ratio (text)")
    row("cct_text_fwd4", 535, "0.65", ratio(f5[2], ss["b5_fault"]), ENG + " / S_sym exit", what="4D forward ratio (text)")
    row("abs_cct2", 71, "2.72", ratio(r6[2], ss["b6_rev"]), ENG + " / S_sym exit", what="abstract 2D ratio")
    row("abs_cct4", 71, "1.55", ratio(r5[2], ss["b5_trip"]), ENG + " / S_sym exit", what="abstract 4D ratio")
    for rid, line, vals, ss_key, printed in (
        ("cct_b6f", 547, f6, "b6_fwd", ("65.7", "159.5", "91.6", "120.9", "0.57")),
        ("cct_b6r", 548, r6, "b6_rev", ("65.7", "159.5", "433.9", "599.1", "2.72")),
        ("cct_b5f", 549, f5, "b5_fault", ("48.8", "103.5", "67.6", "83.9", "0.65")),
        ("cct_b5r", 550, r5, "b5_trip", ("32.6", "85.9", "132.9", "301.4", "1.55")),
    ):
        row(rid + "_sameq", line, printed[0], vals[0], ENG, what="same-Q quadratic exit (containment only)")
        row(rid + "_ssym", line, printed[1], vals[1], ENG, what="S_sym exit (script)")
        row(rid + "_ssym_chk", line, printed[1], ss[ss_key], SS, what="S_sym exit (independent ODE event)")
        row(rid + "_proj", line, printed[2], vals[2], ENG, what="projective exit")
        row(rid + "_sim", line, printed[3], vals[3], ENG, what="simulated survival limit (RK45, finite horizon)")
        row(rid + "_ratio", line, printed[4], ratio(vals[2], ss[ss_key]), ENG + " / S_sym exit", what="projective / S_sym")

    # --- P-Q-V-f ---------------------------------------------------------------------------
    vol_Spq = 2.4 * 2.4 * 0.2
    ceil_pq = math.pi / 6 * (0.8 * 2.4 * 0.2)
    zlo, zhi = PQVF.coord_range(0)
    vlo, vhi = PQVF.coord_range(2)
    row("pq_vol", 568, "0.1573", vpq, CF, what="Vol_3(Omega_pqvf)")
    row("pq_pct", 568, "13.65", 100 * vpq / vol_Spq, CF, what="% of S")
    row("pq_volS", 568, "1.1520", vol_Spq, CF, what="Vol_3(S)")
    row("pq_ceil", 568, "0.2011", ceil_pq, CF, what="3D quadratic ceiling")
    row("pq_ceil_pct", 568, "17.45", 100 * ceil_pq / vol_Spq, CF, what="ceiling %")
    row("pq_z_lo", 568, "-1.117", zlo, CF, what="z range lower")
    row("pq_z_hi", 568, "+0.373", zhi, CF, what="z range upper")
    row("pq_z_span", 568, "1.49", zhi - zlo, CF, what="z span")
    row("pq_span_ratio", 568, "1.86", (zhi - zlo) / 0.8, CF, what="span / 0.8")
    row("pq_V_lo", 568, "0.913", 1 + vlo, CF, what="V range lower")
    row("pq_V_hi", 568, "1.087", 1 + vhi, CF, what="V range upper")
    row("t_master_pq", 631, "1.86", (zhi - zlo) / 0.8, CF, what="master table angle span ratio")

    # --- MATPOWER import -------------------------------------------------------------------
    mp = read_log(logs, "matpower_case9")
    MP = "projective_verify.py --matpower log"
    row("mp_resid", 572, "2.1", None if grab(mp, r"max residual ([0-9.e+-]+) p\.u\.") is None
        else grab(mp, r"max residual ([0-9.e+-]+) p\.u\.") * 1e4, MP, tex="2.1 \\times 10^{-4}",
        what="nodal residual (x 1e-4 p.u.)")
    row("mp_d", 572, "8", grab(mp, r"\[SYNTH\] d = ([0-9]+)"), MP, tex="$d=8$", what="dimension")
    row("mp_rx", 572, "0.35", grab(mp, r"G/B=([0-9]+/[0-9]+)", conv=lambda s: float(F(s))), MP, what="R/X")
    row("mp_tw", 572, "1", grab(mp, r"treewidth = ([0-9]+)"), MP, tex="treewidth $1$", what="treewidth")
    row("mp_cliques", 572, "8", grab(mp, r"cliques = ([0-9]+)"), MP, tex="$8$ cliques", what="cliques")
    row("mp_fill", 572, "0", grab(mp, r"fill_in = ([0-9]+)"), MP, tex="fill-in $0$", what="fill-in")

    # --- CBF ------------------------------------------------------------------------------------
    cbf = read_log(logs, "projective_cbf_sim")
    CB = "projective_cbf_sim.py log"
    row("cbf_unf_max", 580, "1.7054", grab(cbf, r"Unfiltered u_nom\] max \|u\| = ([0-9.]+)"), CB, what="unfiltered max|x1|")
    row("cbf_unf_E", 580, "-2.4602", grab(cbf, r"Unfiltered.*?min E = (-?[0-9.]+)"), CB, what="unfiltered min E")
    row("cbf_int", 580, "1,859", grab(cbf, r"Interventions: ([0-9]+)/"), CB, tex="1{,}859", what="interventions")
    row("cbf_steps", 580, "4,000", grab(cbf, r"Interventions: [0-9]+/([0-9]+)"), CB, tex="4{,}000", what="steps")
    row("cbf_mean", 580, "2.99", grab(cbf, r"mean = ([0-9.]+) us"), CB, "machine-dependent", what="mean latency us")
    row("cbf_p99", 580, "4.91", grab(cbf, r"p99 = ([0-9.]+) us"), CB, "machine-dependent", what="p99 latency us")
    row("cbf_max", 580, "0.9994", grab(cbf, r"Projective CBF\]\s+max \|u\| = ([0-9.]+)"), CB, what="filtered max|x1|")
    row("cbf_E", 580, "0.002167", grab(cbf, r"Projective CBF\].*?min E = (-?[0-9.]+)"), CB, what="filtered min E")
    row("cbf_mean_fig", 585, "2.99", grab(cbf, r"mean = ([0-9.]+) us"), CB, "machine-dependent", what="Fig CBF caption latency")
    row("t_master_cbf_max", 633, "0.9994", grab(cbf, r"Projective CBF\]\s+max \|u\| = ([0-9.]+)"), CB, what="master CBF max|x1|")
    row("t_master_cbf_lat", 633, "2.99", grab(cbf, r"mean = ([0-9.]+) us"), CB, "machine-dependent", what="master CBF latency")

    # --- N-1 --------------------------------------------------------------------------------------
    nc = read_log(logs, "n_minus_1_cct")
    NC = "n_minus_1_cct.py log"
    cmpl = read_log(logs, "n_minus_1_comparison")
    CM = "n_minus_1_comparison.py log"
    disk = grab(cmpl, r"Geometric disk\s+([0-9.]+) ms")
    projm = grab(cmpl, r"Lean-certified projective\s+([0-9.]+) ms")
    quadm = grab(cmpl, r"Analytically certified quadratic\s+([0-9.]+) ms")
    row("n1_area", 591, "0.8958", a_n1, CF, what="Omega_N1 area")
    row("n1_area_log", 591, "0.8958", grab(nc, r"Envelope Vol_2\(Om_N1\)\s*:\s*([0-9.]+)"), NC, what="Omega_N1 area (script)")
    row("n1_pct", 591, "20.74", 100 * a_n1 / S_hex, CF, what="% of S_N1")
    row("n1_entry", 591, "98.09", projm, CM, what="projective entry limit")
    row("n1_t_disk", 600, "88.48", disk, CM, what="disk entry limit")
    row("n1_t_proj", 601, "98.09", projm, CM, what="projective entry limit")
    row("n1_t_quad", 602, "103.85", quadm, CM, what="quadratic entry limit")
    row("n1_gap", 606, "5.87", None if projm is None else 100 * (quadm / projm - 1), CM, what="quadratic vs projective %")
    p1 = sum(math.sin(d) + 0.4 * (1 - math.cos(d)) for d in (0.5, 0.3))
    row("n1_sym_bound", 606, "103.95", 100 * 0.7 / (0.8 * p1), CF, what="0.7/(0.8 P1*) symmetry bound")
    fs = load_family_sweep()
    FS = "results/family_sweep/sweep.csv"
    row("n1_sweep_proj", 606, "252.44", fs["proj"], FS, what="best projective entry limit (sweep baseline)")
    row("n1_sweep_exit", 606, "252.45", fs["exit"], FS, what="safe-region exit time (sweep baseline)")
    row("n1_sweep_points", 606, "35", fs["n_points"], FS, tex="$35$", what="sweep parameter points")
    row("n1_sweep_projective_wins", 606, "35", fs["projective_wins"], FS,
        tex="a projective set with the larger entry limit at every one of its $35$ parameter points",
        what="parameter points where projective beats both quadratics on entry time")
    row("n1_bolted", 606, "41.2", grab(nc, r"Bolted.*?Common Kernel-Verified N-1\s*:\s*[0-9.]+ pu \(([0-9.]+) ms\)"), NC,
        what="bolted-fault projective entry")
    row("t_master_n1_area", 634, "0.8958", a_n1, CF, what="master N-1 area")
    row("t_master_n1_pct", 634, "20.74", 100 * a_n1 / S_hex, CF, what="master N-1 %")
    row("t_master_n1_proj", 634, "98.09", projm, CM, what="master N-1 projective ms")
    row("t_master_n1_quad", 634, "103.85", quadm, CM, what="master N-1 quadratic ms")

    # --- Master table (remaining) -------------------------------------------------------------------
    row("t_master_b1", 623, "2.6948", a1, CF, what="master B1 area")
    row("t_master_b1_pct", 623, "62.38", 100 * a1 / S_hex, CF, what="master B1 %")
    row("t_master_b1_ratio", 623, "5.72", a1 / ceil1, CF, what="master B1 ratio")
    row("t_master_b1_sos", 623, "+36.0", 100 * (a1 / sos[1]["area"] - 1), SOSSRC.format(1), SUP, what="master B1 vs SOS")
    row("t_master_b2", 624, "2.4615", a2, CF, what="master B2 area")
    row("t_master_b2_pct", 624, "42.73", 100 * a2 / S_box, CF, what="master B2 %")
    row("t_master_b2_ratio", 624, "2.18", a2 / ceil2, CF, what="master B2 ratio")
    row("t_master_b3", 625, "3.3245", a3, CF, what="master B3 area")
    row("t_master_b3_pct", 625, "76.95", 100 * a3 / S_hex, CF, what="master B3 %")
    row("t_master_b3_ratio", 625, "7.05", a3 / ceil1, CF, what="master B3 ratio")
    row("t_master_b3_sos", 625, "+63.2", 100 * (a3 / sos[3]["area"] - 1), SOSSRC.format(3), SUP, what="master B3 vs SOS")
    row("t_master_b4", 626, "1.4437", v4, CF, what="master B4 vol")
    row("t_master_b4_pct", 626, "7.26", 100 * v4 / vol_S4, CF, what="master B4 %")
    row("t_master_b4_ratio", 626, "1.72", v4 / ceil4, CF, what="master B4 ratio")
    row("t_master_b5", 627, "2.3336", v5, CF, what="master B5 vol")
    row("t_master_b5_pct", 627, "9.38", 100 * v5 / vol_S5, CF, what="master B5 %")
    row("t_master_b5_ratio", 627, "2.19", v5 / ceil5, CF, what="master B5 ratio")
    row("t_master_b5_vsq", 627, "+118.9", 100 * (v5 / ceil5 - 1), CF, what="master B5 +%")
    row("t_master_b6", 628, "3.1758", a6, CF, what="master B6 area")
    row("t_master_b6_pct", 628, "55.13", 100 * a6 / S_box, CF, what="master B6 %")
    row("t_master_b6_ratio", 628, "2.11", a6 / ceil6, CF, what="master B6 ratio")
    row("t_master_b6_vsq", 628, "+110.6", 100 * (a6 / ceil6 - 1), CF, what="master B6 +%")
    row("t_master_b7", 629, "1.0932", v7, CF, what="master B7 vol")
    row("t_master_b7_pct", 629, "0.0993", 100 * v7 / vol_S7, CF, what="master B7 %")
    row("t_master_b7_ratio", 629, "1.26", v7 / ceil7, CF, what="master B7 ratio")
    row("t_master_b7_gram", 629, "246", (164 * 165 / 2) / 55, CF, what="master B7 Gram reduction")
    row("t_master_pq_vol", 631, "0.1573", vpq, CF, what="master P-Q-V-f vol")
    row("t_master_mp", 632, "8", grab(mp, r"cliques = ([0-9]+)"), MP, tex="$8$ cliques", what="master cliques")

    # --- Script-derived Benchmark 1/2 checks (cross-checks of the closed form) -----------------------
    cl = read_log(logs, "certify_lyapunov")
    co = read_log(logs, "certify_second_order")
    row("b1_area_log", 250, "2.694767", grab(cl, r"Certified Area\(Omega_c\) = ([0-9.]+)"), "certify_lyapunov.py log",
        what="Area(Omega_c) (script)")
    row("b1_leaves", 250, "342", grab(cl, r"in ([0-9]+) leaves"), "certify_lyapunov.py log", tex="342-leaf",
        what="interval tree leaves")
    row("b2_area_log", 307, "2.461534", grab(co, r"Area\(Omega_c\) = ([0-9.]+)"), "certify_second_order.py log",
        what="Area(Omega_c2) (script)")
    row("b2_leaves", 309, "3675", grab(co, r"with ([0-9]+) leaves"), "certify_second_order.py log", tex="3,675-leaf",
        what="interval tree leaves")
    return rows


def finalize(rows, lines):
    """Locate each printed value in the tex and assign a status."""
    # An unescaped % starts a TeX comment. Preserve \% and ignore a
    # commented-out value even if it is on the expected line.
    lines = [re.split(r"(?<!\\)(?:\\\\)*%", line, maxsplit=1)[0] for line in lines]
    for r in rows:
        if r["cmp"] == "exact":
            hint = r["tex_line"]
            ln = hint if 1 <= hint <= len(lines) and r["tex_literal"] in lines[hint-1] else None
        elif r["paper"].startswith(("+", "-")):
            ln = locate_signed(lines, r["tex_line"], r["tex_literal"], r["id"])
        else:
            ln = locate(lines, r["tex_line"], r["tex_literal"])
        r["tex_found"] = ln is not None
        r["tex_line_found"] = ln
        preset = r["preset"]
        if preset == "superseded" and not r["tex_found"] and r["regen"] is not None:
            # The paper may already carry the results/sos_deg4 value (separate PR).
            d = decimals_of(r["paper"])
            new = f"{abs(r['regen']):.{d}f}"
            ln2 = locate(lines, r["tex_line"], new)
            if ln2 is not None:
                r.update(tex_found=True, tex_line_found=ln2, status="matched",
                         note=(r["note"] + "; " if r["note"] else "") + "paper already shows the results/sos_deg4 value")
                continue
        if preset in ("superseded", "no generator", "machine-dependent"):
            r["status"] = preset
        elif not r["tex_found"]:
            r["status"] = "mismatched"
        elif r["cmp"] == "exact":
            equal = isinstance(r["regen"], F) and r["regen"] == F(r["paper"])
            r["status"] = "matched" if equal else "mismatched"
        elif r["regen"] is None:
            r["status"] = "not run"
        else:
            r["status"] = "matched" if compare(r["paper"], r["regen"], r["cmp"]) else "mismatched"
    return rows


def write_csv(rows, path):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    cols = ["id", "tex_line", "what", "paper", "regenerated", "status", "source", "note"]
    with open(path, "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(cols)
        for r in rows:
            line = r["tex_line_found"] if r["tex_found"] else f"{r['tex_line']} (NOT FOUND)"
            w.writerow([r["id"], line, r["what"], r["paper"], fmt(r["regen"]), r["status"], r["source"], r["note"]])


FIGURES = [
    ("lyapunov_envelope_comparison.png", 278, "scripts/figures/lyapunov_envelope_comparison.py"),
    ("second_order_envelope_comparison.png", 334, "scripts/figures/second_order_envelope_comparison.py"),
    ("lossy_ring_envelope_comparison.png", 389, "scripts/figures/lossy_ring_envelope_comparison.py"),
    ("bench6_hybrid_gfm.png", 506, "scripts/figures/bench6_hybrid_gfm.py"),
    ("projective_cbf_filter.png", 584, "scripts/figures/projective_cbf_filter.py"),
]


def generator_of(r):
    if r["preset"] == "no generator":
        return "no generator"
    src = r["source"]
    if src.startswith("closed form") or src.startswith("numeric"):
        return "scripts/paper_numbers.py (" + src + ")"
    return src.replace(" log", "")


def write_inventory(rows, path):
    """Markdown inventory: every number compared, its tex line and its generator."""
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write("# Inventory of manuscript numbers and their generators (issue #11)\n\n")
        f.write("Generated by `scripts/paper_numbers.py` from its row list; the comparison results are in "
                "`paper_numbers.csv` and `summary.txt` next to this file. Tex lines refer to "
                "`paper/marcus_2026_projective_lyapunov_microgrids.tex`.\n\n")
        f.write("Scope: table entries and the key in-text numbers (areas, volumes, % of S, ratios to the quadratic "
                "ceiling, certificate geometry, clearing and entry times, Monte Carlo estimates and intervals, CBF "
                "figures). Excluded: Lean build and compile times, and numbers that define the models (parameters, "
                "equilibria, certificate coefficients), which are inputs rather than results.\n\n")
        f.write("Generators: `closed form` and `numeric` rows are computed in `scripts/paper_numbers.py` "
                "(numeric rows are short RK4/quadrature recomputations from the paper's stated definitions; no other "
                "script produces them). Script rows parse the stdout of that script. `results/...` rows read "
                "committed outputs of slow scripts. Degree-4 SOS comparisons use the saved estimates in "
                "`results/sos_deg4/*.json`.\n\n")
        f.write("## Figures\n\n| figure | tex line | generator |\n|---|---|---|\n")
        for name, line, gen in FIGURES:
            f.write(f"| paper/{name} | {line} | {gen} (writes results/reproduce/figures/{name}) |\n")
        f.write("\nBefore this change no script in the repository drew any of the five figures "
                "(`projective_cbf_sim.py` prints the CBF numbers but does not plot).\n\n")
        f.write("## Numbers\n\n| id | tex line | quantity | printed value | generator | status |\n|---|---|---|---|---|---|\n")
        for r in rows:
            line = r.get("tex_line_found") or r["tex_line"]
            f.write(f"| {r['id']} | {line} | {r['what']} | {r['paper']} | {generator_of(r)} | {r.get('status', '')} |\n")


def summarize(rows):
    counts = {s: 0 for s in STATUSES}
    for r in rows:
        counts[r["status"]] += 1
    return counts


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--logs", default=DEFAULT_LOGS, help="directory with script stdout logs")
    ap.add_argument("--out", default=DEFAULT_OUT)
    ap.add_argument("--require-logs", action="store_true", help="fail if any script-derived row is not run")
    ap.add_argument("--no-numeric", action="store_true", help="skip the RK4/quadrature recomputations")
    args = ap.parse_args(argv)

    rows = finalize(build_rows(args.logs, numeric=not args.no_numeric), tex_lines())
    write_csv(rows, args.out)
    write_inventory(rows, os.path.join(os.path.dirname(args.out), "inventory.md"))
    counts = summarize(rows)
    print(f"paper_numbers: {len(rows)} numbers -> {os.path.relpath(args.out, ROOT)}")
    for s in STATUSES:
        print(f"  {s:18s} {counts[s]}")
    bad = [r for r in rows if r["status"] == "mismatched"]
    lost = [r for r in rows if not r["tex_found"]]
    for r in bad:
        print(f"  MISMATCH {r['id']} (tex line {r['tex_line_found']}): paper {r['paper']}, regenerated {fmt(r['regen'])} [{r['source']}]")
    for r in lost:
        print(f"  NOT FOUND in tex near line {r['tex_line']}: {r['tex_literal']!r} ({r['id']})")
    fail = bool(bad or lost or (args.require_logs and counts["not run"]))
    return 1 if fail else 0


if __name__ == "__main__":
    sys.exit(main())
