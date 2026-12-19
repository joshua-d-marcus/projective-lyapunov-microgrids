#!/usr/bin/env python3
"""
network_import.py — Automated MATPOWER (.m) & PyPSA (CSV) Importer,
Chordal Tree Decomposition, Decoupled Clique Putinar SOS Synthesizer, & Lean 4 Emitter.
"""
import csv
import math
import os
import re
from fractions import Fraction

import numpy as np

try:
    import cvxpy as cp
    HAS_CVXPY = True
except ImportError:
    HAS_CVXPY = False


def _frac(x, max_denom=20):
    return Fraction(float(x)).limit_denominator(max_denom)


def _f2l(f: Fraction) -> str:
    if f.denominator == 1:
        return f"({f.numerator} : ℝ)"
    return f"({f.numerator} / {f.denominator} : ℝ)"


def _parse_matlab_matrix(text: str, name: str):
    pat = re.compile(rf"mpc\.{name}\s*=\s*\[(.*?)\];", re.DOTALL)
    m = pat.search(text)
    if not m:
        return []
    rows = []
    for raw_line in m.group(1).splitlines():
        line = raw_line.split("%", 1)[0].strip()
        if not line:
            continue
        for sub in line.split(";"):
            sub = sub.strip()
            if not sub:
                continue
            vals = [float(tok) for tok in re.split(r"[\s,]+", sub) if tok]
            if vals:
                rows.append(vals)
    return rows


def parse_matpower_m(path: str) -> dict:
    """Parse a MATPOWER .m case file into a normalized radial/mesh microgrid network dict."""
    with open(path, "r") as f:
        text = f.read()

    m_mva = re.search(r"mpc\.baseMVA\s*=\s*([0-9eE.+\-]+)", text)
    base_mva = float(m_mva.group(1)) if m_mva else 100.0

    bus_rows = _parse_matlab_matrix(text, "bus")
    gen_rows = _parse_matlab_matrix(text, "gen")
    branch_rows = _parse_matlab_matrix(text, "branch")
    if not bus_rows or not branch_rows:
        raise ValueError(f"Could not parse mpc.bus / mpc.branch from {path}")

    # Identify slack bus (type == 3), fallback to first bus
    slack_ids = [int(r[0]) for r in bus_rows if int(r[1]) == 3]
    slack_id = slack_ids[0] if slack_ids else int(bus_rows[0][0])

    bus_ids = [slack_id] + [int(r[0]) for r in bus_rows if int(r[0]) != slack_id]
    id_to_idx = {bid: idx for idx, bid in enumerate(bus_ids)}
    n_bus = len(bus_ids)

    P_net = np.zeros(n_bus)
    Va_rad = np.zeros(n_bus)
    for r in bus_rows:
        idx = id_to_idx[int(r[0])]
        P_net[idx] -= float(r[2]) / base_mva  # -Pd
        if len(r) > 8:
            Va_rad[idx] = math.radians(float(r[8]))
    for r in gen_rows:
        if len(r) > 7 and int(r[7]) == 0:
            continue
        bid = int(r[0])
        if bid in id_to_idx:
            P_net[id_to_idx[bid]] += float(r[1]) / base_mva  # +Pg

    edges = []
    adj = {i: [] for i in range(n_bus)}
    for r in branch_rows:
        if len(r) > 10 and int(r[10]) == 0:
            continue
        u = id_to_idx[int(r[0])]
        v = id_to_idx[int(r[1])]
        r_pu = float(r[2])
        x_pu = float(r[3])
        z2 = r_pu * r_pu + x_pu * x_pu
        G = r_pu / z2 if z2 > 1e-12 else 0.0
        B = x_pu / z2 if z2 > 1e-12 else 1.0
        edges.append({"u": u, "v": v, "r": r_pu, "x": x_pu, "B": B, "G": G})
        adj[u].append(v)
        adj[v].append(u)

    name = os.path.splitext(os.path.basename(path))[0]
    return {
        "name": name,
        "base_mva": base_mva,
        "n_bus": n_bus,
        "bus_ids": bus_ids,
        "P_net": P_net,
        "Va_rad": Va_rad,
        "edges": edges,
        "adj": adj,
    }


def parse_pypsa_dir(dir_path: str) -> dict:
    """Parse a PyPSA CSV network directory (buses.csv, lines.csv, generators.csv)."""
    buses_p = os.path.join(dir_path, "buses.csv")
    lines_p = os.path.join(dir_path, "lines.csv")
    gens_p = os.path.join(dir_path, "generators.csv")
    if not os.path.exists(buses_p) or not os.path.exists(lines_p):
        raise ValueError(f"Expected buses.csv and lines.csv in {dir_path}")

    with open(buses_p, newline="") as f:
        bus_rows = list(csv.DictReader(f))
    with open(lines_p, newline="") as f:
        line_rows = list(csv.DictReader(f))
    gen_rows = []
    if os.path.exists(gens_p):
        with open(gens_p, newline="") as f:
            gen_rows = list(csv.DictReader(f))

    bus_names = [r.get("name", r.get("bus", str(i))) for i, r in enumerate(bus_rows)]
    # Pick slack if control == 'Slack'
    slack_name = bus_names[0]
    for r, bname in zip(bus_rows, bus_names):
        if str(r.get("control", "")).lower() == "slack":
            slack_name = bname
            break
    ordered = [slack_name] + [b for b in bus_names if b != slack_name]
    name_to_idx = {b: i for i, b in enumerate(ordered)}
    n_bus = len(ordered)

    base_mva = 100.0
    P_net = np.zeros(n_bus)
    for r in gen_rows:
        b = r.get("bus", "")
        if b in name_to_idx:
            p_set = float(r.get("p_set", r.get("p_nom", 0.0)) or 0.0)
            P_net[name_to_idx[b]] += p_set / base_mva

    edges = []
    adj = {i: [] for i in range(n_bus)}
    for r in line_rows:
        u = name_to_idx[r["bus0"]]
        v = name_to_idx[r["bus1"]]
        r_pu = float(r.get("r", 0.1) or 0.1)
        x_pu = float(r.get("x", 0.3) or 0.3)
        z2 = r_pu * r_pu + x_pu * x_pu
        G = r_pu / z2 if z2 > 1e-12 else 0.0
        B = x_pu / z2 if z2 > 1e-12 else 1.0
        edges.append({"u": u, "v": v, "r": r_pu, "x": x_pu, "B": B, "G": G})
        adj[u].append(v)
        adj[v].append(u)

    return {
        "name": os.path.basename(os.path.abspath(dir_path)),
        "base_mva": base_mva,
        "n_bus": n_bus,
        "bus_ids": ordered,
        "P_net": P_net,
        "Va_rad": np.zeros(n_bus),
        "edges": edges,
        "adj": adj,
    }


def chordal_tree_decomposition(net: dict) -> dict:
    """
    Run Maximum Cardinality Search (MCS) on the bus graph to compute chordal fill-in,
    treewidth, and maximal cliques.
    """
    n = net["n_bus"]
    adj = {i: set(net["adj"][i]) for i in range(n)}
    # MCS ordering
    visited = set()
    order = []
    weights = {i: 0 for i in range(n)}
    for _ in range(n):
        cand = max((v for v in range(n) if v not in visited), key=lambda v: (weights[v], -v))
        visited.add(cand)
        order.append(cand)
        for nb in adj[cand]:
            if nb not in visited:
                weights[nb] += 1

    # Elimination & fill-in (reverse MCS order)
    pos = {v: i for i, v in enumerate(order)}
    fill_edges = 0
    cliques = []
    for v in reversed(order):
        higher_nbs = [u for u in adj[v] if pos[u] < pos[v]]
        clique = sorted([v] + higher_nbs)
        cliques.append(set(clique))
        for i in range(len(higher_nbs)):
            for j in range(i + 1, len(higher_nbs)):
                u1, u2 = higher_nbs[i], higher_nbs[j]
                if u2 not in adj[u1]:
                    adj[u1].add(u2)
                    adj[u2].add(u1)
                    fill_edges += 1

    # Filter to maximal cliques
    maximal = []
    for c in sorted(cliques, key=len, reverse=True):
        if not any(c.issubset(m) for m in maximal):
            maximal.append(c)
    maximal_sorted = [sorted(list(c)) for c in maximal]
    max_clique = max(len(c) for c in maximal_sorted)
    return {
        "order": order,
        "fill_edges": fill_edges,
        "cliques": maximal_sorted,
        "treewidth": max_clique - 1,
        "is_tree": (len(net["edges"]) == n - 1 and fill_edges == 0),
    }


U_DEN = 10000          # u* is rounded to a multiple of 1/U_DEN (the Lean trig tables need u* * 10^6 in Z)
G_MAX_DEN = 1000       # G/B is rounded to a fraction with denominator <= G_MAX_DEN
EQ_RESIDUAL_TOL = 1e-3  # p.u.; largest accepted nodal power-balance residual at the rounded equilibrium


def _radial_tree(net: dict):
    n = net["n_bus"]
    if len(net["edges"]) != n - 1:
        raise ValueError("solve_radial_equilibrium currently requires a tree/radial network (|E| = N - 1).")
    parent = {0: -1}
    bfs_order = [0]
    for u in bfs_order:
        for v in net["adj"][u]:
            if v not in parent:
                parent[v] = u
                bfs_order.append(v)
    if len(bfs_order) != n:
        raise ValueError("network is not connected")
    edge_map = {}
    for e in net["edges"]:
        edge_map[(e["u"], e["v"])] = e
        edge_map[(e["v"], e["u"])] = e
    return parent, bfs_order, edge_map


def _flow(B, G, delta):
    """Active power sent from bus i into a series branch, V = 1 p.u., delta = theta_i - theta_j."""
    return B * math.sin(delta) + G * (1.0 - math.cos(delta))


def nodal_mismatch(net: dict, theta) -> np.ndarray:
    """P_i - sum_j flow(i->j) for every non-slack bus i (lossy AC flow, unit voltages)."""
    out = np.array(net["P_net"], dtype=float)
    for e in net["edges"]:
        u, v = e["u"], e["v"]
        out[u] -= _flow(e["B"], e["G"], theta[u] - theta[v])
        out[v] -= _flow(e["B"], e["G"], theta[v] - theta[u])
    return out[1:]


def solve_radial_equilibrium(net: dict) -> dict:
    """
    Solve the lossy AC nodal power balance P_i = sum_j [B_ij sin(theta_i - theta_j)
    + G_ij (1 - cos(theta_i - theta_j))] (unit voltages, bus 0 = slack, theta_0 = 0)
    for a radial network, then round each branch angle u_v = theta_v - theta_parent
    to a multiple of 1/U_DEN.

    No injection is clamped: an infeasible operating point raises ValueError. The
    residual of the original nodal equations at the rounded angles is returned as
    `nodal_residual` and must not exceed EQ_RESIDUAL_TOL.
    """
    from scipy.optimize import fsolve

    n = net["n_bus"]
    parent, bfs_order, edge_map = _radial_tree(net)

    # Initial guess from lossless subtree sums.
    subtree_P = np.array(net["P_net"], dtype=float)
    for u in reversed(bfs_order):
        if parent[u] != -1:
            subtree_P[parent[u]] += subtree_P[u]
    theta0 = np.zeros(n)
    for v in bfs_order[1:]:
        e = edge_map[(parent[v], v)]
        ratio = max(-0.99, min(0.99, subtree_P[v] / e["B"]))
        theta0[v] = theta0[parent[v]] + math.asin(ratio)

    def resid(x):
        th = np.concatenate([[0.0], x])
        return nodal_mismatch(net, th)

    sol, _info, ier, msg = fsolve(resid, theta0[1:], full_output=True, xtol=1e-13)
    theta = np.concatenate([[0.0], sol])
    if ier != 1 or np.max(np.abs(resid(sol))) > 1e-9:
        raise ValueError(f"no AC equilibrium found for the given injections ({msg.strip()})")

    branches = []
    theta_rat = {0: Fraction(0)}
    for v in bfs_order[1:]:
        p = parent[v]
        e = edge_map[(p, v)]
        u = float(theta[v] - theta[p])
        if abs(u) >= math.pi / 2:
            raise ValueError(f"branch {p}->{v} equilibrium angle {u:.4f} rad is outside (-pi/2, pi/2)")
        u_rat = Fraction(round(u * U_DEN), U_DEN)
        theta_rat[v] = theta_rat[p] + u_rat
        G_rat = Fraction(e["G"] / e["B"]).limit_denominator(G_MAX_DEN)
        branches.append({
            "bus": v,
            "parent": p,
            "B": e["B"],
            "G": e["G"],
            "G_rat": G_rat,
            "u_star": u_rat,
            "u_exact": u,
            "p_branch": _flow(e["B"], e["G"], u),
            "p_norm": _flow(e["B"], e["G"], u) / e["B"],
        })

    th_r = np.array([float(theta_rat[i]) for i in range(n)])
    nodal_residual = float(np.max(np.abs(nodal_mismatch(net, th_r)))) if n > 1 else 0.0
    g_ratio_error = max((abs(float(b["G_rat"]) - b["G"] / b["B"]) for b in branches), default=0.0)
    if nodal_residual > EQ_RESIDUAL_TOL:
        raise ValueError(f"rounded equilibrium residual {nodal_residual:.3e} p.u. exceeds {EQ_RESIDUAL_TOL}")

    # Bottleneck edge (largest |u*|, preferring edges at the slack bus) gets index 0.
    branches.sort(key=lambda b: (b["parent"] != 0, -abs(float(b["u_star"]))))
    return {
        "branches": branches,
        "parent": parent,
        "nodal_residual": nodal_residual,
        "g_ratio_error": g_ratio_error,
    }


# ---------------------------------------------------------------------------
# 1D Putinar SOS:  T(x) = S(x) E(x) + W(x)  with S, W Gram-SOS in the given bases
# ---------------------------------------------------------------------------

def _1d_putinar_sos(E_poly, T_poly, vS, vW, den=10000):
    if not HAS_CVXPY:
        raise RuntimeError("cvxpy required for SOS synthesis")
    import projective_verify as pv

    nS, nW = len(vS), len(vW)
    degs = set()
    for a in vW:
        for b in vW:
            degs.add(a[0] + b[0])
    for a in vS:
        for b in vS:
            for me in E_poly:
                degs.add(a[0] + b[0] + me[0])
    degs |= {m[0] for m in T_poly}
    all_m = [(k,) for k in sorted(degs)]

    GS = cp.Variable((nS, nS), symmetric=True)
    GW = cp.Variable((nW, nW), symmetric=True)
    t_m = cp.Variable()
    exprs = {m: 0 for m in all_m}
    for i, mi in enumerate(vW):
        for j, mj in enumerate(vW):
            exprs[(mi[0] + mj[0],)] = exprs[(mi[0] + mj[0],)] + GW[i, j]
    for i, mi in enumerate(vS):
        for j, mj in enumerate(vS):
            for me, ve in E_poly.items():
                m = (mi[0] + mj[0] + me[0],)
                exprs[m] = exprs[m] + float(ve) * GS[i, j]
    cons = [GS >> t_m * np.eye(nS), GW >> t_m * np.eye(nW), t_m >= 1e-6]
    for m in all_m:
        cons.append(exprs[m] == float(T_poly.get(m, Fraction(0))))
    prob = cp.Problem(cp.Maximize(t_m), cons)
    try:
        prob.solve(solver=cp.CLARABEL, verbose=False)
    except cp.error.SolverError:
        return None
    if prob.status not in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE) or t_m.value is None or t_m.value <= 0:
        return None

    def rat(M, n):
        Q = [[Fraction(round(M[i, j] * den), den) for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                Q[i][j] = Q[j][i] = (Q[i][j] + Q[j][i]) / 2
        return Q

    GS_q = rat(GS.value, nS)
    S_p = {}
    for i, mi in enumerate(vS):
        for j, mj in enumerate(vS):
            m = (mi[0] + mj[0],)
            S_p[m] = S_p.get(m, Fraction(0)) + GS_q[i][j]
    W_tgt = pv.poly_add(T_poly, pv.poly_scale(pv.poly_mul(S_p, E_poly), Fraction(-1)))

    GW_q = rat(GW.value, nW)
    mpairs = {}
    for i, mi in enumerate(vW):
        for j, mj in enumerate(vW):
            mpairs.setdefault((mi[0] + mj[0],), []).append((i, j))
    for m in W_tgt:
        if m not in mpairs:
            return None  # monomial outside the span of the W basis
    for m, pairs in mpairs.items():
        cur = sum(GW_q[i][j] for (i, j) in pairs)
        diff = W_tgt.get(m, Fraction(0)) - cur
        if diff != 0:
            diag = [p for p in pairs if p[0] == p[1]]
            if diag:
                GW_q[diag[0][0]][diag[0][0]] += diff
            else:
                GW_q[pairs[0][0]][pairs[0][1]] += diff / 2
                GW_q[pairs[0][1]][pairs[0][0]] += diff / 2

    ldlt_S = pv.exact_ldlt(GS_q)
    ldlt_W = pv.exact_ldlt(GW_q)
    if ldlt_S is None or ldlt_W is None:
        return None
    # Exact identity check: S*E + W == T over Q.
    W_p = {}
    for i, mi in enumerate(vW):
        for j, mj in enumerate(vW):
            m = (mi[0] + mj[0],)
            W_p[m] = W_p.get(m, Fraction(0)) + GW_q[i][j]
    lhs = pv.poly_add(pv.poly_mul(S_p, E_poly), W_p)
    if pv.poly_add(lhs, pv.poly_scale(T_poly, Fraction(-1))):
        return None
    return {"ldlt_S": ldlt_S, "ldlt_W": ldlt_W, "vS": vS, "vW": vW, "margin": float(t_m.value)}


def _1d_ldlt_lean(ldlt, basis, var="x"):
    L, D = ldlt
    terms = []
    for k in range(len(basis)):
        inner = []
        for i in range(k, len(basis)):
            if L[i][k] != 0:
                deg = basis[i][0]
                ms = "(1 : ℝ)" if deg == 0 else (var if deg == 1 else f"{var} ^ {deg}")
                inner.append(ms if L[i][k] == 1 else f"{_f2l(L[i][k])} * ({ms})")
        terms.append(f"{_f2l(D[k])} * ({' + '.join(inner)}) ^ 2")
    return " + ".join(terms)


# Upper bound of Cs*(sin(u+x)-sin u) + Cc*(cos(u+x)-cos u) from SOSReflect.sin_diff_poly_bound
# and SOSReflect.cos_diff_poly_bound (|sin u - s0|, |cos u - c0| <= 1/10000).
def _trig_upper_poly(Cs, Cc, s0, c0):
    import projective_verify as pv
    sin_d = {(1,): c0, (2,): -s0 / 2, (3,): -c0 / 6}
    cos_d = {(1,): -s0, (2,): -c0 / 2, (3,): s0 / 6}
    out = pv.poly_add(pv.poly_mul(Cs, sin_d), pv.poly_mul(Cc, cos_d))
    for C in (Cs, Cc):
        C2 = pv.poly_mul(C, C)
        out = pv.poly_add(out, pv.poly_scale(C2, Fraction(3, 40000)))
        out = pv.poly_add(out, {(2,): Fraction(1, 20000), (4,): Fraction(1, 30000), (6,): Fraction(1, 96)})
        out = pv.poly_add(out, pv.poly_scale(pv.poly_mul(C2, {(2,): Fraction(1)}), Fraction(1, 24) + Fraction(1, 120000)))
    return out


def _round4(x):
    return Fraction(round(x * 10000), 10000)


def _require_decoupled(model):
    if not isinstance(model, str) or model != "decoupled":
        raise ValueError("Certification of coupled network dynamics is unsupported. "
                         "Pass model='decoupled' to use the normalized per-branch surrogate.")


def synthesize_chordal_network(net: dict, gamma_max=Fraction(6, 5), eps_decay=Fraction(1, 50),
                               *, model=None) -> dict:
    """
    Requires model='decoupled'. Generator and line limits are unchecked.

    Synthesize a chordal-sparse projective rational Lyapunov certificate
    V(e) = (sum_k q_k e_k^2) / (1 - w0 e_0) for the decoupled per-branch model

        de_k/dt = f_k(e_k) = -(sin(u_k + e_k) - sin u_k) + g_k (cos(u_k + e_k) - cos u_k),

    with u_k the rounded equilibrium branch angle and g_k the rounded G/B ratio.

    The Lie-derivative numerator is the full quotient-rule numerator
        Phi = L * sum_k 2 q_k e_k f_k + w0 f_0(e_0) * N
            = (2 q_0 e_0 - w0 q_0 e_0^2) f_0                                  [head]
              + sum_{k>0} ( L * 2 q_k e_k f_k + (w0 f_0(e_0)) * q_k e_k^2 )   [branches + star coupling]
    and is certified by three families of 1D Putinar SOS identities:
      head:   (2 q_0 x - w0 q_0 x^2) f_0(x)            <= -eps x^2        on E_0(x) >= 0
      star:   w0 f_0(x)                                <= M (1 - w0 x)    on E_0(x) >= 0
      branch: 2 q_k x f_k(x) + M q_k x^2               <= -eps x^2        on E_k(x) >= 0
    which together give Phi <= -(eps * L_lb) * |e|^2 on Omega_c.
    """
    _require_decoupled(model)
    import projective_verify as pv

    decomp = chordal_tree_decomposition(net)
    eq = solve_radial_equilibrium(net)
    branches = eq["branches"]
    d = len(branches)
    if d < 2:
        raise ValueError("chordal synthesis needs at least two branches")

    u0 = branches[0]["u_star"]
    w0 = Fraction(2) if u0 >= 0 else Fraction(-2)
    c = Fraction(1, 5)
    q_list = [Fraction(1)] * d
    L_lb = Fraction(1, 5)
    L_max = Fraction(5, 2)

    for _ in range(10):
        r = math.sqrt((float(c * w0) / 2) ** 2 + float(c))
        e0_min = -float(c * w0) / 2 - r
        e0_max = -float(c * w0) / 2 + r
        if abs(float(u0) + e0_min) <= float(gamma_max) and abs(float(u0) + e0_max) <= float(gamma_max):
            break
        c = c * Fraction(3, 4)
    # L = 1 - w0 e0 must stay inside [L_lb, L_max] on Omega_c (proved in Lean by nlinarith).
    L_lo_true = min(1 - float(w0) * e0_min, 1 - float(w0) * e0_max)
    L_hi_true = max(1 - float(w0) * e0_min, 1 - float(w0) * e0_max)
    if not (L_lo_true > float(L_lb) + 1e-3 and L_hi_true < float(L_max) - 1e-3):
        raise ValueError(f"denominator range [{L_lo_true:.4f}, {L_hi_true:.4f}] not inside [{L_lb}, {L_max}]")

    for k in range(1, d):
        uk = abs(float(branches[k]["u_star"]))
        avail = max(0.25, float(gamma_max) - uk - 0.05)
        qk_min = float(c * L_max) / (avail * avail)
        q_list[k] = Fraction(max(1, math.ceil(qk_min)))

    trig = []
    for br in branches:
        uk = float(br["u_star"])
        trig.append((_round4(math.sin(uk)), _round4(math.cos(uk))))

    vS6, vW6 = [(1,), (2,)], [(1,), (2,), (3,)]
    vS6c, vW6c = [(0,), (1,), (2,)], [(0,), (1,), (2,), (3,)]
    E0 = {(0,): c, (1,): -c * w0, (2,): -q_list[0]}

    def head_cert():
        s0, c0 = trig[0]
        G0, q0 = branches[0]["G_rat"], q_list[0]
        Ck = {(1,): 2 * q0, (2,): -w0 * q0}
        up = _trig_upper_poly(pv.poly_scale(Ck, Fraction(-1)), pv.poly_scale(Ck, G0), s0, c0)
        T = pv.poly_add(pv.poly_scale(up, Fraction(-1)), {(2,): -eps_decay})
        return {"E_loc": E0, "T_poly": T, "sos": _1d_putinar_sos(E0, T, vS6, vW6)}

    def star_cert(M):
        s0, c0 = trig[0]
        G0 = branches[0]["G_rat"]
        up = _trig_upper_poly({(0,): -w0}, {(0,): G0 * w0}, s0, c0)
        T = pv.poly_add({(0,): M, (1,): -M * w0}, pv.poly_scale(up, Fraction(-1)))
        return {"E_loc": E0, "T_poly": T, "sos": _1d_putinar_sos(E0, T, vS6c, vW6c)}

    def branch_cert(k, M):
        s0, c0 = trig[k]
        Gk, qk = branches[k]["G_rat"], q_list[k]
        Ck = {(1,): 2 * qk}
        Ek = {(0,): c * L_max, (2,): -qk}
        up = _trig_upper_poly(pv.poly_scale(Ck, Fraction(-1)), pv.poly_scale(Ck, Gk), s0, c0)
        up = pv.poly_add(up, {(2,): M * qk})
        T = pv.poly_add(pv.poly_scale(up, Fraction(-1)), {(2,): -eps_decay})
        return {"E_loc": Ek, "T_poly": T, "sos": _1d_putinar_sos(Ek, T, vS6, vW6)}

    head = head_cert()
    if head["sos"] is None:
        raise RuntimeError("head-branch SOS failed")
    chosen = None
    for M in (Fraction(1), Fraction(3, 4), Fraction(5, 4), Fraction(1, 2), Fraction(3, 2)):
        star = star_cert(M)
        if star["sos"] is None:
            continue
        bc = [branch_cert(k, M) for k in range(1, d)]
        if all(b["sos"] is not None for b in bc):
            chosen = (M, star, bc)
            break
    if chosen is None:
        raise RuntimeError("no star-coupling constant M found for which every 1D SOS certificate exists")
    M_star, star, bcs = chosen

    branch_certs = []
    for k, br in enumerate(branches):
        cert = head if k == 0 else bcs[k - 1]
        branch_certs.append({
            "branch": br, "q": q_list[k], "s0": trig[k][0], "c0": trig[k][1],
            "E_loc": cert["E_loc"], "T_poly": cert["T_poly"], "sos": cert["sos"],
        })

    return {
        "decomp": decomp,
        "branches": branches,
        "d": d,
        "w0": w0,
        "c": c,
        "L_lb": L_lb,
        "L_max": L_max,
        "eps_decay": eps_decay,
        "M_star": M_star,
        "star_cert": star,
        "branch_certs": branch_certs,
        "nodal_residual": eq["nodal_residual"],
        "g_ratio_error": eq["g_ratio_error"],
    }


# ---------------------------------------------------------------------------
# Float evaluators of the certified model (used by tests and for reporting)
# ---------------------------------------------------------------------------

def _params(synth):
    certs = synth["branch_certs"]
    u = [float(bc["branch"]["u_star"]) for bc in certs]
    g = [float(bc["branch"]["G_rat"]) for bc in certs]
    q = [float(bc["q"]) for bc in certs]
    return u, g, q, float(synth["w0"]), float(synth["c"])


def vector_field_eval(synth, e):
    u, g, _q, _w0, _c = _params(synth)
    return np.array([-(math.sin(u[k] + e[k]) - math.sin(u[k])) + g[k] * (math.cos(u[k] + e[k]) - math.cos(u[k]))
                     for k in range(len(u))])


def n_eval(synth, e):
    _u, _g, q, _w0, _c = _params(synth)
    return float(sum(q[k] * e[k] ** 2 for k in range(len(q))))


def l_eval(synth, e):
    return 1.0 - float(synth["w0"]) * float(e[0])


def v_eval(synth, e):
    return n_eval(synth, e) / l_eval(synth, e)


def omega_eval(synth, e):
    return float(synth["c"]) * l_eval(synth, e) - n_eval(synth, e)


def phi_eval(synth, e):
    """Full quotient-rule numerator: Ndot * L - N * Ldot."""
    _u, _g, q, w0, _c = _params(synth)
    F = vector_field_eval(synth, e)
    ndot = sum(2 * q[k] * e[k] * F[k] for k in range(len(q)))
    ldot = -w0 * F[0]
    return float(ndot * l_eval(synth, e) - n_eval(synth, e) * ldot)


def coupling_term_eval(synth, e):
    """w0 f_0(e_0) sum_{i>0} q_i e_i^2, the term the v5.0 emitter omitted."""
    _u, _g, q, w0, _c = _params(synth)
    F = vector_field_eval(synth, e)
    return float(w0 * F[0] * sum(q[k] * e[k] ** 2 for k in range(1, len(q))))


# ---------------------------------------------------------------------------
# Lean 4 emitter
# ---------------------------------------------------------------------------

def _1d_poly_lean(poly, var="x"):
    terms = []
    for (deg,), cf in sorted(poly.items()):
        if cf == 0:
            continue
        if deg == 0:
            terms.append(_f2l(cf))
        elif deg == 1:
            terms.append(f"{_f2l(cf)} * {var}")
        else:
            terms.append(f"{_f2l(cf)} * ({var} ^ {deg})")
    return " + ".join(terms) if terms else "(0 : ℝ)"


def _bound_terms_lean(C, u, s0, c0, kind, x="x"):
    """Right-hand side of SOSReflect.{sin,cos}_diff_poly_bound C u x s0 c0, as Lean text."""
    a, s, cc = _f2l(u), _f2l(s0), _f2l(c0)
    if kind == "sin":
        lin = f"{C} * ({cc} * {x} - {s} / 2 * {x} ^ 2 - {cc} / 6 * {x} ^ 3)"
    else:
        lin = f"{C} * (-{s} * {x} - {cc} / 2 * {x} ^ 2 + {s} / 6 * {x} ^ 3)"
    return (f"({lin} + (3 / 40000 : ℝ) * ({C}) ^ 2 + (1 / 20000 : ℝ) * {x} ^ 2 + (1 / 30000 : ℝ) * {x} ^ 4 + "
            f"((1 / 24 : ℝ) + (1 / 120000 : ℝ)) * ({C}) ^ 2 * {x} ^ 2 + (1 / 96 : ℝ) * {x} ^ 6)")


def _sos_lemma_lean(name, k, C, lhs_extra, rhs, cert, u, G, s0, c0):
    """
    Emit `lemma name (x) (hE : 0 <= E(x)) : C * f_bk x + lhs_extra <= rhs` from the SOS identity
    T = S E + W and the polynomial identity  upper(C) + lhs_extra + T = rhs, where upper(C) is the
    sum of the right-hand sides of sin_diff_poly_bound and cos_diff_poly_bound.
    """
    E_str = _1d_poly_lean(cert["E_loc"], "x")
    T_str = _1d_poly_lean(cert["T_poly"], "x")
    S_str = _1d_ldlt_lean(cert["sos"]["ldlt_S"], cert["sos"]["vS"], "x")
    W_str = _1d_ldlt_lean(cert["sos"]["ldlt_W"], cert["sos"]["vW"], "x")
    a, g = _f2l(u), _f2l(G)
    Cs, Cc = f"(-({C}))", f"({g} * ({C}))"
    up_sin = _bound_terms_lean(Cs, u, s0, c0, "sin")
    up_cos = _bound_terms_lean(Cc, u, s0, c0, "cos")
    extra = f" + {lhs_extra}" if lhs_extra else ""
    return f"""set_option maxHeartbeats 800000 in
private lemma {name} (x : ℝ) (hE : 0 ≤ {E_str}) :
    {C} * f_b{k} x{extra} ≤ {rhs} := by
  have hb1 := sin_diff_poly_bound {Cs} {a} x {_f2l(s0)} {_f2l(c0)} hs_b{k} hc_b{k}
  have hb2 := cos_diff_poly_bound {Cc} {a} x {_f2l(s0)} {_f2l(c0)} hs_b{k} hc_b{k}
  let S : ℝ := {S_str}
  let W : ℝ := {W_str}
  have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  have hSE : 0 ≤ S * ({E_str}) := mul_nonneg hS_nn hE
  have h_id : S * ({E_str}) + W = {T_str} := by dsimp only [S, W]; ring
  have hT_nn : 0 ≤ {T_str} := by rw [← h_id]; exact add_nonneg hSE hW_nn
  have h_alg : {up_sin} + {up_cos}{extra} + ({T_str}) = {rhs} := by ring
  have h_lhs : {C} * f_b{k} x = {Cs} * (Real.sin ({a} + x) - Real.sin {a}) + {Cc} * (Real.cos ({a} + x) - Real.cos {a}) := by
    unfold f_b{k}; ring
  clear_value S W
  linarith only [h_lhs, hb1, hb2, hT_nn, h_alg]"""


def _trig_lemmas_lean(k, u, s0, c0):
    n_int = int(u * 1_000_000)
    assert Fraction(n_int, 1_000_000) == u, "u* must be a multiple of 1e-6"
    a = _f2l(u)
    if n_int >= 0:
        cos_eq = "(by unfold SCALER SCALE; norm_num)"
        n_abs = n_int
    else:
        n_abs = -n_int
        cos_eq = (f"(by rw [show {a} = -((({n_abs} : ℤ) : ℝ) / SCALER) by unfold SCALER SCALE; norm_num, "
                  f"Real.cos_neg])")
    return f"""private lemma hs_b{k} : |Real.sin {a} - {_f2l(s0)}| ≤ 1 / 10000 :=
  sin_bound_of_fp ({n_int}) {a} {_f2l(s0)} (by unfold SCALER SCALE; norm_num)
    (by unfold sinLo sinLoNonneg sinHiNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold sinHi sinHiNonneg sinLoNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma hc_b{k} : |Real.cos {a} - {_f2l(c0)}| ≤ 1 / 10000 :=
  cos_bound_of_fp {n_abs} (by norm_num) {a} {_f2l(c0)} {cos_eq}
    (by unfold cosLoNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold cosHiNonneg SCALER SCALE fdiv cdiv; norm_num)"""


def emit_lean_chordal(net: dict, synth: dict, out_path: str, *, model=None) -> str:
    """Emit the normalized per-branch surrogate with model='decoupled'.

    Generator and line limits are unchecked.

    The module states the model ODE (`f_net`), proves that `V_net ∘ φ` has derivative
    `Vdot_net = (Ndot_net * L_net - N_net * Ldot_net) / L_net^2` along any trajectory of
    that ODE (`V_net_hasDerivAt`), bounds the numerator on `Ω_c` (`phi_net_le_neg_decay`),
    and concludes invariance of `Ω_c` and convergence (`auto_net_roa_theorem`).
    """
    _require_decoupled(model)
    d = synth["d"]
    w0, c, eps, M = synth["w0"], synth["c"], synth["eps_decay"], synth["M_star"]
    L_lb, L_max = synth["L_lb"], synth["L_max"]
    certs = synth["branch_certs"]
    q = [bc["q"] for bc in certs]
    q_max = max(q)
    ns = "DroopMicrogrid.AutoChordalCert_" + re.sub(r"[^A-Za-z0-9_]", "_", net["name"])
    idx = range(d)
    sq_hints = lambda ks: ", ".join(f"sq_nonneg (e {j})" for j in ks)  # noqa: E731

    f_defs, f_cases, f_rfl, trig = [], [], [], []
    for k, bc in enumerate(certs):
        br = bc["branch"]
        a, g = _f2l(br["u_star"]), _f2l(br["G_rat"])
        f_defs.append(f"noncomputable def f_b{k} (x : ℝ) : ℝ :=\n  -(Real.sin ({a} + x) - Real.sin {a}) + {g} * (Real.cos ({a} + x) - Real.cos {a})")
        f_cases.append(f"  | ⟨{k}, _⟩ => f_b{k} (e {k})")
        f_rfl.append(f"private lemma f_net_{k} (e : RD) : f_net e {k} = f_b{k} (e {k}) := rfl")
        trig.append(_trig_lemmas_lean(k, br["u_star"], bc["s0"], bc["c0"]))

    br0 = certs[0]["branch"]
    q0 = q[0]
    lemmas = [
        _sos_lemma_lean("head_decay", 0, f"(2 * {_f2l(q0)} * x - {_f2l(w0 * q0)} * x ^ 2)", "",
                        f"-{_f2l(eps)} * x ^ 2", certs[0], br0["u_star"], br0["G_rat"], certs[0]["s0"], certs[0]["c0"]),
        _sos_lemma_lean("star_coupling", 0, f"{_f2l(w0)}", "",
                        f"{_f2l(M)} * (1 - {_f2l(w0)} * x)", synth["star_cert"], br0["u_star"], br0["G_rat"],
                        certs[0]["s0"], certs[0]["c0"]),
    ]
    for k in range(1, d):
        bc = certs[k]
        lemmas.append(_sos_lemma_lean(
            f"branch{k}_decay", k, f"(2 * {_f2l(q[k])} * x)", f"{_f2l(M)} * ({_f2l(q[k])} * x ^ 2)",
            f"-{_f2l(eps)} * x ^ 2", bc, bc["branch"]["u_star"], bc["branch"]["G_rat"], bc["s0"], bc["c0"]))

    N_terms = " + ".join(f"{_f2l(q[k])} * (e {k}) ^ 2" for k in idx)
    Ndot_terms = " + ".join(f"2 * {_f2l(q[k])} * e {k} * f_net e {k}" for k in idx)
    sq_sum = " + ".join(f"(e {k}) ^ 2" for k in idx)

    star = f"({_f2l(w0)} * f_b0 (e 0))"
    branch_terms = []
    for k in range(1, d):
        E_k = _1d_poly_lean(certs[k]["E_loc"], f"(e {k})")
        branch_terms.append(f"""  have hE{k} : 0 ≤ {E_k} := by
    have hLl := (omega_net_denom_bounds e h).2
    unfold E_net L_net N_net at hE; unfold L_net at hLl; linarith [{sq_hints(j for j in idx if j != k)}]
  have hb{k} := branch{k}_decay (e {k}) hE{k}
  have ht{k} : L_net e * (2 * {_f2l(q[k])} * e {k} * f_b{k} (e {k})) + {star} * ({_f2l(q[k])} * (e {k}) ^ 2) ≤
      {_f2l(L_lb)} * (-{_f2l(eps)} * (e {k}) ^ 2) := by
    have h1 : {star} * ({_f2l(q[k])} * (e {k}) ^ 2) ≤ ({_f2l(M)} * L_net e) * ({_f2l(q[k])} * (e {k}) ^ 2) :=
      mul_le_mul_of_nonneg_right hst (by positivity)
    have h2 : L_net e * ((2 * {_f2l(q[k])} * e {k}) * f_b{k} (e {k}) + {_f2l(M)} * ({_f2l(q[k])} * (e {k}) ^ 2)) ≤
        L_net e * (-{_f2l(eps)} * (e {k}) ^ 2) := mul_le_mul_of_nonneg_left hb{k} hL_pos.le
    have h3 : L_net e * (-{_f2l(eps)} * (e {k}) ^ 2) ≤ {_f2l(L_lb)} * (-{_f2l(eps)} * (e {k}) ^ 2) :=
      mul_le_mul_of_nonpos_right hL_ge (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
    linarith [h1, h2, h3]""")
    phi_split = " +\n      ".join(
        [f"(2 * {_f2l(q0)} * e 0 - {_f2l(w0 * q0)} * (e 0) ^ 2) * f_b0 (e 0)"] +
        [f"(L_net e * (2 * {_f2l(q[k])} * e {k} * f_b{k} (e {k})) + {star} * ({_f2l(q[k])} * (e {k}) ^ 2))"
         for k in range(1, d)])

    deriv_terms = "\n".join(f"  have h{k} := ((h_ode {k}).pow 2).const_mul {_f2l(q[k])}" for k in idx)
    deriv_sum = "h0"
    for k in range(1, d):
        deriv_sum = f"({deriv_sum}).add h{k}"

    words = {2: "two", 3: "three", 4: "four", 5: "five", 6: "six", 7: "seven", 8: "eight"}
    sum_tac = (f"rw [Fin.sum_univ_{words[d]}]" if d in words
               else "simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; simp; ring")
    E0_str = _1d_poly_lean(synth["star_cert"]["E_loc"], "(e 0)")
    mu = eps * L_lb / (L_max * L_max)
    header_branches = "\n".join(
        f"  branch {k}: bus {bc['branch']['parent']}->{bc['branch']['bus']}, u* = {bc['branch']['u_star']} "
        f"(solved {bc['branch']['u_exact']:.6f}), g = {bc['branch']['G_rat']}, q = {bc['q']}"
        for k, bc in enumerate(certs))

    code = f"""/-
  Auto-generated chordal-sparse projective Lyapunov certificate (scripts/network_import.py, v5.1).
  Network: {net['name']} (N = {net['n_bus']} buses, d = {d} branch states, treewidth = {synth['decomp']['treewidth']},
  {len(synth['decomp']['cliques'])} maximal cliques, fill-in = {synth['decomp']['fill_edges']}).

  SCOPE. The theorems below are about the decoupled, normalized per-branch model
      de_k/dt = f_b k (e_k) = -(sin(u_k + e_k) - sin u_k) + g_k (cos(u_k + e_k) - cos u_k),
  stated as `f_net`, with the rational parameters listed here. This is an approximation of the
  imported network: branch dynamics are not coupled through shared buses, B is normalized to 1,
  u_k is the AC equilibrium angle rounded to 1/{U_DEN}, and g_k is G/B rounded (max error
  {synth['g_ratio_error']:.2e}). At the rounded angles the original lossy nodal power-balance equations
  have max residual {synth['nodal_residual']:.3e} p.u. (accepted tolerance {EQ_RESIDUAL_TOL} p.u.).
{header_branches}

  Zero `sorry`, zero `native_decide`; axioms audited by `#print axioms` below.
-/
import Mathlib.Tactic
import SinBounds
import CosBounds
import SOSReflect
import SparseSOSReflect
import TrajectoryExistence

namespace {ns}

open Filter Topology DroopMicrogrid.SinBounds DroopMicrogrid.SOSReflect DroopMicrogrid.SparseSOSReflect
open DroopMicrogrid.TrajectoryExistence

attribute [local fun_prop] Real.contDiff_sin Real.contDiff_cos

abbrev RD := Fin {d} → ℝ

{chr(10).join(f_defs)}

/-- Model vector field `ė = f_net e`. -/
noncomputable def f_net (e : RD) : Fin {d} → ℝ
{chr(10).join(f_cases)}

{chr(10).join(f_rfl)}

noncomputable def N_net (e : RD) : ℝ :=
  {N_terms}

noncomputable def L_net (e : RD) : ℝ :=
  1 - {_f2l(w0)} * e 0

noncomputable def V_net (e : RD) : ℝ := N_net e / L_net e

noncomputable def E_net (e : RD) : ℝ :=
  {_f2l(c)} * L_net e - N_net e

def inOmegaNet (e : RD) : Prop := 0 ≤ E_net e

/-- Time derivatives of `N_net` and `L_net` along `ė = f_net e`. -/
noncomputable def Ndot_net (e : RD) : ℝ :=
  {Ndot_terms}

noncomputable def Ldot_net (e : RD) : ℝ := -{_f2l(w0)} * f_net e 0

/-- Full quotient-rule numerator of `d/dt V_net`. -/
noncomputable def Phi_net (e : RD) : ℝ := Ndot_net e * L_net e - N_net e * Ldot_net e

noncomputable def Vdot_net (e : RD) : ℝ := Phi_net e / (L_net e) ^ 2

/-! ### Verified trig constants -/

private lemma sin_bound_of_fp (n : ℤ) (a sr : ℝ) (ha : a = (n : ℝ) / SCALER)
    (hlo : sr - 1 / 10000 ≤ (sinLo n : ℝ) / SCALER)
    (hhi : (sinHi n : ℝ) / SCALER ≤ sr + 1 / 10000) :
    |Real.sin a - sr| ≤ 1 / 10000 := by
  rw [ha, abs_le]; have h1 := sinLo_le_sin n; have h2 := sin_le_sinHi n; constructor <;> linarith

private lemma cos_bound_of_fp (n : ℤ) (hn : 0 ≤ n) (a cr : ℝ) (ha : Real.cos a = Real.cos ((n : ℝ) / SCALER))
    (hlo : cr - 1 / 10000 ≤ (cosLoNonneg n : ℝ) / SCALER)
    (hhi : (cosHiNonneg n : ℝ) / SCALER ≤ cr + 1 / 10000) :
    |Real.cos a - cr| ≤ 1 / 10000 := by
  rw [ha, abs_le]; have h1 := cosLoNonneg_le_cos hn; have h2 := cos_le_cosHiNonneg hn; constructor <;> linarith

{chr(10).join(chr(10) + t for t in trig)}

/-! ### 1D Putinar SOS certificates (head, star coupling, branches) -/

{(chr(10) + chr(10)).join(lemmas)}

/-! ### Region facts -/

lemma omega_net_denom_bounds (e : RD) (h : inOmegaNet e) :
    {_f2l(L_lb)} ≤ L_net e ∧ L_net e ≤ {_f2l(L_max)} := by
  have hE : 0 ≤ E_net e := h
  unfold E_net L_net N_net at hE
  have hq : 0 ≤ {E0_str} := by linarith [{sq_hints(range(1, d))}]
  unfold L_net
  constructor <;> nlinarith [sq_nonneg (e 0 - {_f2l((1 - L_lb) / w0)}), sq_nonneg (e 0 - {_f2l((1 - L_max) / w0)})]

private lemma sumsq_net (e : RD) : (∑ i : Fin {d}, (e i) ^ 2) = {sq_sum} := by
  {sum_tac}

/-! ### Derivative of `V_net` along trajectories of `f_net` -/

theorem V_net_hasDerivAt {{φ : ℝ → RD}} {{t : ℝ}} (hL : 0 < L_net (φ t))
    (h_ode : ∀ i : Fin {d}, HasDerivAt (fun s => φ s i) (f_net (φ t) i) t) :
    HasDerivAt (fun s => V_net (φ s)) (Vdot_net (φ t)) t := by
  have hN : HasDerivAt (fun s => N_net (φ s)) (Ndot_net (φ t)) t := by
    unfold N_net Ndot_net
{chr(10).join('  ' + ln for ln in deriv_terms.splitlines())}
    convert {deriv_sum} using 1
    ring
  have hD : HasDerivAt (fun s => L_net (φ s)) (Ldot_net (φ t)) t := by
    unfold L_net Ldot_net
    convert (hasDerivAt_const t (1 : ℝ)).sub ((h_ode 0).const_mul {_f2l(w0)}) using 1; ring
  unfold V_net Vdot_net Phi_net
  exact hN.div hD (ne_of_gt hL)

/-! ### Decay of the full numerator on `Ω_c` -/

set_option maxHeartbeats 1600000 in
theorem phi_net_le_neg_decay (e : RD) (h : inOmegaNet e) :
    Phi_net e ≤ -{_f2l(eps * L_lb)} * (∑ i : Fin {d}, (e i) ^ 2) := by
  have hL_ge := (omega_net_denom_bounds e h).1
  have hL_pos : 0 < L_net e := by linarith
  have hE : 0 ≤ E_net e := h
  have hE0 : 0 ≤ {E0_str} := by
    unfold E_net L_net N_net at hE; linarith [{sq_hints(range(1, d))}]
  have hst : {star} ≤ {_f2l(M)} * L_net e := by
    have := star_coupling (e 0) hE0
    unfold L_net; linarith
  have hh := head_decay (e 0) hE0
{chr(10).join(branch_terms)}
  have hsplit : Phi_net e =
      {phi_split} := by
    unfold Phi_net Ndot_net Ldot_net N_net
    simp only [{', '.join(f'f_net_{k}' for k in idx)}]
    unfold L_net; ring
  rw [hsplit, sumsq_net]
  linarith [hh, {', '.join(f'ht{k}' for k in range(1, d))}, {sq_hints(idx)}]

/-! ### Region of attraction for the model ODE -/

theorem omega_net_iff_sublevel (e : RD) : inOmegaNet e ↔ 0 < L_net e ∧ V_net e ≤ {_f2l(c)} := by
  constructor
  · intro h
    have hL : 0 < L_net e := by have := (omega_net_denom_bounds e h).1; linarith
    refine ⟨hL, ?_⟩
    unfold V_net; rw [div_le_iff₀ hL]
    unfold inOmegaNet E_net at h; linarith
  · rintro ⟨hL, hV⟩
    unfold V_net at hV; rw [div_le_iff₀ hL] at hV
    unfold inOmegaNet E_net; linarith

theorem vdot_net_le_neg_decay (e : RD) (h : inOmegaNet e) :
    Vdot_net e ≤ -{_f2l(mu)} * (∑ i : Fin {d}, (e i) ^ 2) := by
  have hb := omega_net_denom_bounds e h
  have hL_pos : 0 < L_net e := by linarith [hb.1]
  have hL_sq_pos : 0 < (L_net e) ^ 2 := by positivity
  have hL_sq_le : (L_net e) ^ 2 ≤ {_f2l(L_max * L_max)} := by nlinarith [hb.1, hb.2]
  have hPhi := phi_net_le_neg_decay e h
  have hsum_nn : 0 ≤ ∑ i : Fin {d}, (e i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  unfold Vdot_net; rw [div_le_iff₀ hL_sq_pos]
  nlinarith [mul_nonneg (sub_nonneg.2 hL_sq_le) hsum_nn]

theorem auto_net_roa_theorem
    (φ : ℝ → RD)
    (h_cont : Continuous φ)
    (h_ode : ∀ t, 0 ≤ t → inOmegaNet (φ t) → ∀ i : Fin {d}, HasDerivAt (fun s => φ s i) (f_net (φ t) i) t)
    (h0 : inOmegaNet (φ 0)) :
    (∀ t, 0 ≤ t → inOmegaNet (φ t)) ∧ Tendsto φ atTop (nhds 0) := by
  have hL_cont : Continuous L_net := by
    unfold L_net; exact continuous_const.sub (continuous_const.mul (continuous_apply 0))
  have hN_cont : Continuous N_net := by
    unfold N_net; fun_prop
  have h_closed : IsClosed {{e : RD | inOmegaNet e}} := by
    have hc : Continuous E_net := by unfold E_net; exact (continuous_const.mul hL_cont).sub hN_cont
    exact isClosed_le continuous_const hc
  have hV_cont : ContinuousOn V_net {{e : RD | 0 < L_net e}} :=
    hN_cont.continuousOn.div hL_cont.continuousOn (fun _ hp => ne_of_gt hp)
  have h_lo : ∀ e : RD, inOmegaNet e → {_f2l(1 / L_max)} * (∑ i : Fin {d}, (e i) ^ 2) ≤ V_net e := by
    intro e he
    have hb := omega_net_denom_bounds e he
    have hL_pos : 0 < L_net e := by linarith [hb.1]
    have hN_ge : (∑ i : Fin {d}, (e i) ^ 2) ≤ N_net e := by
      rw [sumsq_net]; unfold N_net; nlinarith [{sq_hints(idx)}]
    unfold V_net; rw [le_div_iff₀ hL_pos]
    have hsum_nn : 0 ≤ ∑ i : Fin {d}, (e i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    nlinarith [hb.2]
  have h_hi : ∀ e : RD, inOmegaNet e → V_net e ≤ {_f2l(q_max / L_lb)} * (∑ i : Fin {d}, (e i) ^ 2) := by
    intro e he
    have hb := omega_net_denom_bounds e he
    have hL_pos : 0 < L_net e := by linarith [hb.1]
    have hN_le : N_net e ≤ {_f2l(q_max)} * (∑ i : Fin {d}, (e i) ^ 2) := by
      rw [sumsq_net]; unfold N_net; nlinarith [{sq_hints(idx)}]
    have hN_nn : 0 ≤ N_net e := by unfold N_net; positivity
    unfold V_net; rw [div_le_iff₀ hL_pos]
    have hsum_nn : 0 ≤ ∑ i : Fin {d}, (e i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    nlinarith [hb.1]
  have hres := sparse_projective_roa_theorem (d := {d})
    (V := V_net) (L := L_net) (Vdot := Vdot_net) (inOmega := inOmegaNet)
    (c := {_f2l(c)}) (κ_lo := {_f2l(1 / L_max)}) (κ_hi := {_f2l(q_max / L_lb)}) (μ := {_f2l(mu)})
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h_closed omega_net_iff_sublevel hL_cont hV_cont h_lo h_hi vdot_net_le_neg_decay
    φ h_cont (fun t ht hΩ => V_net_hasDerivAt ((omega_net_iff_sublevel _).mp hΩ).1 (h_ode t ht hΩ)) h0
  exact hres

theorem omega_net_sumsq_le (e : RD) (h : inOmegaNet e) :
    (∑ i : Fin {d}, (e i) ^ 2) ≤ {_f2l(c * L_max)} := by
  have hb := omega_net_denom_bounds e h
  have hN_ge : (∑ i : Fin {d}, (e i) ^ 2) ≤ N_net e := by
    rw [sumsq_net]; unfold N_net; nlinarith [{sq_hints(idx)}]
  have hE : 0 ≤ E_net e := h
  unfold E_net at hE
  nlinarith [hb.2]

/-- **Existence.** From every point of `Ω_c` the model ODE has a solution for `t ≥ 0`; it stays
in `Ω_c` and converges to the equilibrium (Picard–Lindelöf via `TrajectoryExistence`). -/
theorem auto_net_solution_exists (x₀ : RD) (hx₀ : inOmegaNet x₀) :
    ∃ φ : ℝ → RD, φ 0 = x₀ ∧ Continuous φ ∧
      (∀ t, 0 ≤ t → HasDerivAt φ (f_net (φ t)) t) ∧
      (∀ t, 0 ≤ t → inOmegaNet (φ t)) ∧ Tendsto φ atTop (nhds 0) := by
  have hM : (0 : ℝ) ≤ {_f2l(c * L_max)} := by norm_num
  have hf : ContDiff ℝ 1 (fun e : RD => f_net e) := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i <;> simp only [f_net, {', '.join(f'f_b{k}' for k in idx)}] <;> fun_prop
  obtain ⟨φ, h0, hc, hφ⟩ := exists_solution_in_omega (inOmega := inOmegaNet)
    (BoxRetract.pi _ (by linarith : (0 : ℝ) ≤ {_f2l(c * L_max)} + 1)) hf
    (fun e he => mem_pi_of_sumsq_le hM (omega_net_sumsq_le e he))
    (fun ψ hψc hψd hψ0 => (auto_net_roa_theorem ψ hψc
      (fun s hs hΩ i => hasDerivAt_pi.1 (hψd s hs hΩ) i) hψ0).1)
    x₀ hx₀
  have hres := auto_net_roa_theorem φ hc (fun s hs _ i => hasDerivAt_pi.1 (hφ s hs).2 i) (h0 ▸ hx₀)
  exact ⟨φ, h0, hc, fun t ht => (hφ t ht).2, hres.1, hres.2⟩

#print axioms {ns}.V_net_hasDerivAt
#print axioms {ns}.phi_net_le_neg_decay
#print axioms {ns}.vdot_net_le_neg_decay
#print axioms {ns}.auto_net_roa_theorem
#print axioms {ns}.auto_net_solution_exists

end {ns}
"""
    os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(code)
    return out_path
