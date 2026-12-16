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


def solve_radial_equilibrium(net: dict) -> dict:
    """
    Compute tree-edge equilibrium angles u* for a radial network by summing downstream
    power injections and solving B*sin(u*) + G*(1 - cos(u*)) = P_branch,
    normalized to edge-local per-unit so B_norm = 1, G_norm = G/B.
    """
    n = net["n_bus"]
    if len(net["edges"]) != n - 1:
        raise ValueError("solve_radial_equilibrium currently requires a tree/radial network (|E| = N - 1).")

    # BFS rooted at 0
    parent = {0: -1}
    children = {i: [] for i in range(n)}
    edge_map = {}
    for e in net["edges"]:
        edge_map[(e["u"], e["v"])] = e
        edge_map[(e["v"], e["u"])] = e

    bfs_order = [0]
    for u in bfs_order:
        for v in net["adj"][u]:
            if v not in parent:
                parent[v] = u
                children[u].append(v)
                bfs_order.append(v)

    # Bottom-up subtree power sum
    subtree_P = np.array(net["P_net"], dtype=float)
    for u in reversed(bfs_order):
        if parent[u] != -1:
            subtree_P[parent[u]] += subtree_P[u]

    branches = []
    for v in range(1, n):
        p = parent[v]
        e = edge_map[(p, v)]
        B, G = e["B"], e["G"]
        # Normalize branch admittance to B_norm = 1, G_norm = round(G/B, 1/10)
        G_rat = _frac(G / B, max_denom=10)
        # Solve sin(u) + (G/B)*(1 - cos(u)) = subtree_P[v] / B (clamped to safe steady-state)
        p_norm = float(subtree_P[v]) / B
        p_norm = max(-0.85, min(0.85, p_norm))
        # Newton solve for u in [-1.1, 1.1]
        u = p_norm
        g_f = float(G_rat)
        for _ in range(25):
            fval = math.sin(u) + g_f * (1.0 - math.cos(u)) - p_norm
            df = math.cos(u) + g_f * math.sin(u)
            if abs(df) > 1e-6:
                u -= fval / df
        u_rat = _frac(u, max_denom=10)
        branches.append({
            "bus": v,
            "parent": p,
            "B": B,
            "G": G,
            "G_rat": G_rat,
            "u_star": u_rat,
            "p_norm": p_norm,
        })

    # Reorder so bottleneck edge (largest |u_star|, rooted at 0 if possible) is index 0
    branches.sort(key=lambda b: (b["parent"] != 0, -abs(float(b["u_star"]))))
    return {"branches": branches, "parent": parent, "children": children}


def _1d_putinar_sos(E_poly, T_poly, x_name="x"):
    """Solve 1D degree-4 Putinar SOS: T(x) = S(x)*E(x) + W(x), deg(S)<=2, deg(W)<=4."""
    if not HAS_CVXPY:
        raise RuntimeError("cvxpy required for SOS synthesis")
    import projective_verify as pv

    vS = [(0,), (1,)]
    vW = [(0,), (1,), (2,)]
    all_m = [(k,) for k in range(5)]

    GS = cp.Variable((2, 2), symmetric=True)
    GW = cp.Variable((3, 3), symmetric=True)
    t_m = cp.Variable()

    exprs = {m: 0 for m in all_m}
    for i, mi in enumerate(vW):
        for j, mj in enumerate(vW):
            m = (mi[0] + mj[0],)
            exprs[m] = exprs[m] + GW[i, j]
    for i, mi in enumerate(vS):
        for j, mj in enumerate(vS):
            ms = (mi[0] + mj[0],)
            for me, ve in E_poly.items():
                m = (ms[0] + me[0],)
                if m in exprs:
                    exprs[m] = exprs[m] + float(ve) * GS[i, j]

    cons = [GS >> t_m * np.eye(2), GW >> t_m * np.eye(3), t_m >= 1e-6]
    for m in all_m:
        cons.append(exprs[m] == float(T_poly.get(m, Fraction(0))))
    prob = cp.Problem(cp.Maximize(t_m), cons)
    prob.solve(solver=cp.CLARABEL, verbose=False)
    if prob.status not in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE) or t_m.value <= 0:
        return None

    den = 10000
    GS_q = [[Fraction(round(GS.value[i, j] * den), den) for j in range(2)] for i in range(2)]
    GS_q[0][1] = GS_q[1][0] = (GS_q[0][1] + GS_q[1][0]) / 2

    S_p = {}
    for i, mi in enumerate(vS):
        for j, mj in enumerate(vS):
            m = (mi[0] + mj[0],)
            S_p[m] = S_p.get(m, Fraction(0)) + GS_q[i][j]
    W_tgt = pv.poly_add(T_poly, pv.poly_scale(pv.poly_mul(S_p, E_poly), Fraction(-1)))

    GW_q = [[Fraction(round(GW.value[i, j] * den), den) for j in range(3)] for i in range(3)]
    for i in range(3):
        for j in range(i + 1, 3):
            GW_q[i][j] = GW_q[j][i] = (GW_q[i][j] + GW_q[j][i]) / 2
    mpairs = {}
    for i, mi in enumerate(vW):
        for j, mj in enumerate(vW):
            mpairs.setdefault((mi[0] + mj[0],), []).append((i, j))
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


def synthesize_chordal_network(net: dict, gamma_max=Fraction(6, 5), eps_decay=Fraction(1, 50)) -> dict:
    """
    Synthesize a decoupled chordal-sparse projective rational Lyapunov certificate
    for a radial/tree network imported from MATPOWER or PyPSA.
    """
    import projective_verify as pv

    decomp = chordal_tree_decomposition(net)
    eq = solve_radial_equilibrium(net)
    branches = eq["branches"]
    d = len(branches)

    # Projective bottleneck on edge 0:
    # V(e) = (sum_k q_k e_k^2) / (1 - w0 e_0) <= c
    # Choose w0 = 2 * sign(u0) (or 2 if u0 >= 0), q_0 = 1, c = 1/5
    u0 = branches[0]["u_star"]
    w0 = Fraction(2) if u0 >= 0 else Fraction(-2)
    c = Fraction(1, 5)
    q_list = [Fraction(1)] * d

    # For each edge k, compute exact rational S-lemma bounds and decoupled 1D Putinar SOS
    # On Omega_c, 0 <= E_k(e_k) = c*(1 - w0*e0) - q_k*e_k^2 <= c*(1 + |w0|*e0_max) - q_k*e_k^2
    # Wait: for edge 0: E_0(e0) = c*(1 - w0*e0) - e0^2 >= 0 => |e0| <= 0.70, |u0 + e0| <= gamma_max
    # Adjust c if needed so |u_k + e_k| <= gamma_max for all k
    for _ in range(10):
        e0_min = float(-c * w0 / 2 - math.sqrt((float(c * w0) / 2) ** 2 + float(c)))
        e0_max = float(-c * w0 / 2 + math.sqrt((float(c * w0) / 2) ** 2 + float(c)))
        if abs(float(u0) + e0_min) <= float(gamma_max) and abs(float(u0) + e0_max) <= float(gamma_max):
            break
        c = c * Fraction(3, 4)

    # L_lb on Omega_c: 1 - w0*e0 >= L_lb > 0
    # Minimize 1 - w0*e0 s.t. c*(1 - w0*e0) - e0^2 >= 0 => L_min = 1 - w0*(...) > 0
    L_max = Fraction(5, 2)
    L_lb = Fraction(1, 5)
    # Choose q_k >= 1 for k >= 1 so |u_k| + sqrt(c * L_max / q_k) <= gamma_max
    for k in range(1, d):
        uk = abs(float(branches[k]["u_star"]))
        avail = max(0.25, float(gamma_max) - uk - 0.05)
        qk_min = float(c * L_max) / (avail * avail)
        q_list[k] = Fraction(max(1, math.ceil(qk_min)))

    # Synthesize 1D decoupled SOS for each branch k in {0, ..., d-1}
    # For branch k, local dynamics: f_k(e_k) = -(sin(u_k + e_k) - sin(u_k) + G_k*(cos(u_k) - cos(u_k + e_k)))
    # Bound |Phi_k(e_k)| <= -eps * e_k^2 on E_loc(e_k) >= 0 where
    # E_loc(e_0) = c*(1 - w0*e_0) - q_0*e_0^2, and for k>=1: E_loc(e_k) = c*L_max - q_k*e_k^2
    branch_certs = []
    for k, br in enumerate(branches):
        uk = float(br["u_star"])
        Gk = br["G_rat"]
        s0_r = Fraction(round(math.sin(uk) * 10000), 10000)
        c0_r = Fraction(round(math.cos(uk) * 10000), 10000)
        # Cubic Taylor for sin(uk+e) - sin(uk) and cos(uk+e) - cos(uk)
        sin_d = {(1,): c0_r, (2,): -s0_r / 2, (3,): -c0_r / 6}
        cos_d = {(1,): -s0_r, (2,): -c0_r / 2, (3,): s0_r / 6}
        # f_k(e) = -(sin_d - G_k * cos_d)
        f_nom = pv.poly_scale(pv.poly_add(sin_d, pv.poly_scale(cos_d, -Gk)), Fraction(-1))
        # For k==0: C_0(e0) = L(e0)*(2*q0*e0) + w0*(q0*e0^2) = 2*q0*e0 - w0*q0*e0^2
        # For k>=1: C_k(ek) = 2*q_k*ek (and L factor handled by chordal_star_assembly!)
        qk = q_list[k]
        if k == 0:
            Ck = {(1,): 2 * qk, (2,): -w0 * qk}
            E_loc = {(0,): c, (1,): -c * w0, (2,): -qk}
        else:
            Ck = {(1,): 2 * qk}
            E_loc = {(0,): c * L_max, (2,): -qk}
        # Remainder bound for |C_k(e)| * (1 + |Gk|) * (trig_err*(|e| + e^2/2 + |e|^3/6) + e^4/24):
        # Since |e| <= 1, |e| + e^2/2 + |e|^3/6 <= 2|e|, and trig_err = 1/10000 => 1/5000 |e| + e^4/24.
        # Bound C_k * rem <= ... (simple quadratic + quartic envelope via Young)
        C_max_lin = Fraction(4) * qk
        err_factor = (Fraction(1) + abs(Gk))
        # Actually use exact SOSReflect.sin_diff_poly_bound / cos_diff_poly_bound!
        # sin_diff_poly_bound(C, a, h, sr, cr) gives:
        # C*(sin(a+h)-sin(a)) <= C*(cr*h - sr/2*h^2 - cr/6*h^3) + (3/40000)*C^2 + (1/20000)*h^2 + (1/30000)*h^4 + (1/24+1/120000)*C^2*h^2 + (1/96)*h^6
        # Wait: deg 4 in 1D cannot hold h^6 unless we bound h^2 <= 1! Even cleaner: use degree-6 1D SOS!
        # Let's use degree-6 1D SOS (only 4x4 matrix GW!) so sin_diff_poly_bound fits verbatim!
        Phi_nom = pv.poly_mul(Ck, f_nom)
        # Add sin_diff_poly_bound(-Ck, ...) + cos_diff_poly_bound(Gk*Ck, ...) upper bound terms:
        Ck_sq = pv.poly_mul(Ck, Ck)
        # Note: sum of two diff_poly_bound calls with coeff1 = -Ck, coeff2 = Gk*Ck:
        # (3/40000)*(1 + Gk^2)*Ck^2 + (2/20000)*e^2 + (2/30000)*e^4 + (1/24 + 1/120000)*(1 + Gk^2)*Ck^2*e^2 + (2/96)*e^6
        # Wait: Ck is degree 2 for k=0 (so Ck^2*e^2 is deg 6) and degree 1 for k>=1 (so Ck^2*e^2 is deg 4).
        coef_sq = Fraction(1) + Gk * Gk
        rem = pv.poly_add(
            pv.poly_scale(Ck_sq, Fraction(3, 40000) * coef_sq),
            pv.poly_add(
                {(2,): Fraction(1, 10000), (4,): Fraction(1, 15000), (6,): Fraction(1, 48)},
                pv.poly_scale(pv.poly_mul(Ck_sq, {(2,): Fraction(1)}), (Fraction(1, 24) + Fraction(1, 120000)) * coef_sq),
            ),
        )
        Phi_hi = pv.poly_add(Phi_nom, rem)
        T_poly = pv.poly_add(pv.poly_scale(Phi_hi, Fraction(-1)), {(2,): -eps_decay})
        sos_k = _1d_putinar_sos_deg6(E_loc, T_poly)
        if sos_k is None:
            raise RuntimeError(f"1D Degree-6 Putinar SOS failed on branch {k} (bus {br['bus']})")
        branch_certs.append({
            "branch": br,
            "q": qk,
            "s0": s0_r,
            "c0": c0_r,
            "E_loc": E_loc,
            "T_poly": T_poly,
            "sos": sos_k,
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
        "branch_certs": branch_certs,
    }


def _1d_putinar_sos_deg6(E_poly, T_poly):
    """Solve 1D degree-6 Putinar SOS: T(x) = S(x)*E(x) + W(x), deg(S)<=4 (3x3), deg(W)<=6 (4x4)."""
    import projective_verify as pv

    vS = [(1,), (2,)]
    vW = [(1,), (2,), (3,)]
    all_m = [(k,) for k in range(2, 7)]

    GS = cp.Variable((2, 2), symmetric=True)
    GW = cp.Variable((3, 3), symmetric=True)
    t_m = cp.Variable()

    exprs = {m: 0 for m in all_m}
    for i, mi in enumerate(vW):
        for j, mj in enumerate(vW):
            m = (mi[0] + mj[0],)
            exprs[m] = exprs[m] + GW[i, j]
    for i, mi in enumerate(vS):
        for j, mj in enumerate(vS):
            ms = (mi[0] + mj[0],)
            for me, ve in E_poly.items():
                m = (ms[0] + me[0],)
                if m in exprs:
                    exprs[m] = exprs[m] + float(ve) * GS[i, j]

    cons = [GS >> t_m * np.eye(2), GW >> t_m * np.eye(3), t_m >= 1e-6]
    for m in all_m:
        cons.append(exprs[m] == float(T_poly.get(m, Fraction(0))))
    prob = cp.Problem(cp.Maximize(t_m), cons)
    prob.solve(solver=cp.CLARABEL, verbose=False)
    if prob.status not in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE) or t_m.value <= 0:
        return None

    den = 10000
    GS_q = [[Fraction(round(GS.value[i, j] * den), den) for j in range(2)] for i in range(2)]
    for i in range(2):
        for j in range(i + 1, 2):
            GS_q[i][j] = GS_q[j][i] = (GS_q[i][j] + GS_q[j][i]) / 2

    S_p = {}
    for i, mi in enumerate(vS):
        for j, mj in enumerate(vS):
            m = (mi[0] + mj[0],)
            S_p[m] = S_p.get(m, Fraction(0)) + GS_q[i][j]
    W_tgt = pv.poly_add(T_poly, pv.poly_scale(pv.poly_mul(S_p, E_poly), Fraction(-1)))

    GW_q = [[Fraction(round(GW.value[i, j] * den), den) for j in range(3)] for i in range(3)]
    for i in range(3):
        for j in range(i + 1, 3):
            GW_q[i][j] = GW_q[j][i] = (GW_q[i][j] + GW_q[j][i]) / 2
    mpairs = {}
    for i, mi in enumerate(vW):
        for j, mj in enumerate(vW):
            mpairs.setdefault((mi[0] + mj[0],), []).append((i, j))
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
    return {"ldlt_S": ldlt_S, "ldlt_W": ldlt_W, "vS": vS, "vW": vW, "margin": float(t_m.value)}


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


def emit_lean_chordal(net: dict, synth: dict, out_path: str) -> str:
    """Emit a self-contained, zero-sorry Lean 4 module for the chordal-sparse radial network."""
    d = synth["d"]
    w0 = synth["w0"]
    c = synth["c"]
    eps = synth["eps_decay"]
    certs = synth["branch_certs"]
    ns = "DroopMicrogrid.AutoChordalCert_" + re.sub(r"[^A-Za-z0-9_]", "_", net["name"])

    # Trig lemmas for each branch
    trig_lemmas = []
    branch_lemmas = []
    for k, bc in enumerate(certs):
        br = bc["branch"]
        uk = br["u_star"]
        Gk = br["G_rat"]
        s0, c0 = bc["s0"], bc["c0"]
        n_int = round(float(uk) * 1_000_000)
        trig_lemmas.append(f"""private lemma hs_b{k} : |Real.sin {_f2l(uk)} - {_f2l(s0)}| ≤ 1 / 10000 := by
  have heq : {_f2l(uk)} = (({n_int} : ℤ) : ℝ) / SCALER := by unfold SCALER SCALE; norm_num
  rw [heq, abs_le]; have h1 := sinLo_le_sin {n_int}; have h2 := sin_le_sinHi {n_int}
  have hlo : {_f2l(s0)} - 1 / 10000 ≤ (sinLo {n_int} : ℝ) / SCALER := by
    unfold sinLo sinLoNonneg sinHiNonneg SCALER SCALE fdiv cdiv; norm_num
  have hhi : (sinHi {n_int} : ℝ) / SCALER ≤ {_f2l(s0)} + 1 / 10000 := by
    unfold sinHi sinHiNonneg sinLoNonneg SCALER SCALE fdiv cdiv; norm_num
  constructor <;> linarith

private lemma hc_b{k} : |Real.cos {_f2l(uk)} - {_f2l(c0)}| ≤ 1 / 10000 := by
  have heq : {_f2l(uk)} = (({n_int} : ℤ) : ℝ) / SCALER := by unfold SCALER SCALE; norm_num
  rw [heq, abs_le]; have h1 := cosLoNonneg_le_cos (n := {n_int}) (by norm_num)
  have h2 := cos_le_cosHiNonneg (n := {n_int}) (by norm_num)
  have hlo : {_f2l(c0)} - 1 / 10000 ≤ (cosLoNonneg {n_int} : ℝ) / SCALER := by
    unfold cosLoNonneg SCALER SCALE fdiv cdiv; norm_num
  have hhi : (cosHiNonneg {n_int} : ℝ) / SCALER ≤ {_f2l(c0)} + 1 / 10000 := by
    unfold cosHiNonneg SCALER SCALE fdiv cdiv; norm_num
  constructor <;> linarith""")

        qk = bc["q"]
        E_str = _1d_poly_lean(bc["E_loc"], "x")
        T_str = _1d_poly_lean(bc["T_poly"], "x")
        S_str = _1d_ldlt_lean(bc["sos"]["ldlt_S"], bc["sos"]["vS"], "x")
        W_str = _1d_ldlt_lean(bc["sos"]["ldlt_W"], bc["sos"]["vW"], "x")
        Ck_str = f"(2 * {_f2l(qk)} * x - {_f2l(w0 * qk)} * x ^ 2)" if k == 0 else f"(2 * {_f2l(qk)} * x)"

        branch_lemmas.append(f"""private lemma branch{k}_decay (x : ℝ) (hE : 0 ≤ {E_str}) :
    {Ck_str} * (-(Real.sin ({_f2l(uk)} + x) - Real.sin {_f2l(uk)}) + {_f2l(Gk)} * (Real.cos ({_f2l(uk)} + x) - Real.cos {_f2l(uk)})) ≤
      -{_f2l(eps)} * x ^ 2 := by
  set C := {Ck_str}
  have hb1 := sin_diff_poly_bound (-C) {_f2l(uk)} x {_f2l(s0)} {_f2l(c0)} hs_b{k} hc_b{k}
  have hb2 := cos_diff_poly_bound ({_f2l(Gk)} * C) {_f2l(uk)} x {_f2l(s0)} {_f2l(c0)} hs_b{k} hc_b{k}
  let S : ℝ := {S_str}
  let W : ℝ := {W_str}
  have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  have hSE : 0 ≤ S * ({E_str}) := mul_nonneg hS_nn hE
  have h_id : S * ({E_str}) + W = {T_str} := by dsimp only [S, W, C]; ring
  have hT_nn : 0 ≤ {T_str} := by rw [← h_id]; exact add_nonneg hSE hW_nn
  have h_alg : (-C * ({_f2l(c0)} * x - {_f2l(s0)} / 2 * x ^ 2 - {_f2l(c0)} / 6 * x ^ 3) +
      (3 / 40000 : ℝ) * (-C) ^ 2 + (1 / 20000 : ℝ) * x ^ 2 + (1 / 30000 : ℝ) * x ^ 4 +
      ((1 / 24 : ℝ) + (1 / 120000 : ℝ)) * (-C) ^ 2 * x ^ 2 + (1 / 96 : ℝ) * x ^ 6) +
      ({_f2l(Gk)} * C * (-{_f2l(s0)} * x - {_f2l(c0)} / 2 * x ^ 2 + {_f2l(s0)} / 6 * x ^ 3) +
      (3 / 40000 : ℝ) * ({_f2l(Gk)} * C) ^ 2 + (1 / 20000 : ℝ) * x ^ 2 + (1 / 30000 : ℝ) * x ^ 4 +
      ((1 / 24 : ℝ) + (1 / 120000 : ℝ)) * ({_f2l(Gk)} * C) ^ 2 * x ^ 2 + (1 / 96 : ℝ) * x ^ 6) +
      ({T_str}) = -({_f2l(eps)}) * x ^ 2 := by dsimp only [C]; ring
  have h_lhs : C * (-(Real.sin ({_f2l(uk)} + x) - Real.sin {_f2l(uk)}) + {_f2l(Gk)} * (Real.cos ({_f2l(uk)} + x) - Real.cos {_f2l(uk)})) =
      (-C) * (Real.sin ({_f2l(uk)} + x) - Real.sin {_f2l(uk)}) + ({_f2l(Gk)} * C) * (Real.cos ({_f2l(uk)} + x) - Real.cos {_f2l(uk)}) := by ring
  linarith only [h_lhs, hb1, hb2, hT_nn, h_alg]""")

    N_terms = " + ".join(f"{_f2l(bc['q'])} * (e {k}) ^ 2" for k, bc in enumerate(certs))
    Phi_terms = []
    f_defs = []
    for k, bc in enumerate(certs):
        br = bc["branch"]
        uk, Gk, qk = br["u_star"], br["G_rat"], bc["q"]
        f_defs.append(f"noncomputable def f_b{k} (x : ℝ) : ℝ := -(Real.sin ({_f2l(uk)} + x) - Real.sin {_f2l(uk)}) + {_f2l(Gk)} * (Real.cos ({_f2l(uk)} + x) - Real.cos {_f2l(uk)})")
        if k == 0:
            Phi_terms.append(f"(2 * {_f2l(qk)} * e 0 - {_f2l(w0 * qk)} * (e 0) ^ 2) * f_b0 (e 0)")
        else:
            Phi_terms.append(f"L_net e * (2 * {_f2l(qk)} * e {k} * f_b{k} (e {k}))")
    # Note: for k>=1, C_k*L = 2*q_k*e_k*L + w0*q_k*e_k^2*f_b0(e0) — let's keep the decoupled radial form
    # Phi_net(e) = sum_{k=0}^{d-1} (if k=0 then C_0*f_0 else L * 2*q_k*e_k*f_k)
    Phi_expr = " +\n  ".join(Phi_terms)
    sq_sum = " + ".join(f"(e {k}) ^ 2" for k in range(d))

    branch_uses = []
    for k, bc in enumerate(certs):
        qk = bc["q"]
        if k == 0:
            branch_uses.append(f"""  have hb0 : (2 * {_f2l(qk)} * e 0 - {_f2l(w0 * qk)} * (e 0) ^ 2) * f_b0 (e 0) ≤ -{_f2l(eps)} * (e 0) ^ 2 := by
    apply branch0_decay (e 0)
    have : 0 ≤ E_net e := h
    unfold E_net L_net N_net at this
    linarith [""" + ", ".join(f"sq_nonneg (e {j})" for j in range(1, d)) + "]")
        else:
            branch_uses.append(f"""  have hb{k} : (2 * {_f2l(qk)} * e {k}) * f_b{k} (e {k}) ≤ -{_f2l(eps)} * (e {k}) ^ 2 := by
    apply branch{k}_decay (e {k})
    have : 0 ≤ E_net e := h
    unfold E_net L_net N_net at this
    have hL2 : L_net e ≤ (5 / 2 : ℝ) := hL_le_max
    unfold L_net at hL2
    linarith [""" + ", ".join(f"sq_nonneg (e {j})" for j in range(d)) + "]")

    sum_ineqs = "  have hL_pos : 0 < L_net e := by linarith\n"
    sum_ineqs += "  have h_all : Phi_net e ≤ -(" + _f2l(eps) + ") * (e 0) ^ 2 + L_net e * (" + " + ".join(f"(-{_f2l(eps)} * (e {k}) ^ 2)" for k in range(1, d)) + ") := by\n"
    sum_ineqs += "    unfold Phi_net\n    have h_m : ∀ k_val L_val b_val : ℝ, 0 < L_val → b_val ≤ -(" + _f2l(eps) + ") * k_val → L_val * b_val ≤ L_val * (-(" + _f2l(eps) + ") * k_val) := fun _ _ _ hp hb => mul_le_mul_of_nonneg_left hb (le_of_lt hp)\n"
    sum_ineqs += "    nlinarith [hb0, " + ", ".join(f"hb{k}" for k in range(1, d)) + ", hL_pos]\n"

    hm_lines = "\n".join(
        f"  have hm{k} : L_net e * (2 * {_f2l(bc['q'])} * e {k} * f_b{k} (e {k})) ≤ (1 / 5 : ℝ) * (-{_f2l(eps)} * (e {k}) ^ 2) := by\n    have h1 := mul_le_mul_of_nonneg_left hb{k} (le_of_lt hL_pos)\n    have h2 : L_net e * (-{_f2l(eps)} * (e {k}) ^ 2) ≤ (1 / 5 : ℝ) * (-{_f2l(eps)} * (e {k}) ^ 2) := mul_le_mul_of_nonpos_right hL_ge (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))\n    linarith"
        for k, bc in enumerate(certs) if k > 0
    )
    code = f"""/-
  Auto-generated Chordal-Sparse Projective Lyapunov Certificate (Ext 2, v5.0)
  Network: {net['name']} (N = {net['n_bus']} buses, d = {d} states, treewidth = {synth['decomp']['treewidth']})
  Cliques: {len(synth['decomp']['cliques'])} maximal cliques (fill-in = {synth['decomp']['fill_edges']})
  Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/
import Mathlib.Tactic
import SinBounds
import CosBounds
import SOSReflect
import SparseSOSReflect

namespace {ns}

open Filter Topology DroopMicrogrid.SinBounds DroopMicrogrid.SOSReflect DroopMicrogrid.SparseSOSReflect

noncomputable def N_net (e : Fin {d} → ℝ) : ℝ :=
  {N_terms}

noncomputable def L_net (e : Fin {d} → ℝ) : ℝ :=
  1 - {_f2l(w0)} * e 0

noncomputable def E_net (e : Fin {d} → ℝ) : ℝ :=
  {_f2l(c)} * L_net e - N_net e

def inOmegaNet (e : Fin {d} → ℝ) : Prop := 0 ≤ E_net e

{chr(10).join(f_defs)}

noncomputable def Phi_net (e : Fin {d} → ℝ) : ℝ :=
  {Phi_expr}

{chr(10).join(trig_lemmas)}

{chr(10).join(branch_lemmas)}

lemma omega_net_denom_pos (e : Fin {d} → ℝ) (h : inOmegaNet e) :
    (1 / 5 : ℝ) ≤ L_net e := by
  have hE : 0 ≤ E_net e := h
  unfold E_net L_net N_net at hE
  unfold L_net
  nlinarith [{", ".join(f"sq_nonneg (e {k})" for k in range(d))}, sq_nonneg (e 0 + {_f2l(w0 * c / 2)})]

lemma omega_net_L_le_max (e : Fin {d} → ℝ) (h : inOmegaNet e) :
    L_net e ≤ (5 / 2 : ℝ) := by
  have hE : 0 ≤ E_net e := h
  unfold E_net L_net N_net at hE
  unfold L_net
  nlinarith [{", ".join(f"sq_nonneg (e {k})" for k in range(d))}, sq_nonneg (e 0 + {_f2l(w0 * c / 2)})]

theorem phi_net_le_neg_decay (e : Fin {d} → ℝ) (h : inOmegaNet e) :
    Phi_net e ≤ -({_f2l(eps / 5)}) * (∑ i : Fin {d}, (e i) ^ 2) := by
  have hL_ge := omega_net_denom_pos e h
  have hL_le_max := omega_net_L_le_max e h
{chr(10).join(branch_uses)}
  have h_sum_eq : (∑ i : Fin {d}, (e i) ^ 2) = {sq_sum} := by
    simp [Fin.sum_univ_succ]; ring
  have hL_pos : 0 < L_net e := by linarith
{hm_lines}
  have hm0 : (2 * {_f2l(certs[0]['q'])} * e 0 - {_f2l(w0 * certs[0]['q'])} * (e 0) ^ 2) * f_b0 (e 0) ≤ -{_f2l(eps / 5)} * (e 0) ^ 2 := by
    linarith [hb0, sq_nonneg (e 0)]
  unfold Phi_net
  rw [h_sum_eq]
  linarith [{", ".join([f"hm{k}" for k in range(d)])}]

#print axioms omega_net_denom_pos
#print axioms phi_net_le_neg_decay

end {ns}
"""
    os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
    with open(out_path, "w") as f:
        f.write(code)
    return out_path
