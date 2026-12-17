#!/usr/bin/env python3
"""Generate the Putinar SOS decay certificates of NMinus1ContingencyCert.lean.

For each contingency mode (b01, b02, b12) of the 3-bus lossy ring the script builds the
polynomial upper bound Phi_hi of the projective Lie numerator
    Phi = C1 * f1 + C2 * f2,  C1 = L dN/dz1 + (3/2) N,  C2 = L dN/dz2,
with N = z1^2 + z2^2, L = 1 - (3/2) z1, using the Taylor envelopes of
SOSReflect.sin_diff_poly_bound / cos_diff_poly_bound (trig constants rounded to 1e-4).
The directed tie flows are P12 = g(d, d*) and P21 = g(-d, -d*), with
    g(d, d*) = sin d - sin d* + G (cos d* - cos d),  G = 2/5,
so the conductance (loss) term has the same sign at both ends of the tie line.

It then finds S (degree 4) and W (degree 6) SOS with
    T := -Phi_hi - (1/200)(z1^2 + z2^2) = S * E + W,   E = (1/4) L - N,
rounds the Gram matrices to rationals, repairs W so the identity holds exactly, checks both
Gram matrices by exact LDL^T, and prints the Lean proof of each phi_mode*_neg theorem.

Usage: python scripts/n_minus_1_cert.py --write NMinus1ContingencyCert.lean
"""
import argparse
import math
import re
import sys
from fractions import Fraction

import numpy as np
import cvxpy as cp
import sympy as sp

z1, z2 = sp.symbols("z1 z2")
EPS = sp.Rational(1, 200)
GC = sp.Rational(2, 5)

# (angle a, sin a, cos a rounded) for each line; the Lean file proves |sin a - sr|, |cos a - cr| <= 1e-4.
LINES = {
    "1": (sp.Rational(1, 2), sp.Rational(4794, 10000), sp.Rational(8776, 10000), z1, "1 / 2", "z1", "hs_1", "hc_1"),
    "2": (sp.Rational(1, 5), sp.Rational(1987, 10000), sp.Rational(9801, 10000), z2, "1 / 5", "z2", "hs_2", "hc_2"),
    "12": (sp.Rational(3, 10), sp.Rational(2955, 10000), sp.Rational(9553, 10000), z1 - z2, "3 / 10", "(z1 - z2)", "hs_12", "hc_12"),
}

MODES = [
    ("phi_mode0_intact_neg", (1, 1, 1)),
    ("phi_mode1_line12_out_neg", (1, 1, 0)),
    ("phi_mode2_line02_out_neg", (1, 0, 1)),
    ("phi_mode3_line01_out_neg", (0, 1, 1)),
]

# Each target is a certificate V = (z1^2 + z2^2) / (1 - a z1) <= c with region E = c (1 - a z1) - N >= 0.
#   "base":   NMinus1ContingencyCert.lean, a = 3/2, c = 1/4 (the module's Phi_mode and inOmegaN1).
#   "family": NMinus1ProjectiveFamily.lean, a = 160/231, c = 17787/32000 (the disk InDisk).
TARGETS = {
    "base": dict(
        a=sp.Rational(3, 2), c=sp.Rational(1, 4),
        names=[n for n, _ in MODES],
        hyp="inOmegaN1 z1 z2", phi="Phi_mode",
        hE_tac="unfold inOmegaN1 E_n1 L_n1 N_n1 cN1 at h; linarith",
        C1_lean="2 * z1 - (3 / 2 : ℝ) * z1 ^ 2 + (3 / 2 : ℝ) * z2 ^ 2",
        C2_lean="2 * z2 - 3 * z1 * z2",
        unfold="unfold Phi_mode f1_mode f2_mode L_n1 N_n1"),
    "family": dict(
        a=sp.Rational(160, 231), c=sp.Rational(17787, 32000),
        names=["phi_fam_mode0_intact_neg", "phi_fam_mode1_line12_out_neg",
               "phi_fam_mode2_line02_out_neg", "phi_fam_mode3_line01_out_neg"],
        hyp="InDisk z1 z2", phi="PhiFam",
        hE_tac="unfold InDisk at h; nlinarith only [h]",
        C1_lean="2 * z1 - (160 / 231 : ℝ) * z1 ^ 2 + (160 / 231 : ℝ) * z2 ^ 2",
        C2_lean="2 * z2 - (320 / 231 : ℝ) * z1 * z2",
        unfold="unfold PhiFam f1_mode f2_mode L a"),
}


def use_target(name):
    """Set the module-level polynomials C1, C2, E and SYM_C for one target."""
    global C1, C2, E, SYM_C, TG
    TG = TARGETS[name]
    a, c = TG["a"], TG["c"]
    N = z1**2 + z2**2
    C1 = sp.expand((1 - a * z1) * 2 * z1 + a * N)
    C2 = sp.expand((1 - a * z1) * 2 * z2)
    E = sp.expand(c * (1 - a * z1) - N)
    SYM_C = {
        "-C1": -C1, "2/5C1": GC * C1, "-C2": -C2, "2/5C2": GC * C2,
        "-(C1-C2)": -(C1 - C2), "2/5(C1+C2)": GC * (C1 + C2),
    }

# Lean spellings of the multipliers.
LEAN_C = {
    "-C1": "(-C1)", "2/5C1": "((2 / 5 : ℝ) * C1)",
    "-C2": "(-C2)", "2/5C2": "((2 / 5 : ℝ) * C2)",
    "-(C1-C2)": "(-(C1 - C2))", "2/5(C1+C2)": "((2 / 5 : ℝ) * (C1 + C2))",
}


def terms_for_mode(b):
    """List of (kind, line, multiplier key): Phi = sum multiplier * (trig(a+h) - trig a)."""
    b01, b02, b12 = b
    out = []
    if b01:
        out += [("sin", "1", "-C1"), ("cos", "1", "2/5C1")]
    if b02:
        out += [("sin", "2", "-C2"), ("cos", "2", "2/5C2")]
    if b12:
        out += [("sin", "12", "-(C1-C2)"), ("cos", "12", "2/5(C1+C2)")]
    return out


def envelope(kind, X, line):
    a, sr, cr, H = LINES[line][:4]
    if kind == "sin":
        lin = X * (cr * H - sr / 2 * H**2 - cr / 6 * H**3)
    else:
        lin = X * (-sr * H - cr / 2 * H**2 + sr / 6 * H**3)
    return (lin + sp.Rational(3, 40000) * X**2 + sp.Rational(1, 20000) * H**2 + sp.Rational(1, 30000) * H**4
            + (sp.Rational(1, 24) + sp.Rational(1, 120000)) * X**2 * H**2 + sp.Rational(1, 96) * H**6)


def envelope_lean(kind, key, line):
    a, sr, cr, H, a_s, h_s = LINES[line][:6]
    X = LEAN_C[key]
    srs, crs = c4(sr), c4(cr)
    Xs = X[1:-1] if X.startswith("(-") else X  # match the existing style "-C1 * (...)"
    if kind == "sin":
        lin = f"{Xs} * ({crs} * {h_s} - {srs} / 2 * {h_s} ^ 2 - {crs} / 6 * {h_s} ^ 3)"
    else:
        lin = f"{Xs} * (-{srs} * {h_s} - {crs} / 2 * {h_s} ^ 2 + {srs} / 6 * {h_s} ^ 3)"
    return (f"({lin} + (3 / 40000 : ℝ) * {X} ^ 2 + (1 / 20000 : ℝ) * {h_s} ^ 2 + (1 / 30000 : ℝ) * {h_s} ^ 4"
            f" + ((1 / 24 : ℝ) + (1 / 120000 : ℝ)) * {X} ^ 2 * {h_s} ^ 2 + (1 / 96 : ℝ) * {h_s} ^ 6)")


def c4(x):
    """A rounded trig constant spelled with denominator 10000, as in the hs_*/hc_* lemmas."""
    n = x * 10000
    assert n.q == 1
    return f"({n.p} / 10000 : ℝ)"


def q(x):
    x = sp.Rational(x)
    return f"({x.p} : ℝ)" if x.q == 1 else f"({x.p} / {x.q} : ℝ)"


def mono_lean(m):
    a, b = m
    parts = []
    if a:
        parts.append("z1" if a == 1 else f"z1 ^ {a}")
    if b:
        parts.append("z2" if b == 1 else f"z2 ^ {b}")
    return " * ".join(parts)


def poly_lean(p):
    P = sp.Poly(sp.expand(p), z1, z2)
    terms = []
    for (a, b), c in sorted(P.terms(), key=lambda t: (t[0][0], t[0][1])):
        terms.append(f"{q(c)} * ({mono_lean((a, b))})" if (a, b) != (0, 0) else q(c))
    return " + ".join(terms)


def elean(p):
    """Lean spelling of the region polynomial, in the order used by the committed base file."""
    P = sp.Poly(sp.expand(p), z1, z2)
    order = [(0, 0), (0, 2), (1, 0), (2, 0)]
    assert set(m for m, _ in P.terms()) <= set(order)
    d = dict(P.terms())
    return " + ".join(q(d[m]) if m == (0, 0) else f"{q(d[m])} * ({mono_lean(m)})" for m in order if m in d)


def monos(lo, hi):
    return [(a, d - a) for d in range(lo, hi + 1) for a in range(d, -1, -1)]


def mono_sym(m):
    return z1**m[0] * z2**m[1]


def exact_ldlt(M):
    n = len(M)
    L = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        s = M[j][j] - sum(L[j][k] ** 2 * D[k] for k in range(j))
        if s <= 0:
            return None
        D[j] = s
        for i in range(j + 1, n):
            L[i][j] = (M[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))) / D[j]
    return L, D


def ldlt_lean(ldlt, basis):
    L, D = ldlt
    n = len(basis)
    rows = []
    for k in range(n):
        inner = []
        for i in range(k, n):
            if L[i][k] != 0:
                m = mono_lean(basis[i])
                inner.append(f"({m})" if L[i][k] == 1 else f"{q(L[i][k])} * ({m})")
        rows.append(f"{q(D[k])} * ({' + '.join(inner)}) ^ 2")
    return " +\n    ".join(rows)


def certify(b):
    terms = terms_for_mode(b)
    phi_hi = sum(envelope(k, SYM_C[key], line) for k, line, key in terms)
    T = sp.expand(-phi_hi - EPS * (z1**2 + z2**2))
    PT = sp.Poly(T, z1, z2)
    assert PT.total_degree() <= 6
    vS, vW = monos(1, 2), monos(1, 3)
    PE = sp.Poly(E, z1, z2)
    GS = cp.Variable((len(vS),) * 2, symmetric=True)
    GW = cp.Variable((len(vW),) * 2, symmetric=True)
    t = cp.Variable()
    coeff = {m: 0 for m in monos(0, 6)}
    for i, mi in enumerate(vW):
        for j, mj in enumerate(vW):
            coeff[(mi[0] + mj[0], mi[1] + mj[1])] += GW[i, j]
    for i, mi in enumerate(vS):
        for j, mj in enumerate(vS):
            for (ea, eb), ce in PE.terms():
                coeff[(mi[0] + mj[0] + ea, mi[1] + mj[1] + eb)] += float(ce) * GS[i, j]
    Tc = {m: float(c) for m, c in PT.terms()}
    cons = [GS >> t * np.eye(len(vS)), GW >> t * np.eye(len(vW)), t >= 1e-6]
    cons += [coeff[m] == Tc.get(m, 0.0) for m in coeff]
    prob = cp.Problem(cp.Maximize(t), cons)
    prob.solve(solver=cp.CLARABEL)
    if prob.status not in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE) or t.value is None or t.value <= 0:
        raise RuntimeError(f"mode {b}: SDP infeasible ({prob.status})")

    def rat(M, n, den=10**6):
        R = [[Fraction(round(M[i, j] * den), den) for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                R[i][j] = R[j][i] = (R[i][j] + R[j][i]) / 2
        return R

    GSq = rat(GS.value, len(vS))
    S = sum(sp.Rational(GSq[i][j].numerator, GSq[i][j].denominator) * mono_sym(vS[i]) * mono_sym(vS[j])
            for i in range(len(vS)) for j in range(len(vS)))
    Wt = sp.Poly(sp.expand(T - S * E), z1, z2)
    GWq = rat(GW.value, len(vW))
    pairs = {}
    for i, mi in enumerate(vW):
        for j, mj in enumerate(vW):
            pairs.setdefault((mi[0] + mj[0], mi[1] + mj[1]), []).append((i, j))
    wt = {m: Fraction(int(c.p), int(c.q)) for m, c in Wt.terms()}
    for m in wt:
        if m not in pairs and wt[m] != 0:
            raise RuntimeError(f"mode {b}: monomial {m} outside W basis")
    for m, ps in pairs.items():
        diff = wt.get(m, Fraction(0)) - sum(GWq[i][j] for i, j in ps)
        if diff:
            d = [p for p in ps if p[0] == p[1]]
            if d:
                GWq[d[0][0]][d[0][0]] += diff
            else:
                i0, j0 = ps[0]
                GWq[i0][j0] += diff / 2
                GWq[j0][i0] += diff / 2
    lS, lW = exact_ldlt(GSq), exact_ldlt(GWq)
    if lS is None or lW is None:
        raise RuntimeError(f"mode {b}: rounded Gram matrix not positive definite")

    def sos(ldlt, basis):
        L, D = ldlt
        return sum(sp.Rational(D[k].numerator, D[k].denominator) *
                   sum(sp.Rational(L[i][k].numerator, L[i][k].denominator) * mono_sym(basis[i])
                       for i in range(k, len(basis))) ** 2 for k in range(len(basis)))

    Ssym, Wsym = sos(lS, vS), sos(lW, vW)
    assert sp.expand(Ssym * E + Wsym - T) == 0, "exact identity failed"
    return dict(terms=terms, T=T, lS=lS, lW=lW, vS=vS, vW=vW, margin=float(t.value))


def lean_theorem(name, b, cert):
    b01, b02, b12 = b
    args = f"({b01} : ℝ) ({b02} : ℝ) ({b12} : ℝ)"
    Elean = elean(E)
    rew, hbs, hnames, alg = [], [], [], []
    for kind, line, key in cert["terms"]:
        a, sr, cr, H, a_s, h_s, hs, hc = LINES[line]
        trig = "Real.sin" if kind == "sin" else "Real.cos"
        rew.append(f"{LEAN_C[key]} * ({trig} ({a_s} + {h_s}) - {trig} ({a_s}))")
        hn = f"hb{line}{kind[0]}"
        hnames.append(hn)
        lemma = "sin_diff_poly_bound" if kind == "sin" else "cos_diff_poly_bound"
        hbs.append(f"  have {hn} := {lemma} {LEAN_C[key]} ({a_s} : ℝ) {h_s} {c4(sr)} {c4(cr)} {hs} {hc}")
        alg.append(envelope_lean(kind, key, line))
    Tl = poly_lean(cert["T"])
    lines = [
        "set_option maxHeartbeats 1200000 in",
        f"theorem {name} (z1 z2 : ℝ) (h : {TG['hyp']}) :",
        f"    {TG['phi']} {args} z1 z2 ≤ -(1 / 200 : ℝ) * (z1 ^ 2 + z2 ^ 2) := by",
        f"  have hE : 0 ≤ {Elean} := by {TG['hE_tac']}",
        f"  set C1 : ℝ := {TG['C1_lean']}",
        f"  set C2 : ℝ := {TG['C2_lean']}",
        f"  have hrew : {TG['phi']} {args} z1 z2 =",
        "      " + " + ".join(rew) + " := by",
        f"    {TG['unfold']}; dsimp only [C1, C2]; ring",
        *hbs,
        "  let S : ℝ :=",
        "    " + ldlt_lean(cert["lS"], cert["vS"]),
        "  let W : ℝ :=",
        "    " + ldlt_lean(cert["lW"], cert["vW"]),
        "  have hS_nn : 0 ≤ S := by dsimp only [S]; positivity",
        "  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity",
        f"  have hSE : 0 ≤ S * ({Elean}) := mul_nonneg hS_nn hE",
        f"  have h_id : S * ({Elean}) + W = {Tl} := by dsimp only [S, W]; ring",
        f"  have hT_nn : 0 ≤ {Tl} := by rw [← h_id]; exact add_nonneg hSE hW_nn",
        f"  have h_alg : ({' + '.join(alg)}) + ({Tl}) = -(1 / 200 : ℝ) * (z1 ^ 2 + z2 ^ 2) := by",
        "    dsimp only [C1, C2]; ring",
        f"  linarith only [hrew, {', '.join(hnames)}, hT_nn, h_alg]",
    ]
    return "\n".join(lines) + "\n"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", help="Lean file whose phi_mode theorems are replaced in place")
    ap.add_argument("--target", choices=sorted(TARGETS), default="base",
                    help="base: NMinus1ContingencyCert.lean; family: NMinus1ProjectiveFamily.lean")
    args = ap.parse_args()
    use_target(args.target)
    blocks = {}
    for (_, b), name in zip(MODES, TG["names"]):
        cert = certify(b)
        print(f"{name} {b}: SDP margin {cert['margin']:.3e}, exact identity and LDL^T checks passed")
        blocks[name] = lean_theorem(name, b, cert)
    if args.write:
        src = open(args.write).read()
        for name in TG["names"]:
            pat = re.compile(r"set_option maxHeartbeats 1200000 in\ntheorem " + name + r" .*?(?=set_option maxHeartbeats|inductive ContingencyMode|-- end of generated decay theorems)", re.S)
            src, n = pat.subn(lambda _m: blocks[name], src, count=1)
            if n != 1:
                sys.exit(f"could not locate {name}")
        open(args.write, "w").write(src)
        print(f"wrote {args.write}")


if __name__ == "__main__":
    main()
