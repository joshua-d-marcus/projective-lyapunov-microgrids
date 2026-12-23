"""How long a deep voltage sag one grid-forming inverter survives, for every value inside its tolerances.

    python scripts/clearing_time.py --setpoint 0.8 --droop 0.01 --filter-hz 30 --reactance 0.48 --limit 1.2
    python scripts/clearing_time.py --plants --emit-lean ClearingTimePlants.lean

Prints the longest fault for which a certificate is found, in milliseconds, and the same time with the 10% model
margin of docs/limiter-model.md taken off. The certificate is a list of exact fractions. `verify` rechecks it with
fractions only, and ClearingTimeCheck.lean proves that a list passing the same check implies the statement in
docs/clearing-time.md. Python standard library only. Per unit, radians and seconds.

Method. The reactance range is cut into pieces. On each piece `d0` is an angle the operating angle cannot exceed,
`du` one up to which the inverter still pushes back after the fault, and `steps` bounds its power from below between
them. The fault is survived when
    (tau w)^2 < (du - d)^2 + 2 tau mp (area between the power and the setpoint from d to du)
holds at clearing, where d and w bound the angle and the rate.
"""
import argparse
from dataclasses import dataclass
from fractions import Fraction as F
import math

PI = F(3141592, 10**6), F(3141593, 10**6)
MARGIN = F(11, 10)
LEFT = 3                       # the angle is followed down to -3 rad


@dataclass(frozen=True)
class Box:
    """Closed ranges of the plant values. R = ratio X. Voltage left during the fault: 0 to `sag`."""
    setpoint: tuple
    reactance: tuple
    ratio: tuple
    limit: tuple
    mp: tuple
    tau: tuple
    sag: F = F(3, 10)


@dataclass(frozen=True)
class Piece:
    x_lo: F
    x_hi: F
    d0: F
    du: F
    q: F                       # added resistance at du is at most this
    d_clear: F
    u_clear: F                 # tau times the rate at clearing is at most this
    steps: tuple               # (end angle, resistance bound, power bound) from d_clear up to du


def box(setpoint, droop, filter_hz, reactance, limit, ratio=("0.1", "0.1"), hz=60, tol=("0.05", "0.1", "0.05"), sag="0.3"):
    a, b, c = map(F, tol)
    s, x, i, k = F(setpoint), F(reactance), F(limit), F(droop) * 2 * F(hz)
    around = lambda v, t: (v * (1 - t), v * (1 + t))
    return Box(around(s, a), around(x, b), tuple(map(F, ratio)), around(i, c), (k * PI[0], k * PI[1]),
               (1 / (2 * PI[1] * F(filter_hz)), 1 / (2 * PI[0] * F(filter_hz))), F(sag))


# Taylor bounds, valid for angles from 0
def sin_lo(y): return y - y**3 / 6 + y**5 / 120 - y**7 / 5040
def cos_lo(y): return 1 - y**2 / 2 + y**4 / 24 - y**6 / 720
def cos_hi(y): return cos_lo(y) + y**8 / 40320
def exp_neg_lo(x): y = x / 16; return (1 - y + y**2 / 2 - y**3 / 6) ** 16 if y <= 1 else F(0)
def exp_neg_hi(x): y = min(x / 16, F(1)); return (1 - y + y**2 / 2) ** 16


def free_power(b, p, g):
    """Lower bound of the power at every angle from g to pi/2 where the limiter is idle."""
    return (p.x_hi * sin_lo(g) + b.ratio[0] * p.x_lo * (1 - cos_hi(g))) / (p.x_hi**2 + (b.ratio[1] * p.x_hi) ** 2)


def limited_power(b, p, g, q):
    """Lower bound of the power at every angle up to g where the limiter acts, if q passes `resistance_ok`."""
    return b.limit[0] ** 2 * (b.ratio[0] * p.x_lo - q / 2 + p.x_lo / 2 * sin_lo(g) / (1 - cos_lo(g)))


def resistance_ok(b, p, g, q):
    return q >= 0 and q * q >= 2 * (1 - cos_lo(g)) / b.limit[0] ** 2 - p.x_lo**2


def verify_piece(b, p, T):
    """The checks of `Piece.ok` in ClearingTimeCheck.lean, in the same order."""
    P1, P2 = b.setpoint
    r_max = b.ratio[1] * p.x_hi * b.limit[1] ** 2
    start, area = p.d_clear, F(0)
    for g, q, low in p.steps:
        if not (start < g and P2 <= low <= free_power(b, p, start) and low <= limited_power(b, p, g, q) and resistance_ok(b, p, g, q)):
            return False
        area, start = area + (low - P2) * (g - start), g
    return (0 < p.d0 <= p.d_clear < p.du <= F(3, 2) and start == p.du
            and P2 <= free_power(b, p, p.d0)
            and resistance_ok(b, p, p.du, p.q) and P2 <= limited_power(b, p, p.du, p.q)
            and r_max < P1 and (b.limit[1] + r_max - P1) * p.du <= LEFT * (P1 - r_max)
            and b.sag <= cos_lo(p.du) and b.sag * b.limit[1] + r_max <= P1
            and b.tau[1] * b.mp[1] * P2 * (1 - exp_neg_lo(T / b.tau[0])) <= p.u_clear
            and p.d0 + b.mp[1] * P2 * (T - b.tau[0] * (1 - exp_neg_hi(T / b.tau[1]))) <= p.d_clear
            and p.u_clear**2 < (p.du - p.d_clear) ** 2 + 2 * b.tau[0] * b.mp[0] * area)


def verify(b, pieces, T):
    ends = [b.reactance[0]] + [p.x_hi for p in pieces]
    return (0 < T and 0 < b.setpoint[0] <= b.setpoint[1] and 0 < b.reactance[0]
            and 0 <= b.ratio[0] <= b.ratio[1] <= 1 and 0 < b.limit[0] <= b.limit[1] and 0 < b.mp[0] <= b.mp[1]
            and 0 < b.tau[0] <= b.tau[1] and 0 <= b.sag
            and [p.x_lo for p in pieces] == ends[:-1] and b.reactance[1] <= ends[-1]
            and all(p.x_lo <= p.x_hi and verify_piece(b, p, T) for p in pieces))


# Search. Floats may be used here, because every result goes through `verify`.
def up(v, places=5): return F(math.ceil(v * 10**places), 10**places)
def down(v, places=5): return F(math.floor(v * 10**places), 10**places)


def q_for(b, p, g):
    return up(math.sqrt(max(0.0, float(2 * (1 - cos_lo(g)) / b.limit[0] ** 2 - p.x_lo**2))) + 1e-9)


def bisect(good, lo, hi, n=22):
    for _ in range(n):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if good(mid) else (lo, mid)
    return lo


def find_piece(b, T, x_lo, x_hi, steps):
    blank = Piece(x_lo, x_hi, F(0), F(0), F(0), F(0), F(0), ())
    P2 = b.setpoint[1]
    d0 = up(bisect(lambda g: free_power(b, blank, down(g)) < P2, 0.01, 1.5) + 1e-5)
    limited = lambda g: limited_power(b, blank, g, q_for(b, blank, g))
    if limited(d0) <= P2:
        return None
    du = down(bisect(lambda g: limited(down(g)) >= P2 and b.sag <= cos_lo(down(g)), float(d0), 1.5))
    u = up(b.tau[1] * b.mp[1] * P2 * (1 - exp_neg_lo(T / b.tau[0])))
    d_clear = up(d0 + b.mp[1] * P2 * (T - b.tau[0] * (1 - exp_neg_hi(T / b.tau[1]))))
    if not d0 <= d_clear < du:
        return None
    nodes = [down(d_clear + (du - d_clear) * F(k, steps)) for k in range(1, steps)] + [du]
    rows, start = [], d_clear
    for g in nodes:
        if g <= start:
            return None
        q = q_for(b, blank, g)
        rows.append((g, q, down(min(free_power(b, blank, start), limited_power(b, blank, g, q)))))
        start = g
    rows[-1] = rows[-1][:2] + (max(rows[-1][2], P2),)
    piece = Piece(x_lo, x_hi, d0, du, q_for(b, blank, du), d_clear, u, tuple(rows))
    return piece if verify_piece(b, piece, T) else None


def certify(b, T, steps=6, max_pieces=40):
    """Pieces covering the reactance range, each as wide as the check allows. None if that fails."""
    pieces, x = [], b.reactance[0]
    smallest = (b.reactance[1] - x) / max_pieces
    while x < b.reactance[1]:
        width, best = b.reactance[1] - x, None
        if (best := find_piece(b, T, x, b.reactance[1], steps)) is None:
            lo, hi = F(0), width
            for _ in range(8):
                mid = (lo + hi) / 2
                x_hi = down(x + mid)
                p = find_piece(b, T, x, x_hi, steps) if x_hi > x else None
                lo, hi, best = (mid, hi, p) if p else (lo, mid, best)
        if best is None or (best.x_hi < b.reactance[1] and best.x_hi - x < smallest):
            return None
        pieces.append(best)
        x = best.x_hi
    return pieces if verify(b, pieces, T) else None


def longest(b, steps=6, max_pieces=40, resolution=F(1, 1000)):
    """Longest certified fault, a multiple of `resolution`, with its certificate."""
    lo, hi, best = 0, 1, None
    while (c := certify(b, hi * resolution, steps, max_pieces)) and hi < 2000:
        lo, hi, best = hi, 2 * hi, c
    while hi - lo > 1:
        mid = (lo + hi) // 2
        c = certify(b, mid * resolution, steps, max_pieces)
        lo, hi, best = (mid, hi, c) if c else (lo, mid, best)
    return lo * resolution, best


# Plants of docs/clearing-time.md: setpoint, droop, filter in Hz, reactance, current limit. R = X/10.
PLANTS = {1: ("0.8", "0.01", "30", "0.48", "1.2"), 2: ("0.8", "0.02", "5", "0.48", "1.2"),
          3: ("0.7", "0.01", "5", "0.82", "1.2")}


def plant_box(k):
    return box(*PLANTS[k])


def lean_q(v):
    return str(v.numerator) if v.denominator == 1 else f"{v.numerator}/{v.denominator}"


def emit_plant(name, b, pieces, T, droop, filter_hz, hz):
    """Lean data, the kernel check, and the statement in plant terms."""
    q, ms = lean_q, int(T * 1000)
    fields = [("P1", b.setpoint[0]), ("P2", b.setpoint[1]), ("X1", b.reactance[0]), ("X2", b.reactance[1]),
              ("k1", b.ratio[0]), ("k2", b.ratio[1]), ("I1", b.limit[0]), ("I2", b.limit[1]), ("m1", b.mp[0]), ("m2", b.mp[1]),
              ("τ1", b.tau[0]), ("τ2", b.tau[1]), ("sag", b.sag)]
    out = [f"def {name}Box : Box where"] + [f"  {k} := {q(v)}" for k, v in fields]
    out += ["", f"def {name}Pieces : List Piece := ["]
    for i, p in enumerate(pieces):
        out.append(f"  ⟨{q(p.x_lo)}, {q(p.x_hi)}, {q(p.d0)}, {q(p.du)}, {q(p.q)}, {q(p.d_clear)}, {q(p.u_clear)}, [")
        out.append(",\n".join(f"    ⟨{q(g)}, {q(r)}, {q(low)}⟩" for g, r, low in p.steps) + "]⟩" + ("," if i + 1 < len(pieces) else "]"))
    mp, tau = f"{q(F(droop))} * (2 * Real.pi * {hz})", f"1 / (2 * Real.pi * {q(F(filter_hz))})"
    pc = lambda r: f"{float(r[0]):g} to {float(r[1]):g}"
    ratio = "X / 10" if b.ratio == (F(1, 10), F(1, 10)) else None
    r_args, r_name = ("", f"({ratio})") if ratio else (f" (hR : {q(b.ratio[0])} * X ≤ R ∧ R ≤ {q(b.ratio[1])} * X)", "R")
    out += ["", f"theorem {name}_check : check {name}Box ({q(T)}) {name}Pieces = true := by decide +kernel", "",
            f"/-- Setpoint {pc(b.setpoint)}, reactance {pc(b.reactance)}, " + ("resistance a tenth of it" if ratio else f"resistance {pc(b.ratio)} of it") +
            f", current limit {pc(b.limit)},",
            f"droop {float(F(droop)) * 100:g}% at {hz} Hz, power filter {filter_hz} Hz, any current limiter: every sag that leaves at most",
            f"{float(b.sag) * 100:g}% of the voltage and lasts at most {ms} ms is survived. -/",
            f"theorem {name}_survives_{ms}ms {{Pset X {'' if ratio else 'R '}Imax : ℝ}} (hP : {q(b.setpoint[0])} ≤ Pset ∧ Pset ≤ {q(b.setpoint[1])})",
            f"    (hX : {q(b.reactance[0])} ≤ X ∧ X ≤ {q(b.reactance[1])}){r_args} (hI : {q(b.limit[0])} ≤ Imax ∧ Imax ≤ {q(b.limit[1])})",
            f"    (L : Limiter {r_name} X Imax) :",
            f"    L.Survives ({tau}) ({mp}) Pset ({q(b.sag)}) ({q(T)}) := by",
            f"  have hc : {name}Box.Contains {r_name} X Imax ({tau}) ({mp}) Pset := by",
            f"    constructor <;> simp only [{name}Box] <;> push_cast",
            "    · exact hP", "    · exact hX",
            "    · constructor <;> linarith" + (" [hX.1]" if ratio else " [hR.1, hR.2]"), "    · exact hI",
            "    · exact droop_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)",
            "    · exact filter_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)",
            f"  simpa [{name}Box] using survives_of_check {name}_check hc L", ""]
    return "\n".join(out)


HEADER = """import ClearingTimeCheck

/-!
# Clearing times proved for {what}

Generated by `python scripts/clearing_time.py {options}`. Do not edit.
The statement and its limits are in docs/clearing-time.md. A time is a statement about the two-state
model. Divide it by 1.10 before use, see docs/limiter-model.md.
-/

namespace DroopMicrogrid.ClearingTime

"""


def lean_file(entries, what, options):
    """`entries`: (name, box, pieces, T, droop, filter_hz, hz)."""
    header = HEADER.format(what=what, options=options)
    names = [f"{e[0]}_survives_{int(e[3] * 1000)}ms" for e in entries]
    return (header + "\n".join(emit_plant(*e) for e in entries) + "\nend DroopMicrogrid.ClearingTime\n\n"
            + "".join(f"#print axioms DroopMicrogrid.ClearingTime.{n}\n" for n in names))


def plant_entries():
    entries = []
    for k, (_, droop, filter_hz, _, _) in PLANTS.items():
        b = plant_box(k)
        T, pieces = longest(b)
        entries.append((f"plant{k}", b, pieces, T, droop, filter_hz, 60))
    return entries


def plants_file(entries=None):
    return lean_file(entries or plant_entries(), "three weak-grid plants",
                     "--plants --emit-lean ClearingTimePlants.lean")


def main():
    a = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    a.add_argument("--plants", action="store_true", help="the three plants of docs/clearing-time.md")
    a.add_argument("--setpoint", help="power setpoint, per unit")
    a.add_argument("--droop", help="frequency droop, per unit, e.g. 0.01 for 1%%")
    a.add_argument("--filter-hz", help="corner of the power filter, Hz")
    a.add_argument("--reactance", help="grid plus transformer reactance, per unit")
    a.add_argument("--limit", help="current limit, per unit")
    a.add_argument("--r-over-x", nargs=2, default=["0", "0.1"], metavar=("LOW", "HIGH"), help="range of R/X (default 0 to 0.1)")
    a.add_argument("--tolerance", nargs=3, default=["0.05", "0.1", "0.05"], metavar=("P", "X", "I"), help="of setpoint, reactance, limit")
    a.add_argument("--sag", default="0.3", help="largest voltage left during the fault (default 0.3)")
    a.add_argument("--hz", type=int, default=60)
    a.add_argument("--breaker-ms", type=float, help="clearing time of the breaker, to compare with")
    a.add_argument("--emit-lean", metavar="FILE")
    o = a.parse_args()
    if o.plants:
        entries = plant_entries()
    else:
        values = [o.setpoint, o.droop, o.filter_hz, o.reactance, o.limit]
        if None in values:
            a.error("give --setpoint, --droop, --filter-hz, --reactance and --limit, or --plants")
        b = box(*values, ratio=tuple(o.r_over_x), hz=o.hz, tol=tuple(o.tolerance), sag=o.sag)
        T, pieces = longest(b)
        entries = [("plant", b, pieces, T, o.droop, o.filter_hz, o.hz)]
    for name, b, pieces, T, *_ in entries:
        if not pieces:
            print(f"{name}: no certificate found, send to detailed simulation. This does not show that the plant fails.")
            continue
        usable = math.floor(T * 1000 / MARGIN)
        line = f"{name}: survives every fault up to {float(T * 1000):g} ms in the two-state model, {usable} ms with the 10% model margin"
        if o.breaker_ms:
            line += ". " + ("Cleared by the screen" if usable >= o.breaker_ms else "Not cleared, send to detailed simulation")
        print(line)
    if o.emit_lean and all(e[2] for e in entries):
        text = plants_file(entries) if o.plants else lean_file(entries, "one plant", "with the values below")
        with open(o.emit_lean, "w", encoding="utf-8") as f:
            f.write(text)


if __name__ == "__main__":
    main()
