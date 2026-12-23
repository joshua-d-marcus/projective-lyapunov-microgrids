"""Compare the two-state inverter model with published tests and with the detailed simulation.

    python scripts/limiter_model_check.py [--jobs 4]      (needs numba; about two minutes on four cores)

Writes results/limiter_model/published.csv and results/limiter_model/plants.csv. Sources, all opened:
  LAB   arXiv 2611.15466 (preprint), 1.5 kVA laboratory inverter, Table C1 and Figs. 14 to 17
  UT    Compel 2025 paper from the Johnson group at UT Austin, detailed simulation, Table II
  PNNL  OSTI 2447899, electromagnetic-transient simulation, Tables I and II
See docs/limiter-model.md for how each published setting was read.
"""
import argparse
import csv
from multiprocessing import Pool
from pathlib import Path

import numpy as np

from inverter_detailed import DetailedInverter
from inverter_reduced import ReducedInverter

OUT = Path(__file__).resolve().parents[1] / "results/limiter_model"
PI2, STEEP = 2 * np.pi, np.arctan(8.0)

W50, ZB = PI2 * 50, 89.2 ** 2 / 1500
Z7, Z5 = complex(0.26, W50 * 0.007) / ZB, complex(0.18, W50 * 0.005) / ZB
LAB = dict(Pref=1.0, mp=W50 / 15, tau=0.2)              # J = 3 s, D = 15 pu
LAB_DETAIL = dict(w0=W50, Lf=0.059, Rf=0.01, C=0.008, wp=5.0, mp=W50 / 15, Pref=1.0, Imax=1.7)
W60 = PI2 * 60
UT = dict(w0=W60, Lf=0.0196, Rf=0.0139, C=0.1086, Lg=0.0294, Rg=0.0209, wp=PI2 * 30, mp=0.01 * W60, mq=0.04, Pref=0.8,
          kvp=1.4476, kvi=0.0273 * W60 ** 2, kcp=0.9817, kci=0.0018 * W60 ** 2, h=2e-6, fixed_setpoint=True)
PLANTS = {1: (0.8, 0.01, 30, 3.0), 2: (0.8, 0.02, 5, 3.0), 3: (0.7, 0.01, 5, 1.5)}   # dispatch, droop, filter Hz, SCR


def lab_circular():
    return ReducedInverter(Z7, Imax=1.7, **LAB)


def lab_virtual():
    return ReducedInverter(Z5, Imax=1.7, phi=STEEP, Zvirtual=0.12j, **LAB)


def lab_threshold(slope):
    return ReducedInverter(Z7, Ith=1.2, slope=slope, phi=STEEP, **LAB)


def lab_circular_detail(**k):
    return DetailedInverter(Lg=Z7.imag, Rg=Z7.real, **{**LAB_DETAIL, **k})


def lab_virtual_detail(**k):
    return DetailedInverter(Lg=Z5.imag, Rg=Z5.real, Xv=0.12, Rv=0.015, Gd=1.0, **{**LAB_DETAIL, **k})


def ms(x):
    return round(1e3 * x, 1)


def published(name):
    if name == "lab circular":
        return [("LAB", "circular limit, sag to 0.1", "clearing time ms", "80", ms(lab_circular().clearing_time(0.1)), ms(lab_circular_detail().clearing_time(0.1)), "")]
    if name.startswith("lab tuning"):
        kvp, kvi, ff = map(float, name.split()[2:])
        return [("LAB", "circular limit, sag to 0.1", "clearing time ms", "80", "", ms(lab_circular_detail(kvp=kvp, kvi=kvi, ff=ff).clearing_time(0.1)), f"voltage control kvp {kvp:g}, kvi {kvi:g}, feedforward {ff:g}")]
    if name == "lab virtual time":
        return [("LAB", "virtual impedance, sag to 0.1", "clearing time ms", "136", ms(lab_virtual().clearing_time(0.1)), ms(lab_virtual_detail().clearing_time(0.1)), "")]
    if name.startswith("lab virtual jump"):
        forward = name.endswith("forward")
        return [("LAB", "virtual impedance, grid angle " + ("forward" if forward else "back"), "largest jump deg", "44 to 60" if forward else "74 to 76", lab_virtual().grid_jump(forward), round(lab_virtual_detail().grid_jump(forward), 1), "")]
    if name == "lab threshold":
        return [("LAB", "threshold virtual impedance, sag to 0.1", "clearing time ms", "110", ms(lab_threshold(s).clearing_time(0.1)), "", n)
                for s, n in ((1.5 * 65 ** 0.5, "kappa 1.5 read as resistance per unit current (as printed)"), (1.5, "kappa 1.5 read as impedance per unit current"))]
    if name.startswith("ut"):
        limit = float(name.split()[1])
        r, d = ReducedInverter(complex(0.0209, 0.0294), 0.8, 0.01 * W60, 1 / (PI2 * 30), Imax=limit), DetailedInverter(Imax=limit, **UT)
        note = "limit as published" if limit == 1.2 else "limit raised 10%, a fitted value"
        return [("UT", "circular limit, sag to 0.2", "clearing time ms", "35.5", ms(r.clearing_time(0.2, T=0.2)), ms(d.clearing_time(0.2, T=0.15)), note),
                ("UT", "circular limit, grid angle back", "largest jump deg", "4.14", r.grid_jump(False), round(d.grid_jump(False), 2), note)]
    rows = []
    for limit, xg, rg, emt in ((1.2, 0, 0, 0.218), (1.5, 0, 0, 0.279), (2.0, 0, 0, 0.359), (2.5, 0, 0, 0.449), (1.5, 0.1, 0.02, 0.429), (1.5, 0.15, 0.02, 0.507), (1.5, 0.2, 0.02, 0.583)):
        angle = 2 * np.arcsin(limit * np.hypot(0.02 + rg, 0.2 + xg) / 2)          # |exp(j a) - 1| = Imax |Z|
        rows.append(("PNNL", f"circular limit {limit:g}, grid reactance {xg:g}", "angle where limiting ends rad", emt, round(angle, 3), "", ""))
    return rows


#        kvp, kvi, ff, mq, residual voltage, limit, virtual reactance
CASES = [(0.3, 600, 1, 0, 0.0, 1.2, 0), (0.3, 150, 1, 0, 0.0, 1.2, 0), (1.0, 600, 1, 0, 0.0, 1.2, 0), (1.0, 600, 0, 0, 0.0, 1.2, 0),
         (0.3, 600, 1, 0, 0.0, 1.2, 0.15), (0.3, 600, 1, 0.05, 0.0, 1.2, 0), (0.3, 600, 1, 0, 0.3, 1.2, 0), (0.3, 600, 1, 0, 0.0, 1.5, 0),
         (0.3, 150, 0, 0, 0.0, 1.2, 0), (0.1, 60, 0, 0, 0.0, 1.2, 0)]


def plant(args):
    number, (kvp, kvi, ff, mq, sag, limit, xv) = args
    Pref, droop, hz, scr = PLANTS[number]
    Z = complex(0.1 / scr, 0.15 + 1 / scr)
    r = ReducedInverter(Z, Pref, droop * W60, 1 / (PI2 * hz), Imax=limit, phi=STEEP if xv else 0.0, Zvirtual=complex(xv / 8, xv))
    d = DetailedInverter(w0=W60, Lf=0.1, C=0.05, Lg=Z.imag, Rg=Z.real, wp=PI2 * hz, mp=droop * W60, mq=mq, Pref=Pref, Imax=limit,
                         kvp=kvp, kvi=kvi, ff=ff, Xv=xv, Rv=xv / 8, Gd=1.0 if xv else 0.5)
    a, b = r.clearing_time(sag, T=0.8), d.clearing_time(sag, T=0.8, tol=1e-3)
    return (number, scr, droop, hz, "virtual impedance" if xv else "circular", limit, sag, kvp, kvi, ff, mq, ms(a), ms(b),
            "" if not b or np.isinf(a + b) else round(100 * (a / b - 1), 1))


def write(path, head, rows):
    with open(path, "w", newline="") as f:
        csv.writer(f, lineterminator="\n").writerows([head, *rows])
    for r in rows:
        print(*r, sep=" | ")


def run(job):
    return published(job[1]) if job[0] == "published" else [plant(job[1])]


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--jobs", type=int, default=4)
    n = ap.parse_args().jobs
    DetailedInverter(h=1e-5, Lg=0.4, Rg=0.03, w0=W60, Lf=0.1, C=0.05, wp=30.0, mp=3.0, Pref=0.5, Imax=1.2, Gd=0.5)   # compile once
    first = [("published", s) for s in ("lab circular", "lab virtual time", "lab virtual jump forward", "lab virtual jump back", "lab threshold", "ut 1.2", "ut 1.32", "pnnl",
                                        *(f"lab tuning {a} {b} {c}" for c in (1, 0) for a, b in ((0.1, 150), (1.0, 600), (0.3, 150))))]
    second = [("plant", (k, c)) for c in CASES for k in PLANTS]
    with Pool(n) as pool:
        got = pool.map(run, first + second, chunksize=1)
    OUT.mkdir(parents=True, exist_ok=True)
    write(OUT / "published.csv", ("source", "case", "quantity", "published", "two_state", "detailed", "note"), [r for g in got[:len(first)] for r in g])
    write(OUT / "plants.csv", ("plant", "short_circuit_ratio", "droop", "filter_hz", "limiter", "limit", "residual_voltage", "kvp", "kvi", "feedforward", "qv_droop",
                               "two_state_ms", "detailed_ms", "two_state_high_percent"), [r for g in got[len(first):] for r in g])
