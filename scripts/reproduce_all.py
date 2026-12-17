#!/usr/bin/env python3
"""Regenerate the manuscript's numbers and figures and compare them (issue #11).

One command:

    python scripts/reproduce_all.py          # fast generators (about 1 minute)
    python scripts/reproduce_all.py --full   # also rerun the slow sweeps (hours)

Steps:
1. Run every fast generator script and save its stdout in
   results/reproduce/logs/<name>.txt.
2. Draw the five manuscript figures into results/reproduce/figures/
   (scripts/figures/*.py; paper/*.png is never written).
3. Run scripts/paper_numbers.py, which recomputes the closed-form numbers,
   parses the logs and the committed results (results/sos_deg4,
   results/family_sweep), and writes results/reproduce/paper_numbers.csv.
4. Print the summary: matched / mismatched / superseded / no generator /
   machine-dependent / not run, and write results/reproduce/summary.txt.

The slow generators (certificate_family_sweep.py, about 18 min on 2
processes; the degree-4 SOS baseline, about 8 min per benchmark and not in
this checkout) run only with --full; otherwise their committed outputs are
read.  Exit status is that of paper_numbers.py (nonzero if any number
mismatches) or 2 if a generator fails.
"""

import argparse
import os
import platform
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
OUT = os.path.join(ROOT, "results", "reproduce")
LOGS = os.path.join(OUT, "logs")
FIGS = os.path.join(OUT, "figures")

FAST = [
    ("certify_lyapunov", ["scripts/certify_lyapunov.py"]),
    ("certify_second_order", ["scripts/certify_second_order.py"]),
    ("engineering_payoff", ["scripts/engineering_payoff.py"]),
    ("n_minus_1_cct", ["scripts/n_minus_1_cct.py"]),
    ("n_minus_1_comparison", ["scripts/n_minus_1_comparison.py"]),
    ("projective_cbf_sim", ["scripts/projective_cbf_sim.py"]),
]
FIGURES = [
    "lyapunov_envelope_comparison",
    "second_order_envelope_comparison",
    "lossy_ring_envelope_comparison",
    "bench6_hybrid_gfm",
    "projective_cbf_filter",
]


def run(name, argv, log_path, extra_text=""):
    t0 = time.time()
    proc = subprocess.run([sys.executable] + argv, cwd=ROOT, capture_output=True, text=True)
    dt = time.time() - t0
    with open(log_path, "w", encoding="utf-8") as f:
        f.write(proc.stdout)
        if proc.stderr:
            f.write("\n--- stderr ---\n" + proc.stderr)
        f.write(extra_text)
    status = "ok" if proc.returncode == 0 else f"FAILED (exit {proc.returncode})"
    print(f"  {name:36s} {dt:7.1f} s  {status}")
    return proc.returncode, dt


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--full", action="store_true", help="also rerun the slow generators")
    args = ap.parse_args()
    os.makedirs(LOGS, exist_ok=True)
    os.makedirs(FIGS, exist_ok=True)
    t_all = time.time()
    failures = []

    print("Generators (stdout in results/reproduce/logs/):")
    for name, argv in FAST:
        rc, _ = run(name, argv, os.path.join(LOGS, name + ".txt"))
        if rc:
            failures.append(name)
    # MATPOWER import: the emitted Lean file goes to a temporary directory and is
    # only read for its residual line; the repository's Case9RadialAutoCert.lean is untouched.
    with tempfile.TemporaryDirectory() as tmp:
        lean = os.path.join(tmp, "Case9RadialAutoCert.lean")
        proc_argv = ["scripts/projective_verify.py", "--matpower", "examples/case9_radial.m",
                     "--network-model", "decoupled", "--emit-lean", lean]
        log = os.path.join(LOGS, "matpower_case9.txt")
        rc, _ = run("projective_verify --matpower case9", proc_argv, log)
        if rc:
            failures.append("matpower_case9")
        elif os.path.exists(lean):
            with open(lean, encoding="utf-8") as f:
                resid = [ln.strip() for ln in f if "max residual" in ln]
            with open(log, "a", encoding="utf-8") as f:
                f.write("\n--- residual line of the emitted Lean file ---\n" + "\n".join(resid) + "\n")
    if args.full:
        rc, _ = run("certificate_family_sweep (slow)",
                    ["scripts/certificate_family_sweep.py", "--procs", "2"],
                    os.path.join(LOGS, "certificate_family_sweep.txt"))
        if rc:
            failures.append("certificate_family_sweep")
        print("  degree-4 SOS baseline: no script in this checkout; results/sos_deg4/*.json are read as committed")

    print("Figures (results/reproduce/figures/):")
    for name in FIGURES:
        rc, _ = run(name, [os.path.join("scripts", "figures", name + ".py"), FIGS], os.path.join(LOGS, "figure_" + name + ".txt"))
        if rc:
            failures.append("figure " + name)

    print("Comparison:")
    t0 = time.time()
    proc = subprocess.run([sys.executable, "scripts/paper_numbers.py", "--logs", LOGS, "--require-logs",
                           "--out", os.path.join(OUT, "paper_numbers.csv")], cwd=ROOT, capture_output=True, text=True)
    print(proc.stdout.rstrip())
    if proc.stderr:
        print(proc.stderr.rstrip(), file=sys.stderr)
    wall = time.time() - t_all
    env = f"python {platform.python_version()} on {platform.platform()}"
    try:
        import numpy, scipy, matplotlib, cvxpy  # noqa: E401
        env += f"; numpy {numpy.__version__}, scipy {scipy.__version__}, matplotlib {matplotlib.__version__}, cvxpy {cvxpy.__version__}"
    except ImportError:
        pass
    summary = (proc.stdout.rstrip() + f"\n\ncomparison {time.time()-t0:.1f} s; total wall time {wall:.1f} s\n{env}\n"
               + (f"generator failures: {', '.join(failures)}\n" if failures else ""))
    with open(os.path.join(OUT, "summary.txt"), "w", encoding="utf-8") as f:
        f.write(summary)
    print(f"Total wall time {wall:.1f} s ({env})")
    if failures:
        print("Generator failures: " + ", ".join(failures))
        return 2
    return proc.returncode


if __name__ == "__main__":
    sys.exit(main())
