"""Regression tests for the v5.1 correctness findings.

Run from the repository root:  python3 -m unittest discover -s tests -v
Needs numpy, scipy and cvxpy (CLARABEL).
"""
import json
import math
import os
import re
import subprocess
import sys
import tempfile
import unittest

import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCRIPTS = os.path.join(ROOT, "scripts")
CASE9 = os.path.join(ROOT, "examples", "case9_radial.m")
sys.path.insert(0, SCRIPTS)

import network_import as ni  # noqa: E402
import projective_verify as pv  # noqa: E402


def _run_verifier(spec, *extra):
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
        json.dump(spec, f)
        path = f.name
    try:
        return subprocess.run(
            [sys.executable, os.path.join(SCRIPTS, "projective_verify.py"), path, *extra],
            capture_output=True, text=True, cwd=ROOT,
        )
    finally:
        os.unlink(path)


NONSYM_SPEC = {
    "name": "NonSymmetricQ",
    "model": "second_order_gfm",
    "equilibrium": ["0", "0"],
    "gamma_max": "1.12",
    "B": "1", "G": "0", "D": ["2", "2"], "M": ["1", "1"],
    "certificate": {"Q": [["1", "0.75"], ["0.25", "1"]], "w": ["0", "0"], "c": "1"},
}


class TestSafetyInputValidation(unittest.TestCase):
    """Finding (b): a nonsymmetric Q passed the exact S-lemma check."""

    def test_counterexample_is_real(self):
        # e = (1.14, -0.57) is inside {e^T Q e <= 1} but |e_0| > 1.12.
        Q = np.array([[1, 0.75], [0.25, 1]])
        e = np.array([1.14, -0.57])
        self.assertLess(float(e @ Q @ e), 1.0)
        self.assertGreater(abs(e[0]), 1.12)

    def test_nonsymmetric_Q_rejected(self):
        r = _run_verifier(NONSYM_SPEC, "--skip-sos")
        self.assertNotEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertIn("symmetric", (r.stdout + r.stderr).lower())
        self.assertNotIn("PASS — S-LEMMA", r.stdout)

    def _bad(self, **changes):
        spec = json.loads(json.dumps(NONSYM_SPEC))
        spec["certificate"]["Q"] = [["1", "0"], ["0", "1"]]
        for key, val in changes.items():
            if key in ("Q", "w", "c"):
                spec["certificate"][key] = val
            else:
                spec[key] = val
        with self.assertRaises(ValueError):
            pv.MicrogridSpec(spec)

    def test_malformed_inputs_rejected(self):
        self._bad(Q=[["1", "0"]])                       # not square
        self._bad(Q=[["1", "0", "0"], ["0", "1", "0"], ["0", "0", "1"]])  # wrong dimension
        self._bad(w=["0"])                              # wrong length
        self._bad(c="0")                                # c must be > 0
        self._bad(c="-1")
        self._bad(gamma_max="0")
        self._bad(D=["2"])                              # wrong length
        self._bad(M=["1", "0"])                         # inertia must be > 0
        self._bad(D=["2", "-1"])                        # damping must be > 0
        self._bad(model="unknown_model")
        self._bad(equilibrium=["0", "0", "0"])          # second_order_gfm needs d = 2
        self._bad(Q=[["1", "nan"], ["nan", "1"]])       # non-finite

    def test_valid_examples_still_accepted(self):
        for name in ("gfm_lossy_valid.json",):
            with open(os.path.join(ROOT, "examples", name)) as f:
                pv.MicrogridSpec(json.load(f))


class TestEmittedDerivative(unittest.TestCase):
    """Finding (a): the emitted decay expression dropped w0*f0(e0)*sum_{i>0} q_i e_i^2."""

    @classmethod
    def setUpClass(cls):
        cls.net = ni.parse_matpower_m(CASE9)
        cls.synth = ni.synthesize_chordal_network(cls.net, model="decoupled")

    def _points(self, n=200, seed=1):
        rng = np.random.default_rng(seed)
        d = self.synth["d"]
        pts = []
        while len(pts) < n:
            e = rng.uniform(-0.8, 0.8, size=d)
            if ni.omega_eval(self.synth, e) >= 0:
                pts.append(e)
        return pts

    def test_numerator_matches_finite_difference(self):
        # Phi_net must equal L^2 * dV/dt along the model vector field.
        for e in self._points():
            F = ni.vector_field_eval(self.synth, e)
            h = 1e-6
            fd = (ni.v_eval(self.synth, e + h * F) - ni.v_eval(self.synth, e - h * F)) / (2 * h)
            L = ni.l_eval(self.synth, e)
            self.assertAlmostEqual(ni.phi_eval(self.synth, e), fd * L * L, places=6)

    def test_numerator_includes_coupling_term(self):
        # Point used to reproduce the finding: the two expressions differ.
        e = np.array([-0.3] + [0.12] * (self.synth["d"] - 1))
        self.assertGreaterEqual(ni.omega_eval(self.synth, e), 0)
        coupling = ni.coupling_term_eval(self.synth, e)
        self.assertGreater(abs(coupling), 1e-3)

    def test_decay_bound_holds_on_samples(self):
        decay = float(self.synth["eps_decay"] / 5)
        for e in self._points():
            self.assertLessEqual(ni.phi_eval(self.synth, e), -decay * float(e @ e) + 1e-12)

    def test_lean_ties_derivative_to_decay(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = os.path.join(tmp, "Case9RadialAutoCert.lean")
            ni.emit_lean_chordal(self.net, self.synth, out, model="decoupled")
            src = open(out, encoding="utf-8").read()
        code = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
        for name in ("V_net_hasDerivAt", "phi_net_le_neg_decay", "vdot_net_le_neg_decay", "auto_net_roa_theorem",
                     "auto_net_solution_exists"):
            self.assertIn(f"theorem {name}", src)
        self.assertIn("Ndot_net e * L_net e - N_net e * Ldot_net e", src)
        self.assertIsNone(re.search(r"\bsorry\b", code))
        self.assertNotIn("native_decide", code)


class TestImportedEquilibrium(unittest.TestCase):
    """Finding (c): clamping and rounding to denominators <= 10 zeroed nonzero branch angles."""

    @classmethod
    def setUpClass(cls):
        cls.net = ni.parse_matpower_m(CASE9)
        cls.eq = ni.solve_radial_equilibrium(cls.net)

    def test_no_nonzero_flow_rounded_to_zero(self):
        for br in self.eq["branches"]:
            if abs(br["p_branch"]) > 1e-9:
                self.assertNotEqual(br["u_star"], 0, br)

    def test_nodal_residual_bounded(self):
        # Residual of the original lossy nodal power-balance equations at the
        # rational equilibrium used in the certificate.
        self.assertLessEqual(self.eq["nodal_residual"], ni.EQ_RESIDUAL_TOL)
        self.assertLessEqual(ni.EQ_RESIDUAL_TOL, 1e-3)

    def test_infeasible_injection_raises_instead_of_clamping(self):
        net = ni.parse_matpower_m(CASE9)
        net["P_net"] = np.array(net["P_net"]) * 20.0
        with self.assertRaises(ValueError):
            ni.solve_radial_equilibrium(net)


class DecimalInputsAreExact(unittest.TestCase):
    """A JSON decimal must not be rounded to a nearby small fraction (audit finding)."""

    def test_float_kept_as_written(self):
        from fractions import Fraction
        self.assertEqual(pv.to_frac(0.399999), Fraction(399999, 1000000))
        self.assertEqual(pv.to_frac(0.4), Fraction(2, 5))
        self.assertEqual(pv.to_frac("0.399999"), Fraction(399999, 1000000))
        self.assertEqual(pv.to_frac("3/10"), Fraction(3, 10))


if __name__ == "__main__":
    unittest.main()
