"""Issues #8 and #16: the JSON and robust-box emitters state the sine/cosine model and prove
decay, trajectory and existence theorems (issue #12). These tests check the emitted text; CI compiles the output."""
import os
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPTS = os.path.join(os.path.dirname(HERE), "scripts")
sys.path.insert(0, SCRIPTS)

import json  # noqa: E402

import projective_verify as pv  # noqa: E402

SPEC = os.path.join(os.path.dirname(HERE), "examples", "gfm_lossy_valid.json")


class EmitterTests(unittest.TestCase):
    def setUp(self):
        with open(SPEC) as f:
            self.data = json.load(f)
        self.spec = pv.MicrogridSpec(self.data)
        self.sl = pv.check_exact_s_lemma(self.spec)

    def test_json_emitter_states_model_and_theorems(self):
        sos = pv.synthesize_putinar_sos_2d(self.spec, self.sl)
        self.assertTrue(sos["ok"], sos.get("reason"))
        with tempfile.TemporaryDirectory() as d:
            out = pv.emit_lean_2d(self.spec, self.sl, sos, os.path.join(d, "X.lean"))
            text = open(out).read()
        for needle in ("Real.sin ((4 / 5 : ℝ) + z)", "Real.cos ((4 / 5 : ℝ) + z)", "theorem phi_le_neg_decay",
                       "theorem V_net_hasDerivAt", "theorem auto_json_roa_theorem",
                       "theorem auto_json_solution_exists", "inOmegaNet (φ t) →",
                       "sin_diff_poly_bound", "cos_diff_poly_bound"):
            self.assertIn(needle, text)
        self.assertNotIn("sorry", text.split("-/", 1)[1])

    def test_robust_box_emitter(self):
        with tempfile.TemporaryDirectory() as d:
            out = pv.emit_lean_robust_box(self.data, pv.Fraction(9, 5), pv.Fraction(11, 5),
                                          pv.Fraction(19, 20), pv.Fraction(21, 20),
                                          os.path.join(d, "R.lean"), "DroopMicrogrid.R")
            text = open(out).read()
        for tag in ("00", "01", "10", "11"):
            self.assertIn(f"theorem phi_le_neg_decay_v{tag}", text)
        for needle in ("theorem phi_bilinear", "theorem phi_box_decay", "theorem robust_box_roa_theorem",
                       "theorem robust_box_solution_exists"):
            self.assertIn(needle, text)
        self.assertNotIn("sorry", text.split("-/", 1)[1])


if __name__ == "__main__":
    unittest.main()
