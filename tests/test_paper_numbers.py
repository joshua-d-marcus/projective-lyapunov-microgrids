"""Fast checks for scripts/paper_numbers.py (GitHub issue #11).

Runs the closed-form part of the comparison (no script logs, no RK4 grids)
and checks the comparison logic. Expected mismatches are listed explicitly so
that a change in the paper or in the certificates shows up here.

    python -m unittest tests.test_paper_numbers -v
"""

import math
import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "scripts"))

import paper_numbers as pn  # noqa: E402

# Closed-form rows that do not match the manuscript on main (see the CSV notes).
EXPECTED_CLOSED_FORM_MISMATCHES = set()


class TestComparison(unittest.TestCase):
    def test_tolerance_is_half_unit_in_last_digit(self):
        self.assertTrue(pn.compare("2.6948", 2.69477))
        self.assertTrue(pn.compare("2.6948", 2.69484))
        self.assertFalse(pn.compare("2.6948", 2.69486))
        self.assertTrue(pn.compare("+471.85", 471.851))
        self.assertTrue(pn.compare("120,429", 120429))
        self.assertFalse(pn.compare("120,429", 120430))
        self.assertTrue(pn.compare("23", 23.27, cmp="ge"))

    def test_decimals(self):
        self.assertEqual(pn.decimals_of("+0.0970"), 4)
        self.assertEqual(pn.decimals_of("13,530"), 0)


class TestClosedForm(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = pn.finalize(pn.build_rows(logs=os.path.join(HERE, "no-such-dir"), numeric=False), pn.tex_lines())
        cls.by_id = {r["id"]: r for r in cls.rows}

    def test_every_printed_value_is_located_in_the_tex(self):
        lost = [r["id"] for r in self.rows if not r["tex_found"]]
        self.assertEqual(lost, [])

    def test_primary_certificate_numbers_match(self):
        for rid in ("b1_area", "b2_area", "b3_area", "b4_vol", "b5_vol", "b6_area", "b7_vol", "pq_vol", "n1_area",
                    "cor_b1_ceiling", "cor_b2_ceiling", "b4_ceil", "b5_ceil", "b7_ceil", "pq_ceil", "b4_volS"):
            self.assertEqual(self.by_id[rid]["status"], "matched", rid)

    def test_area_formula_against_lean_values(self):
        self.assertAlmostEqual(pn.B1.volume, 2.694767, places=6)
        self.assertAlmostEqual(pn.B2.volume, 2.461534, places=6)
        self.assertAlmostEqual(pn.B1.R2, 0.858843, places=6)
        self.assertAlmostEqual(3 * math.pi / 20, 0.471239, places=6)

    def test_closed_form_mismatches_are_the_known_ones(self):
        cf = {r["id"] for r in self.rows if r["status"] == "mismatched" and r["source"] == "closed form"}
        self.assertEqual(cf, EXPECTED_CLOSED_FORM_MISMATCHES)

    def test_script_rows_are_not_run_without_logs(self):
        self.assertEqual(self.by_id["t4_mc_vol"]["status"], "not run")
        self.assertEqual(self.by_id["cbf_unf_max"]["status"], "not run")

    def test_sos_rows_match_results_values(self):
        r = self.by_id["t1_sos_area"]
        self.assertEqual(r["status"], "matched")
        self.assertAlmostEqual(r["regen"], 1.9809, places=4)
        self.assertAlmostEqual(self.by_id["t2_sos_area"]["regen"], 2.2453, places=4)
        self.assertAlmostEqual(self.by_id["t3_sos_area"]["regen"], 2.0377, places=4)

    def test_statuses_are_known(self):
        for r in self.rows:
            self.assertIn(r["status"], pn.STATUSES)


class TestLogParsing(unittest.TestCase):
    def test_grab(self):
        text = "[Projective CBF]   max |u| = 0.9994 rad (limit 1.2000) | min E = 0.002167 >= 0"
        self.assertEqual(pn.grab(text, r"Projective CBF\]\s+max \|u\| = ([0-9.]+)"), 0.9994)
        self.assertIsNone(pn.grab(None, r"x"))


if __name__ == "__main__":
    unittest.main()
