"""Checks behind docs/limiter-model.md. Published values are from arXiv 2611.15466 (laboratory inverter)."""
import csv
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import limiter_model_check as check

MARGIN = 1.10          # certified times are divided by this


class TwoStateModel(unittest.TestCase):
    def test_lab_clearing_times(self):
        for model, measured in ((check.lab_circular(), 0.080), (check.lab_virtual(), 0.136)):
            t = model.clearing_time(0.1)
            self.assertLess(abs(t / measured - 1), 0.05)
            self.assertLess(t / MARGIN, measured)

    def test_lab_backward_grid_jump(self):
        self.assertLess(check.lab_virtual().grid_jump(False) / MARGIN, 74)

    def test_forward_grid_jump_is_not_matched(self):
        """The laboratory inverter lost synchronism at 60 deg. No forward figure may be quoted while this holds."""
        self.assertGreater(check.lab_virtual().grid_jump(True) / MARGIN, 60)

    def test_limiter_type_changes_the_answer(self):
        with open(ROOT / "results/limiter_model/plants.csv", newline="") as f:
            t = {r["limiter"]: float(r["two_state_ms"]) for r in csv.DictReader(f)
                 if (r["plant"], r["kvp"], r["kvi"], r["feedforward"], r["qv_droop"], r["residual_voltage"], r["limit"]) == ("1", "0.3", "600", "1", "0", "0.0", "1.2")}
        self.assertGreater(t["virtual impedance"], 3 * t["circular"])


class DetailedModel(unittest.TestCase):
    def test_lab_circular_bracket(self):
        s = check.lab_circular_detail()
        self.assertTrue(s.steady and s.survives_fault(0.1, 0.076))
        self.assertFalse(s.survives_fault(0.1, 0.084))

    def test_lab_virtual_bracket(self):
        s = check.lab_virtual_detail()
        self.assertTrue(s.steady and s.survives_fault(0.1, 0.126))
        self.assertFalse(s.survives_fault(0.1, 0.143))

    def test_slow_voltage_control_is_outside_the_scope(self):
        """Without current feedforward a slow voltage loop loses synchronism well before the two-state answer."""
        s = check.lab_circular_detail(kvp=0.3, kvi=150.0, ff=0.0)
        self.assertFalse(s.survives_fault(0.1, check.lab_circular().clearing_time(0.1) / MARGIN))


class Margin(unittest.TestCase):
    def test_saved_plants_in_scope_respect_the_margin(self):
        with open(ROOT / "results/limiter_model/plants.csv", newline="") as f:
            rows = [r for r in csv.DictReader(f) if r["feedforward"] == "1"]
        self.assertGreaterEqual({r["plant"] for r in rows}, {"1", "2", "3"})
        for r in rows:
            self.assertLessEqual(float(r["two_state_ms"]) / MARGIN, float(r["detailed_ms"]), r)

    def test_saved_row_is_reproduced(self):
        with open(ROOT / "results/limiter_model/plants.csv", newline="") as f:
            saved = list(csv.reader(f))[1]
        self.assertEqual([str(v) for v in check.plant((1, check.CASES[0]))], saved)


if __name__ == "__main__":
    unittest.main()
