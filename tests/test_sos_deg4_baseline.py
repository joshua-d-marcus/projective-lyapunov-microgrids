"""Fast checks for scripts/sos_deg4_baseline.py (issue #7).

Run from the repository root:  python3 -m unittest tests.test_sos_deg4_baseline -v
Needs numpy and scipy.
"""
import json
import math
import os
import sys
import tempfile
import unittest

import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "scripts"))

import sos_deg4_baseline as sb  # noqa: E402


def _linear_bench(xstar, safe):
    """dz/dt = -z, so V = |z|^2 decays everywhere and only containment binds."""
    return {"f": lambda x1, x2: (-(x1 - xstar[0]), -(x2 - xstar[1])),
            "xstar": xstar, "safe": safe, "r0": 0.01}


def _identity_quadratic():
    L = np.zeros((5, 5))
    L[0, 0] = L[1, 1] = 1.0  # V4(z) = z1^2 + z2^2
    return L[np.tril_indices(5)]


class TestAreaEvaluator(unittest.TestCase):
    def test_disc_in_box_off_centre(self):
        # Largest disc about (0.9, 0) inside [-1.2, 1.2]^2 has radius 0.3.
        grid = sb.Grid(_linear_bench((0.9, 0.0), sb.in_box), 401)
        area, info = sb.evaluate(_identity_quadratic(), grid, details=True)
        exact = math.pi * 0.3 ** 2
        self.assertAlmostEqual(area, exact, delta=0.02 * exact)
        self.assertAlmostEqual(info["c"], 0.09, delta=0.01)

    def test_disc_in_hexagon_centred(self):
        # Nearest hexagon face |u1 - u2| = 1.2 lies at distance 1.2 / sqrt(2).
        grid = sb.Grid(_linear_bench((0.0, 0.0), sb.in_hexagon), 401)
        area = sb.evaluate(_identity_quadratic(), grid)
        exact = math.pi * 0.72
        self.assertAlmostEqual(area, exact, delta=0.01 * exact)

    def test_decay_violation_limits_level(self):
        # dz/dt = +z: the unstable linearisation is rejected outright.
        bench = {"f": lambda x1, x2: (x1, x2), "xstar": (0.0, 0.0),
                 "safe": sb.in_box, "r0": 0.01}
        grid = sb.Grid(bench, 101)
        self.assertEqual(sb.evaluate(_identity_quadratic(), grid), 0.0)

    def test_projective_closed_form_matches_grid(self):
        # The grid area of the paper's Omega_c agrees with the closed-form area.
        for k in (1, 2, 3):
            ref = sb.projective_reference(sb.BENCHMARKS[k], sb.Grid(sb.BENCHMARKS[k], 401))
            self.assertAlmostEqual(ref["grid_area_at_paper_c"], ref["closed_form_area_at_paper_c"],
                                   delta=0.005 * ref["closed_form_area_at_paper_c"])

    def test_equilibria(self):
        for k in (1, 2, 3):
            b = sb.BENCHMARKS[k]
            f = np.array(b["f"](*b["xstar"]), dtype=float)
            self.assertLess(np.abs(f).max(), 1e-12)
            self.assertLess(np.linalg.eigvals(sb.jacobian(b["f"], b["xstar"])).real.max(), 0)


class TestTinySearch(unittest.TestCase):
    def test_tiny_run_writes_json(self):
        with tempfile.TemporaryDirectory() as tmp:
            sb.main(["--bench", "2", "--seeds", "0", "--maxiter", "2", "--popsize", "3",
                     "--grid", "41", "--final-grid", "61", "--out", tmp])
            with open(os.path.join(tmp, "bench2.json")) as fh:
                d = json.load(fh)
        run = d["runs"][0]
        # The warm start is in the initial population, so DE cannot do worse on the search grid.
        self.assertGreaterEqual(run["search_grid_area"], d["warm_start_search_grid_area"])
        self.assertGreater(d["best"]["area"], 0.0)
        self.assertEqual(len(run["theta"]), 15)
        for key in ("config", "best", "paper", "wall_time_s", "projective_reference_same_evaluator"):
            self.assertIn(key, d)


if __name__ == "__main__":
    unittest.main()
