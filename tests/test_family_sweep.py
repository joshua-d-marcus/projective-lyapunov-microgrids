"""Fast checks for scripts/certificate_family_sweep.py (issue #17).

Run from the repository root:  python3 -m unittest tests.test_family_sweep -v
Needs numpy and scipy (cvxpy only for the secant SDP test).
"""
import os
import sys
import unittest

import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "scripts"))

import certificate_family_sweep as fs  # noqa: E402


class BaselineReproduction(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.base = fs.baseline_reproduction()

    def test_repository_numbers(self):
        self.assertAlmostEqual(self.base["repo_projective_ms"], 98.09, places=2)
        self.assertAlmostEqual(self.base["repo_quadratic_ms"], 103.85, places=2)

    def test_generic_entry_limit_matches(self):
        self.assertAlmostEqual(self.base["generic_projective_ms"], self.base["repo_projective_ms"], places=6)
        self.assertAlmostEqual(self.base["generic_quadratic_ms"], self.base["repo_quadratic_ms"], places=6)

    def test_repository_certificates_pass_checks(self):
        self.assertTrue(self.base["projective_passes_grid_check"])
        self.assertTrue(self.base["quadratic_passes_grid_check"])
        self.assertTrue(self.base["quadratic_passes_sampled_secant_lmi"])

    def test_sampled_secants_inside_paper_bounds(self):
        # The paper bounds the ground secants in [3/8, 11/10], the tie sine secant in
        # [(1 - 0.85^2/6)(1 - 0.85^2/2), 1] and the tie loss secant by 0.34 in magnitude.
        g1, g2, tsin, tloss = self.base["secant_ranges"]
        for lo, hi in (g1, g2):
            self.assertGreater(lo, 3 / 8)
            self.assertLess(hi, 11 / 10)
        self.assertGreater(tsin[0], (1 - 0.85**2 / 6) * (1 - 0.85**2 / 2))
        self.assertLessEqual(tsin[1], 1 + 1e-3)
        self.assertLess(max(abs(tloss[0]), abs(tloss[1])), 0.34)


class GridCheckRejects(unittest.TestCase):
    def test_level_beyond_containment_rejected(self):
        m = fs.N1Model()
        Q, w, _ = fs.N1_PROJ_PAPER
        self.assertFalse(fs.contained(m, Q, w, 0.6))

    def test_unstable_shape_rejected(self):
        # Reversed dynamics: no level of any certificate can decay.
        m = fs.N1Model(D=-1.0)
        Js = fs.jacobians(m)
        self.assertEqual(fs.max_level(m, np.eye(2), np.zeros(2), Js), 0.0)

    def test_safe_exit_bounds_entry(self):
        m = fs.N1Model()
        Q, w, c = fs.N1_PROJ_PAPER
        self.assertLess(fs.entry_time(m, Q, w, c), fs.safe_exit_time(m))


class SecantSDP(unittest.TestCase):
    def test_secant_quadratic_at_least_paper(self):
        try:
            import cvxpy  # noqa: F401
        except ImportError:
            self.skipTest("cvxpy not installed")
        m = fs.N1Model()
        cert = fs.optimise_secant(m, "entry")
        self.assertIsNotNone(cert)
        t = fs.MS_PER_UNIT * fs.entry_time(m, *cert)
        # Sampled secant ranges are tighter than the paper's, so the optimum is at least 103.85 ms.
        self.assertGreaterEqual(t, 103.84)
        self.assertLess(t, fs.MS_PER_UNIT * fs.safe_exit_time(m))


if __name__ == "__main__":
    unittest.main()
