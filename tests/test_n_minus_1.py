"""Checks of the N-1 analytic comparator and the corrected tie-line model."""
import math
import os
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "scripts"))

import n_minus_1_cct as cct  # noqa: E402
import n_minus_1_comparison as cmp  # noqa: E402


class Comparator(unittest.TestCase):
    def test_all_vertices_decay(self):
        n, minima = cmp.verify_certificate()
        self.assertEqual(n, 36)
        self.assertTrue(all(m > 0 for m in minima))

    def test_entry_limits(self):
        p1 = sum(math.sin(d) + 0.4 * (1 - math.cos(d)) for d in (0.5, 0.3))
        disk, proj, quad = cmp.entry_limits_ms(p1)
        self.assertAlmostEqual(proj, 98.09, places=2)
        self.assertAlmostEqual(quad, 103.85, places=2)


class TieLineModel(unittest.TestCase):
    def test_equilibrium_and_loss_sign(self):
        for b in ((1, 1, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1)):
            f = cct.postfault_ode(*b)
            self.assertLess(max(abs(v) for v in f(0.0, [0.0, 0.0])), 1e-12)
        # Tie only (b01 = b02 = 0): z1' + z2' = -(g12 + g21) = -2 G (cos d* - cos d), the line loss.
        f = cct.postfault_ode(0, 0, 1)
        z = [0.1, -0.05]
        d, ds = 0.3 + z[0] - z[1], 0.3
        total = sum(f(0.0, z))
        self.assertAlmostEqual(total, -2 * 0.4 * (math.cos(ds) - math.cos(d)), places=12)


if __name__ == "__main__":
    unittest.main()
