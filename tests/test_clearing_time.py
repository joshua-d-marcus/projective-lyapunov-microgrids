"""Checks behind docs/clearing-time.md: the pass mark, the certificates in exact fractions, and attempts to break the claim."""
from dataclasses import replace
from fractions import Fraction as F
from pathlib import Path
import re
import sys
import unittest

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import clearing_time as ct
from inverter_reduced import ReducedInverter

SIMULATED_WORST_MS = {1: 70.8, 2: 43.2, 3: 183.0}


def simulate(plant, T, n, seed):
    """Share of random cases inside the tolerances that lose synchronism after a fault of T seconds.

    Half of each value sits at an end of its range. The limiter adds an impedance of random angle between resistance and
    reactance, and the voltage left during the fault jumps between eight random levels.
    """
    Ps, droop, fc, Xn, limit = map(float, ct.PLANTS[plant])
    rng, mp, tau = np.random.default_rng(seed), droop * 120 * np.pi, 1 / (2 * np.pi * fc)

    def pick(a, b):
        return np.where(rng.random(n) < 0.5, rng.choice([a, b], n), rng.uniform(a, b, n))

    P, X, limit = pick(0.95 * Ps, 1.05 * Ps), pick(0.9 * Xn, 1.1 * Xn), pick(0.95 * limit, 1.05 * limit)
    R, phi, sag = X / 10, pick(0, np.pi / 2), pick(0, 0.3)[:, None] * (rng.random((n, 8)) < 0.8)
    c, s = np.cos(phi), np.sin(phi)

    def power(V, d):
        size2 = 1 + V * V - 2 * V * np.cos(d)
        b = R * c + X * s
        lam = np.maximum(np.sqrt(np.maximum(b * b + size2 / limit**2 - X * X - R * R, 0)) - b, 0)
        r, x = R + lam * c, X + lam * s
        return (V * ((np.cos(d) - V) * r + x * np.sin(d)) + R * size2) / (r * r + x * x)

    def step(d, w, V, h):
        f = lambda d, w: (w, (-w + mp * (P - power(V, d))) / tau)
        a, b = f(d, w)
        a2, b2 = f(d + h / 2 * a, w + h / 2 * b)
        a3, b3 = f(d + h / 2 * a2, w + h / 2 * b2)
        a4, b4 = f(d + h * a3, w + h * b3)
        return d + h / 6 * (a + 2 * a2 + 2 * a3 + a4), w + h / 6 * (b + 2 * b2 + 2 * b3 + b4)

    lo, hi = np.zeros(n), 2 * np.arcsin(limit * np.hypot(R, X) / 2)
    for _ in range(50):
        mid = (lo + hi) / 2
        low = power(1.0, mid) < P
        lo, hi = np.where(low, mid, lo), np.where(low, hi, mid)
    d0 = d = (lo + hi) / 2
    w = np.zeros(n)
    for k in range(160):
        d, w = step(d, w, sag[:, k // 20], T / 160)
    h = min(2e-3, tau / 4)
    for _ in range(int(2.0 / h)):
        d, w = step(d, w, 1.0, h)
    return np.mean(np.abs(d - d0) > 0.05)


class ProvedTimes(unittest.TestCase):
    def setUp(self):
        text = (ROOT / "ClearingTimePlants.lean").read_text(encoding="utf-8")
        self.ms = {int(k): float(t) for k, t in re.findall(r"theorem plant(\d)_survives_(\d+)ms", text)}

    def test_pass_mark(self):
        self.assertEqual(set(self.ms), {1, 2, 3})
        for k, worst in SIMULATED_WORST_MS.items():
            self.assertGreaterEqual(self.ms[k], 0.8 * worst)
            self.assertLess(self.ms[k], worst)

    def test_simulated_worst_case(self):
        """The corner used for the pass mark: high setpoint, low reactance, low limit, no voltage left."""
        for k, worst in SIMULATED_WORST_MS.items():
            Ps, droop, fc, X, limit = map(float, ct.PLANTS[k])
            inv = ReducedInverter(0.9 * X * (0.1 + 1j), 1.05 * Ps, droop * 120 * np.pi, 1 / (2 * np.pi * fc), Imax=0.95 * limit)
            self.assertAlmostEqual(1e3 * inv.clearing_time(0.0, T=1.2e-3 * worst), worst, delta=0.3)

    def test_no_simulated_case_is_lost_within_the_proved_time(self):
        for k, t in self.ms.items():
            self.assertEqual(simulate(k, t / 1e3, 4000, k), 0)

    def test_the_simulation_can_find_lost_cases(self):
        for k, worst in SIMULATED_WORST_MS.items():
            self.assertGreater(simulate(k, 1.1 * worst / 1e3, 4000, k), 0)


class Certificates(unittest.TestCase):
    def test_lean_file_is_the_generated_one(self):
        self.assertEqual((ROOT / "ClearingTimePlants.lean").read_text(encoding="utf-8"), ct.plants_file())

    def test_wrong_certificates_are_refused(self):
        b = ct.plant_box(2)
        T, pieces = ct.longest(b)
        self.assertTrue(ct.verify(b, pieces, T))
        self.assertFalse(ct.verify(b, pieces, T * F(5, 4)))
        self.assertFalse(ct.verify(b, pieces[1:], T))
        self.assertFalse(ct.verify(replace(b, limit=(b.limit[0] * F(9, 10), b.limit[1])), pieces, T))
        self.assertFalse(ct.verify(replace(b, setpoint=(b.setpoint[0], b.setpoint[1] * F(11, 10))), pieces, T))
        p = pieces[0]
        for bad in (replace(p, d0=p.d0 - F(1, 50)), replace(p, du=p.du + F(1, 50)), replace(p, u_clear=p.u_clear * F(9, 10)),
                    replace(p, steps=p.steps[:-1]), replace(p, q=p.q * F(9, 10))):
            self.assertFalse(ct.verify(b, [bad] + pieces[1:], T))


if __name__ == "__main__":
    unittest.main()
