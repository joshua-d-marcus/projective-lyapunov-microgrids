#!/usr/bin/env python3
"""Analytic generation-trip comparison for the four fixed post-fault modes.

This is an independent benchmark certificate, not a Lean proof or an
operational clearing-time recommendation. It requires only Python's stdlib.
"""

from fractions import Fraction as F
from itertools import product
import math


def verify_certificate():
    # Squared support of z^T H^{-1} z <= 1; positive and negative face distances.
    for support2, plus, minus in (
        (F(49, 100), F(7, 10), F(17, 10)),
        (F(49, 100), F(1), F(14, 10)),
        (F(49, 75), F(9, 10), F(15, 10)),
    ):
        if support2 > min(plus, minus) ** 2:
            raise ValueError("quadratic violates a safety face")

    half_diff = F(17, 20)
    secant_lower = (1 - half_diff**2 / 6) * (1 - half_diff**2 / 2 - F(1, 5))
    if not (secant_lower > F(3, 8) and 1 + F(2, 5)**2 < F(11, 10)**2):
        raise ValueError("edge secant bound does not cover the model")

    minima = []
    n_vertices = 0
    for active in ((1, 1, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1)):
        dets = []
        for x, y, v in product(*[(15, 44) if a else (0,) for a in active]):
            # x,y,v are 40 times the secants. This is 240*sym(QK),
            # with Q = [[1,-1/3],[-1/3,1]], proportional to H^{-1}.
            a, b, c = 6*x + 8*v, -x - y - 8*v, 6*y + 8*v
            det = a*c - b*b
            if a <= 0 or det <= 0:
                raise ValueError("nonpositive quadratic-decay vertex")
            dets.append(det)
            n_vertices += 1
        minima.append(min(dets))
    return n_vertices, minima


def entry_limits_ms(p1_star):
    """First exit times along z = -P1* t (0.8, 0.3), using 100 ms per model unit."""
    d1, d2 = 0.8 * p1_star, 0.3 * p1_star
    d2norm = d1*d1 + d2*d2
    return (
        100 * math.sqrt(0.405 / d2norm),
        100 * (0.375*d1 + math.sqrt((0.375*d1)**2 + d2norm)) / (2*d2norm),
        100 * math.sqrt((0.49 * (1 - 1/9)) / (d2norm - 2*d1*d2/3)),
    )


def main():
    n, minima = verify_certificate()
    print(f"{n} exact decay vertices; minimum scaled determinants: {minima}")
    p1_star = sum(math.sin(d) + 0.4 * (1 - math.cos(d)) for d in (0.5, 0.3))
    for label, value in zip(
        ("Geometric disk", "Lean-certified projective", "Analytically certified quadratic"),
        entry_limits_ms(p1_star),
    ):
        print(f"{label:34s} {value:.2f} ms")


if __name__ == "__main__":
    main()
