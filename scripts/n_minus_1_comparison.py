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

    # Secants on the ellipse: every half difference |d/2| <= 17/20, and the angle midpoints are
    # m in [0.15, 0.85] (line 01), [-0.15, 0.55] (line 02), [-0.11, 0.71] (tie), so |m| <= 17/20
    # and 0.4 sin m >= -0.4 sin 0.15 > -3/50 on the ground edges. A bus-to-slack flow
    # g(d, d*) = kappa * d has kappa = sinc(d/2)(cos m + 0.4 sin m) in [3/8, 11/10]. The tie line has separate sine and loss secants,
    #   sin(d*+d) - sin d* = sigma * d,  G (cos d* - cos(d*+d)) = gamma * d,
    # with sigma = cos(m) sinc(d/2) in [sigma_lo, 1] and |gamma| <= G |m| <= 17/50, because
    # the flow from bus 1 is (sigma + gamma) d and the flow from bus 2 is (gamma - sigma) d.
    half_diff = F(17, 20)
    secant_lower = (1 - half_diff**2 / 6) * (1 - half_diff**2 / 2 - F(3, 50))
    if not (secant_lower > F(3, 8) and 1 + F(2, 5)**2 < F(11, 10)**2):
        raise ValueError("edge secant bound does not cover the model")
    sigma_lo = (1 - half_diff**2 / 6) * (1 - half_diff**2 / 2)
    gamma_max = F(2, 5) * half_diff

    # Q = [[1,-1/3],[-1/3,1]] is proportional to H^{-1}; decay of z^T Q z needs sym(Q K) > 0,
    # which is affine in the secants, so checking the box vertices suffices.
    Q = ((F(1), F(-1, 3)), (F(-1, 3), F(1)))
    minima = []
    n_vertices = 0
    for b01, b02, b12 in ((1, 1, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1)):
        dets = []
        for x, y, sg, gm in product(
            (F(3, 8), F(11, 10)) if b01 else (F(0),),
            (F(3, 8), F(11, 10)) if b02 else (F(0),),
            (sigma_lo, F(1)) if b12 else (F(0),),
            (-gamma_max, gamma_max) if b12 else (F(0),),
        ):
            K = ((b01 * x + b12 * (sg + gm), -b12 * (sg + gm)),
                 (b12 * (gm - sg), b02 * y + b12 * (sg - gm)))
            QK = [[sum(Q[i][k] * K[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
            a, b, c = QK[0][0], (QK[0][1] + QK[1][0]) / 2, QK[1][1]
            det = a * c - b * b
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
    print(f"{n} exact decay vertices; minimum determinants of sym(QK): {[float(m) for m in minima]}")
    p1_star = sum(math.sin(d) + 0.4 * (1 - math.cos(d)) for d in (0.5, 0.3))
    for label, value in zip(
        ("Geometric disk", "Lean-certified projective", "Analytically certified quadratic"),
        entry_limits_ms(p1_star),
    ):
        print(f"{label:34s} {value:.2f} ms")


if __name__ == "__main__":
    main()
