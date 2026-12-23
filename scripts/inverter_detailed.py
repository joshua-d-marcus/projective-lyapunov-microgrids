"""Averaged simulation of one grid-forming inverter with its filter, inner controls and current limiter.

States (complex, per unit, frame turning at nominal frequency): inverter current, capacitor voltage, grid current,
voltage-control and current-control integrators, filtered P and Q, droop angle, damping filter. Controls:
  P droop with a low-pass filter, optional Q-V droop, PI current control;
  "pi":      PI voltage control with back-calculation anti-windup, optional grid-current feedforward;
  "virtual": the current reference is that of a virtual impedance (R + jX) between E and the capacitor.
In both, the current reference is cut to Imax with its angle kept. No PWM, dead time, DC side or unbalanced faults.

Uses numba when installed. Without it the same code runs, about a hundred times slower.
"""
import numpy as np

try:
    from numba import njit
except ImportError:
    def njit(f):
        return f

FIELDS = ("w0 Lf Rf C Lg Rg wp mp mq Pref Qref E kvp kvi kcp kci Imax ff wq Xv Rv Gd").split()


@njit
def rate(x, p, vg):
    w0, Lf, Rf, C, Lg, Rg, wp, mp, mq, Pref, Qref, E, kvp, kvi, kcp, kci, Imax, ff, wq, Xv, Rv, Gd = p
    i, v, ig, xv, xc, xf = x[0], x[1], x[2], x[3], x[4], x[8]
    turn = np.exp(-1j * x[7].real)
    vd, idq, gd, s = v * turn, i * turn, ig * turn, v * np.conj(ig)
    err = E + mq * (Qref - x[6].real) - vd
    ref = xv + 1j * C * vd if Xv > 0 else kvp * err + xv + ff * gd + 1j * C * vd
    size = abs(ref)
    sat = ref if size <= Imax else ref * (Imax / size)
    e = sat - Gd * (vd - xf) - idq
    out = np.empty(9, np.complex128)
    out[0] = w0 / Lf * ((kcp * e + xc + vd + 1j * Lf * idq) / turn - v - (Rf + 1j * Lf) * i)
    out[1] = w0 / C * (i - ig - 1j * C * v)
    out[2] = w0 / Lg * (v - vg - (Rg + 1j * Lg) * ig)
    out[3] = w0 / Xv * (err - complex(Rv, Xv) * xv) if Xv > 0 else kvi * (err + (sat - ref) / kvp)
    out[4] = kci * e
    out[5] = wp * (s.real - x[5])
    out[6] = wq * (s.imag - x[6])
    out[7] = mp * (Pref - x[5].real)
    out[8] = 1200 * (vd - xf)
    return out


@njit
def march(x, p, vg, T, h):
    for _ in range(int(round(T / h))):
        a = rate(x, p, vg)
        b = rate(x + h / 2 * a, p, vg)
        c = rate(x + h / 2 * b, p, vg)
        d = rate(x + h * c, p, vg)
        x = x + h / 6 * (a + 2 * b + 2 * c + d)
        if not abs(x[7].real) < 7:              # slipped a turn, or not a number
            break
    return x


class DetailedInverter:
    """mp in rad/s per unit power. kci defaults to pole cancellation. Rv/Xv set the virtual impedance.

    E is the voltage at the operating point; with fixed_setpoint it is the no-load Q-V droop setpoint instead.
    """

    def __init__(self, h=5e-6, fixed_setpoint=False, **k):
        k = dict(dict(Rf=0.005, mq=0.0, Qref=0.0, E=1.0, kvp=0.3, kvi=600.0, ff=1.0, Xv=0.0, Rv=0.0, Gd=0.0, wcc=2 * np.pi * 1000), **k)
        wcc = k.pop("wcc")
        k.setdefault("kcp", wcc * k["Lf"] / k["w0"])
        k.setdefault("kci", wcc * k["Rf"])
        k.setdefault("wq", k["wp"])
        self.h, Z, Zv = h, complex(k["Rg"], k["Lg"]), complex(k["Rv"], k["Xv"])

        def terminal(d):
            return 1 + (k["E"] * np.exp(1j * d) - 1) * Z / (Z + Zv)

        low, high = -0.2, np.pi / 2
        for _ in range(60):
            d = (low + high) / 2
            v = terminal(d)
            low, high = (d, high) if (v * np.conj((v - 1) / Z)).real < k["Pref"] else (low, d)
        v = terminal(low)
        ig, turn = (v - 1) / Z, np.exp(-1j * low)
        i = ig + 1j * k["C"] * v
        xv = ig * turn if k["Xv"] > 0 else (i - k["ff"] * ig - 1j * k["C"] * v) * turn
        q = (v * np.conj(ig)).imag
        if not fixed_setpoint:
            k["E"] += k["mq"] * (q - k["Qref"])
        self.p = np.array([float(k[f]) for f in FIELDS])
        start = np.array([i, v, ig, xv, k["Rf"] * i * turn, k["Pref"], q, low, v * turn], np.complex128)
        self.start = march(start, self.p, 1.0, 1.5, h)
        self.delta0 = self.start[7].real
        self.steady = abs(self.delta0) < 2 and abs(march(self.start, self.p, 1.0, 0.2, h)[7] - self.start[7]) < 1e-4

    def survives_fault(self, Vfault, T):
        end = march(march(self.start, self.p, Vfault, T, self.h), self.p, 1.0, 2.5, self.h)
        return abs(end[7].real - self.delta0) < 0.03

    def survives_grid_jump(self, angle):
        end = march(self.start, self.p, np.exp(1j * angle), 2.5, self.h)
        return abs(end[7].real - self.delta0 - angle) < 0.03

    @staticmethod
    def _critical(ok, low, high, tol):
        if not ok(low):
            return 0.0
        if ok(high):
            return np.inf
        while high - low > tol:
            mid = (low + high) / 2
            low, high = (mid, high) if ok(mid) else (low, mid)
        return low

    def clearing_time(self, Vfault, T=0.6, tol=5e-4):
        """Bisection, so it assumes that a longer fault is never easier to survive."""
        return self._critical(lambda t: self.survives_fault(Vfault, t), 1e-3, T, tol) if self.steady else np.nan

    def grid_jump(self, forward, tol=2e-3):
        sign = 1 if forward else -1
        return np.degrees(self._critical(lambda a: self.survives_grid_jump(sign * a), 1e-3, 2.8, tol)) if self.steady else np.nan
