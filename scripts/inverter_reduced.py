"""Two-state model of one droop-controlled grid-forming inverter on a grid, with a current limiter.

    d(delta)/dt = w,   tau dw/dt = -w + mp (Pref - P(delta))

delta is the angle of the internal voltage E against the grid voltage Vg, w its rate in rad/s, mp the droop
gain in rad/s per unit power and tau the power-filter time constant. A swing law J dw/dt = Pref - P - D w is the
same model with mp = w0/D and tau = J/D.

The limiter adds a series impedance lam exp(j phi) between E and the grid. The angle phi is the property that
separates limiter designs:
    phi = 0            added resistance: PI voltage control, circular limit on the current reference
    phi = atan(X/R)    virtual impedance with that X/R ratio
A hard limiter picks lam so that |I| = Imax. A threshold limiter uses lam = slope (|I| - Ith).
Equations: arXiv 2611.15466, eqs. (5) to (8). Per unit throughout.
"""
import numpy as np


class ReducedInverter:
    def __init__(self, Zgrid, Pref, mp, tau, Imax=None, phi=0.0, Zvirtual=0j, Ith=None, slope=None, E=1.0):
        self.Zgrid, self.Pref, self.mp, self.tau = complex(Zgrid), Pref, mp, tau
        self.Imax, self.phi, self.Ztotal, self.Ith, self.slope, self.E = Imax, phi, complex(Zgrid) + Zvirtual, Ith, slope, E
        self._tables = {}

    def current(self, delta, Vg):
        dV = self.E * np.exp(1j * np.asarray(delta, float)) - Vg
        size, u = np.abs(dV), np.exp(1j * self.phi)
        free = size / abs(self.Ztotal)
        if self.Imax is not None:
            a = (self.Ztotal * np.conj(u)).real
            root = np.sqrt(np.maximum(a * a + (size / self.Imax) ** 2 - abs(self.Ztotal) ** 2, 0))
            lam = np.where(free > self.Imax, np.maximum(root - a, 0), 0)
        elif self.Ith is not None:
            low, high = np.full_like(free, self.Ith), np.maximum(free, self.Ith)
            for _ in range(60):
                mid = (low + high) / 2
                below = np.abs(self.Ztotal + self.slope * (mid - self.Ith) * u) * mid < size
                low, high = np.where(below, mid, low), np.where(below, high, mid)
            lam = np.where(free > self.Ith, self.slope * (low - self.Ith), 0)
        else:
            lam = 0
        return dV / (self.Ztotal + lam * u)

    def power(self, delta, Vg):
        """Power delivered at the inverter side of the grid impedance."""
        i = self.current(delta, Vg)
        return ((Vg + i * self.Zgrid) * np.conj(i)).real

    def equilibria(self, Vg=1.0):
        """Stable operating angle and the angle beyond which the inverter slips."""
        g = np.linspace(-0.3, 3.1, 60001)
        p = self.power(g, Vg) - self.Pref
        up = np.where((p[:-1] < 0) & (p[1:] >= 0))[0]
        if not len(up):
            raise ValueError("no operating point at this dispatch")
        down = np.where((p[:-1] > 0) & (p[1:] <= 0) & (g[1:] > g[up[0]]))[0]
        return g[up[0]], g[down[0]] if len(down) else np.nan

    def _advance(self, d, w, Vg, T, h, keep=False):
        if Vg not in self._tables:
            g = np.linspace(-np.pi, np.pi, 20001)
            self._tables[Vg] = g, self.power(g, Vg)
        g, p = self._tables[Vg]

        def rate(d, w):
            return w, (-w + self.mp * (self.Pref - np.interp((d + np.pi) % (2 * np.pi) - np.pi, g, p))) / self.tau

        path = [(d, w)]
        for _ in range(int(round(T / h))):
            a, b = rate(d, w)
            a2, b2 = rate(d + h / 2 * a, w + h / 2 * b)
            a3, b3 = rate(d + h / 2 * a2, w + h / 2 * b2)
            a4, b4 = rate(d + h * a3, w + h * b3)
            d, w = d + h / 6 * (a + 2 * a2 + 2 * a3 + a4), w + h / 6 * (b + 2 * b2 + 2 * b3 + b4)
            if keep:
                path.append((d, w))
        return np.array(path) if keep else (d, w)

    def recovers(self, d, w, T=3.0):
        """True where the start (d, w) returns to the operating point without slipping a turn."""
        end, _ = self._advance(np.asarray(d, float), np.asarray(w, float), 1.0, T, min(1e-3, self.tau / 5))
        return np.abs(end - self.equilibria()[0]) < 0.03

    def clearing_time(self, Vfault, T=0.6, h=2e-4):
        """Longest fault (s) after which the inverter resynchronises; inf if every fault up to T does."""
        path = self._advance(self.equilibria()[0], 0.0, Vfault, T, h, keep=True)
        good = self.recovers(path[:, 0], path[:, 1])
        return np.inf if good.all() else (np.argmin(good) - 1) * h

    def grid_jump(self, forward):
        """Largest sudden change of the grid angle survived (deg). Forward: the grid angle increases."""
        step = np.arange(0, 180, 0.5)
        good = self.recovers(self.equilibria()[0] + (-1 if forward else 1) * np.radians(step), 0 * step)
        return np.inf if good.all() else step[np.argmin(good) - 1]
