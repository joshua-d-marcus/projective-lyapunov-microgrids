"""Independent arithmetic for Case9CoupledBoundary.lean and two operating limits.
Run with Python 3.10+. The MATPOWER fixture is fixed by digest.
All decisions use Fraction. Display intervals round out to six places.
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def require(test, reason):
    if not test:
        raise ValueError(reason)


def pinned(name, digest):
    data = (ROOT / name).read_bytes()
    require(sha256(data).hexdigest() == digest, "Unexpected input revision: " + name)
    return data.decode()


case = pinned("examples/case9_radial.m", "f0e91c3213adcd5662d046dd500aa1337edff39c11d81aa92bec8c174cda94b2")


def matrix(name):
    raw = case.split("mpc." + name + " = [", 1)[1].split("];", 1)[0]
    return [list(map(Q, row.split())) for row in raw.split(";") if row.strip()]


base = Q(re.search(r"mpc\.baseMVA\s*=\s*([0-9.]+)", case)[1])
gen = {int(r[0]): r for r in matrix("gen")}
power = {int(r[0]): (gen[int(r[0])][1] - r[2]) / base for r in matrix("bus")}
lines = {(int(r[0]), int(r[1])): r for r in matrix("branch")}
# One-based bus IDs. Order and rational angles from Case9RadialAutoCert.lean:13–20,40–55.
edges = [(1, 2), (1, 6), (1, 7), (1, 8), (1, 9), (2, 3), (2, 4), (2, 5)]
u = list(map(Q, ["0.3012"] + ["0.0349"] * 4 + ["0.0694", "0.0522", "0.0522"]))
require(set(edges) == set(lines), "topology")
r, x = lines[1, 2][2:4]
require(all(row[2:4] == [r, x] for row in lines.values()), "impedances")
B, G = x / (x*x + r*r), r / (x*x + r*r)
g = G / B


# Degree-18 Taylor polynomials. All order-19 derivatives of sin and cos have magnitude <= 1.
def trig(a):
    terms = [a**k / factorial(k) for k in range(19)]
    s = sum((-1)**(k//2) * terms[k] for k in range(1, 19, 2))
    c = sum((-1)**(k//2) * terms[k] for k in range(0, 19, 2))
    return s, c, abs(a)**19 / factorial(19)


def flow(a):
    s, c, err = trig(a)
    return B*s + G*(1-c), (B+G)*err


def bounds(label, value, err):
    def show(n):
        return f"{'-' if n < 0 else ''}{abs(n)//10**6}.{abs(n)%10**6:06d}"
    lo, hi = (value-err)*10**6, (value+err)*10**6
    print(f"{label}  [{show(lo//1)}, {show(-((-hi)//1))}]")


def mismatch(angles):
    p = power.copy()
    err = dict.fromkeys(p, Q(0))
    for (parent, child), a in zip(edges, angles, strict=True):
        for i, angle in [(child, a), (parent, -a)]:
            v, e = flow(angle)
            p[i] -= v
            err[i] += e
    return p, err


def nodal(values):
    out = {1: Q(0)}
    for (parent, child), a in zip(edges, values, strict=True):
        out[child] = out[parent] + a
    return out


center = nodal(u)
p0, err0 = mismatch(u)
resid = max(abs(p0[i])+err0[i] for i in range(2, 10))
require(resid < Q("0.000207"), "center residual")
bounds("Max non-slack mismatch (p.u.)", max(abs(p0[i]) for i in range(2,10)), max(err0.values()))

# E = (1 - 2 e_0)/5 - sum(e_k^2). At E=0, dot E < 0 means exit.
z = list(map(Q, ["0.24", "0", "0", "0", "0", "0.08", "0.12", "0.16"]))
L = 1 - 2*z[0]
require(L > 0 and sum(t*t for t in z) == L/5, "exact boundary")
a = [t+v for t, v in zip(u, z)]
p, err = mismatch(a)
coef = [-2*t for t in z]
coef[0] -= Q(2, 5)
# Re-express dE in nodal velocities via dot e_k = dot theta_child - dot theta_parent.
w = dict.fromkeys(power, Q(0))
for (parent, child), k in zip(edges, coef):
    w[child] += k
    w[parent] -= k
w[1] = 0  # fixed slack
for gain in (1, 10):
    for rebalance in (False, True):
        factors = {i: w[i]*(gain if i == 2 else 1) for i in w}
        v = sum(factors[i]*(p[i] - (p0[i] if rebalance else 0)) for i in w)
        e = sum(abs(factors[i])*(err[i] + (err0[i] if rebalance else 0)) for i in w)
        require(v+e < -Q(1, 125) if gain == 10 else v-e > 0, "coupled boundary sign")
        if gain == 10 and not rebalance:
            require(-Q("0.133") < v-e and v+e < -Q("0.132"), "file rate interval")
        bounds(f"dE/dt, gain2={gain}, {'rebalanced' if rebalance else 'file injections'}", v, e)

# Independent subtraction for the diagonal ODE, using its own rounded G/B and B=1.
v = e = Q(0)
for k, t, b in zip(coef, a, u):
    s, c, et = trig(t)
    sb, cb, eb = trig(b)
    v += k * (sb-s + Q(272,777)*(c-cb))
    e += abs(k)*(1+Q(272,777))*(et+eb)
require(v-e > 0, "diagonal boundary sign")
bounds("dE/dt, emitted model", v, e)

# Positive cross-check. On each box, m*B <= flow' <= M*B in either direction.
# Use cos(a) >= cos(A), |sin(a)| <= sin(A) on |a|<=A<pi/2, and Cauchy-Schwarz.
M = Q("1.1")
require(1+g*g < M*M, "global upper slope")
radii = {i: Q("0.55") if i in (3,4,5) else Q("0.5") for i in power}
radii[1] = Q(0)
require(all(abs(t) < radii[i] for i,t in nodal(z).items() if i != 1), "witness in box")


def box(scale):
    width = {i: scale*h for i,h in radii.items()}
    margin = dict.fromkeys(power, Q(0))
    biggest = Q(0)
    for i,j in edges:
        A = abs(center[i]-center[j])+width[i]+width[j]
        biggest = max(biggest, A)
        require(A < Q("1.12"), "angle range")
        s,c,et = trig(A)
        m = (Q("0.8") if i == 1 else Q("0.9")) if scale < 1 else (Q("0.4") if i == 1 else Q("0.1"))
        require(c-et-g*(s+et) > m, "directed slope bound")
        for b,n in [(i,j),(j,i)]:
            gap = width[b]-width[n]
            margin[b] += B*gap*(m if gap >= 0 else M)
    remaining = min(margin[i]-abs(p0[i])-err0[i] for i in range(2,10))
    require(remaining > 0, "strict inward margin")
    print(f"Box scale {scale}: max angle {biggest}, all face margins > {remaining*10**7//1}/10000000 p.u.")
    return width


box(Q(1))
small = box(Q(1,500))
# Enclose slack injection at ANY equilibrium in the small box using the global slope.
slack = -p0[1]*base  # the case specifies zero slack generation and demand
unc = base*(err0[1]+B*M*sum(small[j] for i,j in edges if i == 1))
bounds("Required slack injection at equilibrium (MW)", slack, unc)
require(slack+unc < gen[1][9], "slack Pmin violation")

t = Q("0.1")
require((1-2*t)/5-t*t == Q("0.15"), "interior")
line, delta = flow(u[0]+t)
require((line-delta)*base > lines[1,2][5], "RATE_A violation")
bounds("Active power from 2 to 1 at e0=0.1 (MW)", line*base, delta*base)
print("Rational checks passed for this fixed model. Equipment checks are outside Lean.")
