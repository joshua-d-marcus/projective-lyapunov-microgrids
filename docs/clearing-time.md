# How long a fault one inverter survives: what is to be proved

Step 2 of the plan to make this project a screening tool for faults near
grid-forming inverters. Step 1 settled the model, see
[limiter-model.md](limiter-model.md).

## The question

An engineer has one grid-forming inverter on a weak grid. The setpoint, the
grid impedance and the current limit are known only within a tolerance. How
long can a deep voltage sag last before the inverter may lose synchronism?
The answer is one number in milliseconds that holds for every combination of
values inside the tolerances.

## Model

The two-state model of step 1. `delta` is the angle of the inverter's
internal voltage (1 per unit) against the grid voltage `V`, and `w` is its rate:

    d(delta)/dt = w,    tau dw/dt = -w + mp (Pset - P)

`P` is the power at the inverter terminal. The current is
`(exp(j delta) - V) / (r + j x)`, where `r + j x` is the grid impedance
`R + j X` plus whatever the current limiter adds.

The limiter is any rule that adds a resistance and a reactance, neither
negative, so that the current equals the limit when it would otherwise exceed
it, and adds nothing when it would not. Added resistance, added reactance and
any mixture are covered, so the limiter type need not be known.

Before the fault the inverter is at its operating angle and `V = 1`. During
the fault `V` is any function of time between 0 and 0.3. After it `V = 1`.

## Statement to prove in Lean

For each plant below, for every setpoint within 5%, reactance within 10%,
current limit within 5%, every limiter as above and every fault no longer
than the stated time: the angle never slips a turn and returns to the
operating angle, and the rate returns to zero. Droop and filter are software
settings and are taken as exact. The resistance is a tenth of the reactance.

| Plant | Setpoint | Droop | Power filter | Reactance | Current limit | Simulated worst case |
|---|---|---|---|---|---|---|
| 1 | 0.8 | 1% | 30 Hz | 0.48 | 1.2 | 70.8 ms |
| 2 | 0.8 | 2% | 5 Hz | 0.48 | 1.2 | 43.2 ms |
| 3 | 0.7 | 1% | 5 Hz | 0.82 | 1.2 | 183.0 ms |

## The check that decides it

- The proven time is at least 80% of the simulated worst case on all three
  plants: 57, 35 and 147 ms.
- The theorem is about the circuit and the differential equation above, not
  about a table of sampled points.
- `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.
- `tests/test_clearing_time.py` recomputes the certificate with the Python
  standard library, simulates random cases inside the tolerances at the proven
  time, and finds lost cases above the simulated worst case.

What the outcomes would mean:

- **Positive:** all three times are proved. The method then becomes the core
  of the tool.
- **Negative:** a simulated case inside the tolerances loses synchronism
  within the stated time, or fewer than three plants reach 80%.
- **Redundant:** the result follows from a theorem already here. It does not.
  `RobustBoxSineCert.lean` has parameter ranges but no current limiter and a
  fixed operating point, and `HybridCurrentLimitGFM.lean` has a power curve
  that jumps at the limit and no parameter ranges.

## Not covered

Unbalanced faults, a fault that shifts the grid angle, DC-side limits,
voltage control slower than the droop loop, limiters that act before the limit
is reached, and more than one inverter. A proven time is still a statement
about the two-state model, so it is divided by 1.10 before use, as step 1
requires.
