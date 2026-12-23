# Which inverter model a clearing-time proof may use

Step 1 of the plan to make this project a screening tool for faults near
grid-forming inverters. A proof about the wrong model has no use, so the
model is checked before any new Lean work. Everything here is numerical.

## What had to be shown

At least three published laboratory or detailed-simulation results are
reproduced within a stated margin, and the margin is then taken off every
answer. If that fails, no proof is started.

## Result

The two-state model in `scripts/inverter_reduced.py` is usable for fault
clearing times, divided by 1.10, under these conditions:

1. The limiter type is known. It enters as one angle: 0 for PI voltage
   control with a circular limit on the current reference, and
   atan(X/R) for a virtual impedance. For plant 1 below the two types give
   106 ms and 368 ms.
2. The voltage control uses grid-current feedforward, or a virtual
   impedance sets the current reference.
3. The fault is balanced, the DC side is stiff, and dispatch is constant.

It is not usable yet for sudden forward jumps of the grid angle, and it was
not confirmed on very strong grids.

## Against published results

`python scripts/limiter_model_check.py` writes `results/limiter_model/`.
"Detailed" is `scripts/inverter_detailed.py`: filter, voltage control,
current control and limiter, averaged over the switching period.

| Published result | Published | Two-state | Detailed |
|---|---|---|---|
| Laboratory, circular limit, clearing time | 80 ms | 83.2 | 80.0 |
| Laboratory, virtual impedance, clearing time | 136 ms | 140.8 | 130.3 |
| Laboratory, virtual impedance, grid angle back | 74 to 76° | 79.5 | 74.3 |
| Laboratory, virtual impedance, grid angle forward | 44 to 60° | 70.5 | 67.5 |
| Laboratory, threshold impedance, clearing time | 110 ms | 70.2 or 115.2 | not run |
| UT Austin simulation, strong grid, clearing time | 35.5 ms | 10.0 | 23.4 |
| UT Austin simulation, strong grid, grid angle back | 4.14° | 1.0 | 2.8 |

The first three meet the criterion. The rest do not:

- **Forward jump.** Both models survive an angle at which the laboratory
  inverter slipped. The cause is not known.
- **Threshold impedance.** The paper prints a gain of 1.5 without units.
  Read as resistance per unit current it gives 70.2 ms, read as impedance
  per unit current 115.2 ms. The second reading was chosen after seeing the
  measurement, so it does not count as a match.
- **Strong grid (short-circuit ratio about 28).** With the printed settings
  neither model matches. Raising the current limit by 10% brings the
  detailed model to 36.2 ms and 3.97°. That is one fitted value against two
  results. The two-state model stays low there, which is the safe side.

A third source, OSTI 2447899, reports the angle at which a circular limiter
releases. The formula used here gives values 5 to 13% above its
electromagnetic-transient results.

## Against the detailed simulation on weak-grid plants

| Plant | Dispatch | Droop | Power filter | Short-circuit ratio |
|---|---|---|---|---|
| 1 | 0.8 | 1% | 30 Hz | 3 |
| 2 | 0.8 | 2% | 5 Hz | 3 |
| 3 | 0.7 | 1% | 5 Hz | 1.5 |

Each has 0.15 per unit of transformer reactance. With feedforward, the
two-state time is between 5% below and 1.3% above the detailed one, over
changes of tuning, limiter type, limit, residual voltage and Q-V droop.
Without feedforward and with slow voltage control it can be far too high:
83 ms against 48 to 54 ms on the laboratory inverter, and on plants 1 and 2
the slowest tuning loses synchronism after a 1 ms fault.

## Readings of the laboratory paper (arXiv 2611.15466, preprint)

- Table C1 lists "voltage sag depth 0.1". It is read as the voltage left
  during the fault. A sag that removes only 0.1 would not limit the current.
- J = 3 s and D = 15 per unit give a power-filter time constant of 0.2 s and
  a droop gain of w0/15.
- Voltage-control gains are not printed. Tunings with feedforward give 77.9
  to 80.3 ms.
- A positive jump is taken as the grid angle moving forward, as in its
  definition delta = theta_inverter - theta_grid.
- Active damping of the filter resonance is added to the virtual-impedance
  run, which is unstable without it. The paper does not describe any.

## Limits

One inverter only. No switching, dead time, DC-side dynamics, unbalanced
faults or manufacturer protection. Clearing times come from bisection on
simulations, not proofs. Two results within 10% do not show that a third
inverter would be. The margin has to be checked again for each new design.
