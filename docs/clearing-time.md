# How long a fault one inverter survives

Step 2 of the plan to make this project a screening tool for faults near
grid-forming inverters. Step 1 settled the model, see
[limiter-model.md](limiter-model.md). The contract is issue 43.

## Result

One grid-forming inverter on a weak grid survives **every** balanced fault up
to the proved time, for every value inside the tolerances:

| Plant | Setpoint | Droop | Power filter | Reactance | Current limit | Proved in Lean | With the model margin | Simulated worst case |
|---|---|---|---|---|---|---|---|---|
| 1 | 0.8 | 1% | 30 Hz | 0.48 | 1.2 | 65 ms | 59 ms | 70.8 ms |
| 2 | 0.8 | 2% | 5 Hz | 0.48 | 1.2 | 37 ms | 33 ms | 43.2 ms |
| 3 | 0.7 | 1% | 5 Hz | 0.82 | 1.2 | 155 ms | 140 ms | 183.0 ms |

Tolerances: setpoint 5%, reactance 10%, current limit 5%. Droop and filter are
software settings and are taken as exact. The resistance is a tenth of the
reactance. Values are per unit at 60 Hz.

The proved times are 92%, 86% and 85% of the simulated worst case. The pass
mark was 80%.

**The number to use is the one with the margin.** The proof is about the
two-state model, and step 1 found that model up to 10% off, so the time is
divided by 1.10. A 5-cycle breaker (83 ms) is cleared by the screen for plant
3. For plants 1 and 2 it is not, and the case goes to detailed simulation.

## What is proved and what is simulated

Proved, by `plant1_survives_65ms`, `plant2_survives_37ms` and
`plant3_survives_155ms` in `ClearingTimePlants.lean`:

- The angle never slips a turn, returns to the operating angle, and the rate
  returns to zero.
- This holds for every value in the ranges, not at sampled points.
- The voltage left during the fault may be anything from 0 to 0.3 and may
  change during the fault, also in steps.
- The current limiter may be any rule that adds a resistance and a reactance,
  neither negative, so that the current equals the limit whenever it would
  exceed it. Added resistance, virtual reactance and mixtures are covered, so
  the limiter type need not be known.
- Motions that obey the model exist (`addedResistance_ride`,
  `addedReactance_ride` in `ClearingTimeExistence.lean`), for a fault that
  leaves no voltage.

Simulated, not proved:

- The worst case in the last column. It is one corner of the ranges with an
  added-resistance limiter.
- That the two-state model matches a real inverter. Step 1 checked this
  against two laboratory clearing times and a detailed simulation.

## Model

`delta` is the angle of the inverter's internal voltage (1 per unit) against
the grid voltage `V`, and `w` is its rate:

    d(delta)/dt = w,    tau dw/dt = -w + mp (Pset - P)

`P` is the power at the inverter terminal. The current is
`(exp(j delta) - V) / (r + j x)`, where `r + j x` is the grid impedance
`R + j X` plus whatever the limiter adds. Before and after the fault `V = 1`.

## The condition

Let `du` be an angle up to which the inverter delivers more than its setpoint
once the fault is gone. The fault is survived if, at clearing,

    (tau w)^2 < (du - delta)^2 + 2 tau mp A

where `A` is the area between the power and the setpoint from `delta` to `du`.
The area term alone is the equal-area criterion. The other term credits the
damping of the droop loop. With a fast filter it dominates and the condition
becomes `time < (du - operating angle) / (mp Pset)`, for a fault that leaves no
power. `FaultRide.resync` in `ClearingTime.lean` proves this for any continuous
power curve. No search for a Lyapunov function is needed.

Time formulas of this kind without the filter term are published, for example
in Lyu, Du, Mohiuddin and Cheng, IEEE Transactions on Power Systems 40(2),
2025 (abstract read) and arXiv 2603.01831 (preprint). In what was read, they
give one number at nominal settings.

## Another plant

    python scripts/clearing_time.py --setpoint 0.8 --droop 0.01 --filter-hz 30 \
        --reactance 0.48 --limit 1.2 --breaker-ms 83 --emit-lean MyPlant.lean

It prints the time with and without the margin and writes a Lean file that
`lake env lean MyPlant.lean` checks. By default R/X is anywhere from 0 to 0.1,
which costs time: plant 1 drops from 65 to 57 ms. If no certificate is found,
that does not show that the plant fails.

## How it is checked

- `check` in `ClearingTimeCheck.lean` is a computation in exact fractions, and
  `survives_of_check` proves that passing it implies the statement. The kernel
  runs it by `decide`.
- `scripts/clearing_time.py` repeats the same check with the Python standard
  library.
- `tests/test_clearing_time.py` holds the pass mark, alters certificates to see
  that they are refused, and simulates 4,000 random cases per plant. None is
  lost at the proved time. Some are lost 10% above the simulated worst case.

## Not covered

Unbalanced faults, a fault that shifts the grid angle, voltage left above 0.3,
grid voltage that recovers slowly after the fault, DC-side limits, voltage
control slower than the droop loop, limiters that act before the limit is
reached or that latch or have memory, frequency other than nominal, and more
than one inverter.
