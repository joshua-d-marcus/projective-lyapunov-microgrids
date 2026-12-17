# Microgrid claims and evidence

This is the scope index for the [benchmark table](README.md#benchmarks--modules).
The table records module and theorem names for individual instances.

## Network import policy

`scripts/projective_verify.py` and `scripts/network_import.py` refuse coupled
certification. The explicit decoupled option reproduces the normalized
branch model. See `tests/test_feeder_import.py` for the rejection and emission
checks. This path performs no operational feasibility certification.

## Result index

| Claim | Evidence | Scope |
|---|---|---|
| Forward invariance and convergence for the specified smooth benchmark fields | `benchmark1_roa_theorem` through `benchmark5_roa_theorem` in TrajectoryStability.lean, `benchmark7_9bus_roa_theorem` in NineBusSparseSOS.lean, existence statements in SolutionExistence.lean | Each result concerns its stated ODE, initial region and hypotheses. |
| Decay for admissible switching selectors and conditional trajectory stability | `vdotFilippov_le_neg_decay`, `benchmark6_hybrid_roa_theorem` in HybridCurrentLimitGFM.lean | The trajectory theorem assumes derivatives everywhere on nonnegative time. |
| Normalized, decoupled branch dynamics for the generated case | `f_net`, `auto_net_roa_theorem` and `auto_net_solution_exists` in Case9RadialAutoCert.lean | Shared-bus dynamics and operating limits are outside the generated proof. |
| Geometry, robustness, contingency and controller results | QuadraticCeiling.lean, RobustBoxSineCert.lean, NMinus1ContingencyCert.lean, NMinus1ProjectiveFamily.lean, CoupledPQVfCert.lean and ProjectiveCBFInverter.lean, as scoped in the [README](README.md#formalization-scope--trust-boundary) | Each statement retains its model and trajectory hypotheses. |
| Numerical comparisons in the preprint | scripts/paper_numbers.py and results/reproduce/paper_numbers.csv | Numerical evidence only. Some rows have no generator. A search that fails to find a violation cannot establish nonexistence. |

The [feeder contract](open_problems.md) describes work to verify. A contract is not a theorem.
