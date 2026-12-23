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
| A two-state inverter model gives fault clearing times within 4% of two laboratory measurements, and at most 1.3% above a detailed simulation on three weak-grid plants | scripts/limiter_model_check.py, tests/test_limiter_model.py and results/limiter_model/, explained in [docs/limiter-model.md](docs/limiter-model.md) | Numerical evidence only. Needs a known limiter type and grid-current feedforward or a virtual impedance. Forward grid-angle jumps and one strong-grid case are not matched. No Lean theorem uses this model. |

## Coupled feeder transfer test

For the [coupled field](open_problems.md) with bus 1 fixed, D₂ = 1/10
and D₃ through D₉ equal to one, `witness_boundary`
and `boundaryRate_neg` in Case9CoupledBoundary.lean give E = 0 at
e = (6, 0, 0, 0, 0, 2, 3, 4)/25 and a
directional derivative below −1/125. The conditional theorems
`coupled_boundary_derivative` and `immediate_exit` require a supplied
path with the specified instantaneous velocities. The separate theorem
`exists_exiting_solution` uses local Picard–Lindelöf existence at this
witness to exhibit a coupled solution that immediately leaves. This
precludes invariance of this envelope for this field. It does not
establish instability or failure for every damping choice.
The separate numerical bounds for generator and line limits come from
scripts/check_case9_boundary.py and the argument in open_problems.md.
They are outside the kernel.
