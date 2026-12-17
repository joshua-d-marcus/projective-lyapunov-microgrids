# Projective Rational Lyapunov Envelopes for Droop-Controlled Microgrids

[![Lean 4 CI](https://github.com/joshua-d-marcus/projective-lyapunov-microgrids/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/joshua-d-marcus/projective-lyapunov-microgrids/actions/workflows/lean_action_ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.16.0-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

Machine-checked **Lean 4 / Mathlib4 (`v4.16.0`)** formalization of projective rational Lyapunov functions $V(x) = \frac{\Delta x^\top Q \Delta x}{1 - w^\top \Delta x}$ certifying regions of attraction (RoA) inside safe polytopes for droop-controlled and grid-forming (GFM) inverter models, accompanying the preprint [`paper/marcus_2026_projective_lyapunov_microgrids.pdf`](paper/marcus_2026_projective_lyapunov_microgrids.pdf) (LaTeX source in [`paper/`](paper/)).

All 22 Lean modules build with **zero `sorry`, zero `native_decide`**, and every audited theorem depends only on `[propext, Classical.choice, Quot.sound]`.

Repository: <https://github.com/joshua-d-marcus/projective-lyapunov-microgrids>

## Formalization Scope & Trust Boundary

**Inside the Lean 4 kernel**, for each benchmark certificate:
- Safety: $\Omega_c \subseteq \mathcal{S}$ via exact rational S-lemma witnesses, and positivity of the denominator $L$ on $\Omega_c$.
- $\Omega_c$ is exactly the sublevel set: `omega_iff_sublevel`, `omega2_iff_sublevel`, `omega3_iff_sublevel`, … prove $x \in \Omega_c \iff L(x) > 0 \wedge V(x) \le c$.
- Quotient-rule derivatives of $V$ tied to Mathlib `HasDerivAt`.
- Strict Lie-derivative decay $\nabla V \cdot f < 0$ on $\Omega_c \setminus \{x^*\}$ for the actual sine/cosine dynamics, via Taylor–Lagrange bounds near $x^*$ plus either a kernel-checked `Int` interval tree (`by decide`, 2D benchmarks 1–3) or an exact rational Putinar / chordal-sparse SOS identity (benchmarks 4–7 and extensions).
- **Trajectory theorems** (`TrajectoryStability.lean` and the `*_roa_theorem`s in the extension modules): for **any given** continuous $\varphi$ that satisfies the ODE (`HasDerivAt`) for $t \ge 0$ with $\varphi(0) \in \Omega_c$, Lean proves $\varphi(t) \in \Omega_c \subseteq \mathcal{S}$ for all $t \ge 0$ and $\varphi(t) \to x^*$.

**Outside Lean 4:**
- Existence and uniqueness of ODE solutions. The trajectory theorems take a solution as a hypothesis; they do not construct one. For the hybrid current-limited model (Benchmark 6), Lean checks convex-hull decay and a trajectory theorem with an admissible selector and two-sided component derivatives at every nonnegative time. Ordinary absolutely continuous Filippov paths need not meet that hypothesis at a switch. The paper gives a separate analytical almost-everywhere argument; the exported Lean theorem states invariance and convergence, not a rate.
- All areas, volumes and percentages of $\mathcal{S}$, the quadratic-ceiling values, the "true RoA" figures (RK4 simulation on a grid), critical clearing times, and CBF latency figures. These come from Python scripts or from the paper, not from Lean.
- The degree-4 SOS comparison baselines in the paper. The "globally optimized" degree-4 baseline is a multi-seed differential-evolution search, so it is a heuristic best found, not a certified optimum. The script that produced it is not in this repository.
- The general-dimension quadratic ceiling (paper Theorem 3.1 / Corollary 3.2). Lean formalizes only the benchmark-specific symmetrized-box inclusions (`symmetrized_obstruction`, `symmetrized_obstruction_2nd`).
- `RobustParameterCert.lean` proves a general convex-hull decay lemma and that four vertex polynomial certificates are nonnegative on $\Omega_{\mathrm{rob}}$. The link from those vertex polynomials to the sine dynamics at each vertex parameter is not stated in that module, and it has no trajectory theorem.
- `ProjectiveCBF.lean` proves generic facts about the closed-form half-space projection (feasibility, minimum norm) and a scalar barrier invariance lemma. It is not instantiated on a specific microgrid model in Lean.

## Benchmarks & Modules

Areas, ratios and percentages below are computed outside Lean (see the paper and scripts).

| Benchmark / module | Dim | Model | Certified region (outside-Lean area, % of $\mathcal{S}$) | Ratio to quadratic ceiling | Lean decay method | Lean trajectory theorem |
|---|---:|---|---|---|---|---|
| Bench. 1 `ProjectiveCertificate.lean` | 2 | 3-bus lossless first-order droop ring | 2.6948 (62.38%) | 5.72× | S-lemma + 342-leaf interval tree | `benchmark1_roa_theorem` |
| Bench. 2 `SecondOrderCertificate.lean` | 2 | 2-bus second-order GFM ($\ell_\infty$ invariance fails) | 2.4615 (42.73%) | 2.18× | S-lemma + 3,675-leaf interval tree | `benchmark2_roa_theorem` |
| Bench. 3 `LossyRingCertificate.lean` | 2 | 3-bus lossy ring, $R/X = 0.4$ | 3.3245 (76.95%) | 7.05× | S-lemma + 831-leaf interval tree | `benchmark3_roa_theorem` |
| Bench. 4 `FiveBusLossySOS.lean` | 4 | 5-bus lossy heterogeneous ring | 1.4437 (7.26%) | 1.72× | degree-6 Putinar SOS | `benchmark4_roa_theorem` |
| Bench. 5 `ThreeMachineLossySOS.lean` | 4 | Kron-reduced 3-machine lossy second-order | 2.3336 (9.38%) | 2.19× | degree-6 Putinar SOS | `benchmark5_roa_theorem` |
| Bench. 6 `HybridCurrentLimitGFM.lean` | 2 | current-limited GFM, $u_{\mathrm{sat}} = 1.0$ (Filippov) | 3.1758 (55.13%) | 2.11× | two-mode Putinar SOS | `benchmark6_hybrid_roa_theorem` |
| Bench. 7 `NineBusSparseSOS.lean` | 8 | 9-bus lossy radial network | 1.0932 (0.0993%) | 1.26× | chordal-sparse SOS | `benchmark7_9bus_roa_theorem` |
| Ext. `CoupledPQVfCert.lean` | 3 | coupled P–Q–V–f GFM, $\lvert V-1\rvert \le 0.1$ | 0.1573 (13.65%) | see paper | degree-6 Putinar SOS | `coupled_pqvf_roa_theorem` |
| Ext. `NMinus1ContingencyCert.lean` | 2 | one envelope for intact + three line-outage modes | 0.8958 (20.74%) | n/a (a centred quadratic certified analytically does slightly better: 103.85 vs 98.09 ms generation-trip entry limit) | four-mode degree-6 SOS | `n_minus_1_simultaneous_roa_theorem` |
| Ext. `RobustParameterCert.lean` | 2 | ±10% damping × ±5% susceptance box | — | — | vertex polynomial certificates (see trust boundary) | none |
| Ext. `ProjectiveCBF.lean` | — | closed-form CBF projection | — | — | generic lemmas (see trust boundary) | none |

Supporting modules: `Spec.lean`, `SinBounds.lean`, `CosBounds.lean`, `CertTree.lean`, `CertTree2ndOrder.lean`, `CertTreeLossy.lean`, `SOSReflect.lean`, `SparseSOSReflect.lean`, `FiveBusSOSData.lean`, `ThreeMachineSOSData.lean`, `TrajectoryStability.lean`.

## Reproducing the Verification

```bash
# Full Lean 4 kernel verification (toolchain pinned in lean-toolchain)
lake exe cache get
lake build

# Independent Python stdlib verifiers and deterministic tree generators (Benchmarks 1-2)
python3 scripts/certify_lyapunov.py --emit-lean CertTree.lean
python3 scripts/certify_second_order.py --emit-lean CertTree2ndOrder.lean
```

The remaining scripts need `numpy` and `scipy`; `projective_verify.py` also needs `cvxpy` for its SOS step.

```bash
# Generic verifier: S-lemma check, sampling-based falsification, Putinar SOS, optional Lean emitter
python3 scripts/projective_verify.py examples/gfm_lossy_valid.json --emit-lean /tmp/MyCert.lean
python3 scripts/projective_verify.py examples/gfm_invalid_counterexample.json   # S-lemma counterexample
python3 scripts/projective_verify.py examples/gfm_invalid_lie.json              # Lie-derivative counterexample

# MATPOWER import + chordal-sparse SOS + Lean emitter
python3 scripts/projective_verify.py --matpower examples/case9_radial.m --emit-lean /tmp/Case9RadialAutoCert.lean

# Simulation benchmarks (outside Lean): CCT tables, CBF filter, N-1 contingency
python3 scripts/engineering_payoff.py
python3 scripts/projective_cbf_sim.py   # latency figures are machine-dependent
python3 scripts/n_minus_1_cct.py
python3 scripts/n_minus_1_comparison.py  # analytic same-mode generation-trip comparison
```

A falsification pass that finds no counterexample is not a proof; only the emitted Lean file, once it compiles, is a check.

## License

Released under the [MIT License](LICENSE).
