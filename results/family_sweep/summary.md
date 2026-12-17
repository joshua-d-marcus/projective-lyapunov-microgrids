# Certificate-family sweep for the generation-trip entry limit (issue #17)

Produced by `scripts/certificate_family_sweep.py` (command:
`python3 scripts/certificate_family_sweep.py --procs 4`, wall time 430 s on
4 processes; per-point data in `sweep.csv`, log in `run.log`, baseline check
in `baseline.txt`). Fast checks: `python3 -m unittest tests.test_family_sweep -v`.

## What is compared

The entry limit is the quantity behind the 103.85 ms and 98.09 ms numbers in
`scripts/n_minus_1_comparison.py`: the fault-on trajectory starts at the
equilibrium and the entry limit is the first time it leaves the certified
sublevel set (1 model time unit = 100 ms). It is not a critical clearing time
of the post-fault system. The area of the set is recorded as a second metric:
each family is optimised once for entry limit and once for area.

Models:

- `n1`: the 3-bus lossy ring of `NMinus1ContingencyCert.lean` (first order,
  one certificate for all four post-fault modes). Varied: equilibrium scale
  `lam` (u* = lam (0.5, 0.2)), line conductance `G` (B = 1), safe half-width
  `gmax`, tie-line limit `tmax`, damping `D`. This model has no inertia. `D`
  only rescales time, so both entry limits scale exactly with `D`.
  The tie line uses directed flows g(d, d*) from bus 1 and g(-d, -d*) from
  bus 2, so its loss term has the same sign at both ends. An earlier run used
  -g(d, d*) at bus 2, which cancelled the losses; this table is the rerun on
  the corrected model, with separate sine and loss secants on the tie.
- `sm2`: the second-order single-machine model of `certify_second_order.py`
  (Benchmark 2) with an optional loss term G (1 - cos d) and the
  generation-trip fault of `engineering_payoff.py` (M w' = -D w - P*).
  Varied: inertia `M`, damping `D`, equilibrium angle `d*`, `G`, and the safe
  box half-widths (angle, frequency). Inertia and damping are swept on this
  model.

Certificate families and evidence:

- `quad_sec`: centred quadratic certified by the secant-polytope LMI used for
  the 103.85 ms comparator, with slope ranges taken from dense sampling over
  the safe region instead of the paper's hand bounds (SDP, cvxpy/CLARABEL).
- `quad_grid`: centred quadratic, decay checked on a polar grid of the set
  plus local maximisation of the derivative (falsification standard of
  `projective_verify.py`).
- `proj_grid`: projective V = z'Qz / (1 - w'z) <= c, same grid standard. Its
  search is seeded with the best quadratic, so it cannot fall below
  `quad_grid` under this standard.
- `repo proj`: the repository's Lean-certified projective shape, at the
  largest level (not above the Lean level) that passes the grid check at that
  sweep point; 0 means its linearisation already fails there.

Every `quad_grid` and `proj_grid` certificate in the table was also
re-checked by integrating each mode from 32 boundary points (V never exceeds
c, the state stays in the safe region); all passed (`*_simcheck` columns).

**These are numerical certificates. None of the optimizer outputs is
Lean-checked.** The separate fixed witness in the next section is not an
optimizer output. The grid check is weaker than the Putinar SOS proofs in the
Lean modules. A failed or weak optimisation for one family is not evidence
that no better certificate of that family exists: the projective search is a
local Nelder-Mead search, and its values are lower bounds on what the family
can certify under this standard (see "Optimiser variance" below).

## Baseline reproduction

The generic code here reproduces both repository numbers on the baseline:
98.0913 ms for the Lean-certified projective set and 103.8453 ms for the
paper's analytic quadratic, identical to `n_minus_1_comparison.py` to
machine precision. The model vector field matches
`n_minus_1_cct.postfault_ode` in all four modes. Both repository
certificates pass the grid check, and the paper quadratic also passes the
sampled secant LMI (ground slopes in [0.63, 1.08], inside the paper's
[3/8, 11/10]; tie sine slope in [0.71, 0.99] and tie loss slope in
[-0.16, 0.26], inside the paper's [0.56, 1] and [-0.34, 0.34]).

## Kernel-checked baseline family separation

| Baseline comparison | Entry limit (ms) | Evidence |
|---|---:|---|
| Original projective instance | 98.09 | `NMinus1ContingencyCert.lean` |
| Centered quadratic instance | 103.85 | analytic certificate in the paper (numerical secant check) |
| All safe centrally symmetric sets, so every equilibrium-centered quadratic sublevel | < 103.95 | Lean reflection bound (`centered_ceiling`) |
| Fixed projective witness | 131.71 (rounded) | Lean: entry through 131.708 ms, outside at 131.710 ms |
| Optimized projective candidate | 252.44 | grid check and sampled simulations only |

The fixed witness is `V = (x² + y²) / (1 - (160/231) x)` at level
`17787/32000`. Its sublevel set is the disk of radius `77/100` centered at
`(-77/400, 0)`. `NMinus1ProjectiveFamily.lean` proves, for the corrected
directed-flow model of `NMinus1ContingencyCert.lean` in each of the four
fixed post-fault modes (same instantaneous-redispatch assumption): the disk
lies in the safe region, `V` decays strictly on it, the disk is forward
invariant, and trajectories in it converge to the equilibrium
(`four_mode_recovery`, assuming a differentiable solution is given). The
decay proofs (`phi_fam_mode*_neg`) are generated by
`python3 scripts/n_minus_1_cert.py --target family --write NMinus1ProjectiveFamily.lean`
(Taylor envelopes of the trigonometric terms plus exact Putinar SOS
certificates; SDP margins 1.17, 0.80, 0.35, 0.43). `strict_family_separation`
proves that the modeled clearing state at 131.708 ms is in the disk and in no
safe centrally symmetric set. This separates equilibrium-centered sets,
**not** shifted quadratic sets. The fault ray, the trip power and the
entry limits are model quantities in normalized units (one time unit =
100 ms); none of them is an operational clearing time, and the result is for
the baseline parameters only.

An earlier draft of this witness (pull request 21) was proved for the old
tie model, whose bus-2 loss term had the wrong sign; it was redone on the
corrected model with SOS decay proofs in place of the old edge-sector
argument. The disk, the fault-ray bounds and the reflection bound did not
change.

Reproduce with `lake build NMinus1ProjectiveFamily`. The CI axiom audit also
checks decay, invariance, recovery, the time bounds and the separation.

## Table (entry limits in ms; areas in model units)

"centred-quad bound" is the time at which the reflected path -z(t) leaves
the safe region. A centred quadratic set is symmetric under z -> -z, so no
centred quadratic set inside the safe region can have a larger entry limit.
"safe-region exit" bounds every certificate. "proj vs quad" compares
`proj_grid` with the better of `quad_sec` and `quad_grid`; ties are within
0.5 %.

| model | varied | parameters | safe-region exit ms | centred-quad bound ms | quad_sec ms | quad_grid ms | proj_grid ms | repo proj ms | winner (entry) | proj vs quad (entry) | max area quad / proj | winner (area) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| n1 | baseline | lam=1 G=0.4 gmax=1.2 tmax=1.2 D=1 | 252.45 | 103.95 | 103.947 | 103.947 | 252.442 | 98.091 | projective | 142.86% | 1.92229 / 3.91626 | projective |
| n1 | lam | lam=0.5 G=0.4 gmax=1.2 tmax=1.2 D=1 | 438.05 | 287.0 | 286.996 | 286.996 | 438.047 | 199.559 | projective | 52.63% | 2.87417 / 3.91285 | projective |
| n1 | lam | lam=1.5 G=0.4 gmax=1.2 tmax=1.2 D=1 | 192.88 | 44.52 | 44.51 | 44.51 | 192.878 | 65.338 | projective | 333.34% | 1.01531 / 3.89705 | projective |
| n1 | lam | lam=2 G=0.4 gmax=1.2 tmax=1.2 D=1 | 165.68 | 15.07 | 15.062 | 15.062 | 118.481 | 19.921 | projective | 686.62% | 0.19971 / 1.90885 | projective |
| n1 | G | lam=1 G=0 gmax=1.2 tmax=1.2 D=1 | 274.22 | 112.92 | 112.911 | 112.911 | 274.213 | 106.551 | projective | 142.86% | 1.92229 / 3.91626 | projective |
| n1 | G | lam=1 G=0.2 gmax=1.2 tmax=1.2 D=1 | 262.88 | 108.25 | 108.244 | 108.244 | 262.877 | 102.146 | projective | 142.86% | 1.92229 / 3.91626 | projective |
| n1 | G | lam=1 G=0.6 gmax=1.2 tmax=1.2 D=1 | 242.81 | 99.98 | 99.978 | 99.978 | 242.803 | 94.346 | projective | 142.86% | 1.92229 / 3.91626 | projective |
| n1 | G | lam=1 G=0.8 gmax=1.2 tmax=1.2 D=1 | 233.88 | 96.31 | 96.301 | 96.301 | 233.874 | 90.876 | projective | 142.86% | 1.92228 / 3.91626 | projective |
| n1 | gmax(=tie limit) | lam=1 G=0.4 gmax=0.9 tmax=0.9 D=1 | 207.9 | 59.4 | 59.398 | 59.398 | 207.893 | 98.091 | projective | 250.0% | 0.74476 / 2.20211 | projective |
| n1 | gmax(=tie limit) | lam=1 G=0.4 gmax=1.5 tmax=1.5 D=1 | 297.0 | 148.5 | 148.495 | 148.495 | 296.99 | 98.091 | projective | 100.0% | 3.58111 / 6.11567 | projective |
| n1 | tie limit | lam=1 G=0.4 gmax=1.2 tmax=0.8 D=1 | 252.45 | 103.95 | 100.941 | 100.941 | 219.958 | 80.439 | projective | 117.91% | 1.09498 / 2.24267 | projective |
| n1 | tie limit | lam=1 G=0.4 gmax=1.2 tmax=1.6 D=1 | 252.45 | 103.95 | 103.947 | 103.947 | 252.442 | 98.091 | projective | 142.86% | 2.19911 / 4.49503 | projective |
| n1 | D | lam=1 G=0.4 gmax=1.2 tmax=1.2 D=0.5 | 126.23 | 51.98 | 51.973 | 51.973 | 126.221 | 49.046 | projective | 142.86% | 1.92229 / 3.91626 | projective |
| n1 | D | lam=1 G=0.4 gmax=1.2 tmax=1.2 D=2 | 504.89 | 207.9 | 207.893 | 207.893 | 504.884 | 196.183 | projective | 142.86% | 1.92229 / 3.91626 | projective |
| n1 | lam x G | lam=0.5 G=0 gmax=1.2 tmax=1.2 D=1 | 456.74 | 299.24 | 299.237 | 299.237 | 456.731 | 208.07 | projective | 52.63% | 2.87417 / 3.91285 | projective |
| n1 | lam x G | lam=0.5 G=0.8 gmax=1.2 tmax=1.2 D=1 | 420.84 | 275.72 | 275.717 | 275.717 | 420.831 | 191.716 | projective | 52.63% | 2.87417 / 3.91285 | projective |
| n1 | lam x G | lam=1.5 G=0 gmax=1.2 tmax=1.2 D=1 | 218.3 | 50.38 | 50.376 | 50.376 | 218.296 | 73.948 | projective | 333.33% | 1.05037 / 3.77724 | projective |
| n1 | lam x G | lam=1.5 G=0.8 gmax=1.2 tmax=1.2 D=1 | 172.77 | 39.87 | 39.868 | 39.868 | 170.338 | 58.524 | projective | 327.25% | 0.96119 / 3.56462 | projective |
| sm2 | baseline | M=1 D=1.5 d*=0.9 G=0 box=(1.2,1.2) | 468.74 | 111.62 | 65.069 | 65.069 | 429.696 | 297.133 | projective | 560.37% | 0.41104 / 4.11964 | projective |
| sm2 | M | M=0.5 D=1.5 d*=0.9 G=0 box=(1.2,1.2) | 435.47 | 88.44 | 60.776 | 60.776 | 385.373 | 20.221 | projective | 534.09% | 0.70552 / 2.70956 | projective |
| sm2 | M | M=2 D=1.5 d*=0.9 G=0 box=(1.2,1.2) | 533.02 | 146.27 | 73.651 | 73.651 | 289.677 | 55.562 | projective | 293.31% | 0.24673 / 1.39719 | projective |
| sm2 | M | M=4 D=1.5 d*=0.9 G=0 box=(1.2,1.2) | 645.07 | 196.48 | 87.715 | 87.746 | 215.189 | 0.0 | projective | 145.24% | 0.1525 / 0.44005 | projective |
| sm2 | D | M=1 D=0.75 d*=0.9 G=0 box=(1.2,1.2) | 322.54 | 98.24 | 43.859 | 43.872 | 107.672 | 32.039 | projective | 145.42% | 0.30501 / 0.87772 | projective |
| sm2 | D | M=1 D=3 d*=0.9 G=0 box=(1.2,1.2) | 837.6 | 147.84 | 118.303 | 118.303 | 736.699 | 634.078 | projective | 522.72% | 0.6231 / 4.40751 | projective |
| sm2 | d* | M=1 D=1.5 d*=0.3 G=0 box=(1.2,1.2) | 828.04 | 523.47 | 510.6 | 510.6 | 815.586 | 730.113 | projective | 59.73% | 3.36455 / 4.51685 | projective |
| sm2 | d* | M=1 D=1.5 d*=0.6 G=0 box=(1.2,1.2) | 544.83 | 223.74 | 192.801 | 192.801 | 525.431 | 439.997 | projective | 172.53% | 1.73298 / 4.47385 | projective |
| sm2 | G | M=1 D=1.5 d*=0.9 G=0.2 box=(1.2,1.2) | 433.27 | 105.32 | 63.175 | 63.175 | 314.664 | 259.21 | projective | 398.08% | 0.44319 / 4.202 | projective |
| sm2 | G | M=1 D=1.5 d*=0.9 G=0.4 box=(1.2,1.2) | 403.53 | 99.92 | 59.687 | 59.687 | 358.313 | 42.229 | projective | 500.32% | 0.45971 / 4.29223 | projective |
| sm2 | omega half-width | M=1 D=1.5 d*=0.9 G=0 box=(1.2,0.6) | 468.74 | 111.62 | 65.069 | 65.069 | 217.733 | 160.655 | projective | 234.62% | 0.41104 / 1.38526 | projective |
| sm2 | omega half-width | M=1 D=1.5 d*=0.9 G=0 box=(1.2,2.4) | 468.74 | 111.62 | 65.069 | 65.069 | 447.167 | 297.133 | projective | 587.22% | 0.41104 / 4.47531 | projective |
| sm2 | angle half-width | M=1 D=1.5 d*=0.9 G=0 box=(1.05,1.2) | 439.99 | 73.14 | 31.517 | 31.517 | 101.697 | 22.038 | projective | 222.67% | 0.10592 / 1.85741 | projective |
| sm2 | angle half-width | M=1 D=1.5 d*=0.9 G=0 box=(1.5,1.2) | 526.23 | 176.87 | 129.078 | 129.078 | 473.982 | 297.133 | projective | 267.21% | 1.52591 / 5.57965 | projective |
| sm2 | M x D | M=0.5 D=0.75 d*=0.9 G=0 box=(1.2,1.2) | 266.51 | 73.14 | 36.823 | 36.823 | 141.927 | 3.566 | projective | 285.43% | 0.49347 / 2.81937 | projective |
| sm2 | M x D | M=4 D=3 d*=0.9 G=0 box=(1.2,1.2) | 937.48 | 223.24 | 130.148 | 130.148 | 882.6 | 9.431 | projective | 578.15% | 0.20552 / 2.19953 | projective |
| sm2 | M x D | M=4 D=0.75 d*=0.9 G=0 box=(1.2,1.2) | 541.0 | 185.17 | 69.822 | 70.992 | 111.65 | 0.0 | projective | 57.27% | 0.12771 / 0.19257 | projective |

## Findings

- At every sweep point the best projective certificate found has the
  larger entry limit and the larger area. No point gave a quadratic win or a
  tie.
- `n1`: the best centred quadratic sits at the symmetry bound (within
  0.01 ms) at every `n1` point except `tmax = 0.8` (100.94 vs 103.95 ms). At baseline
  the bound is exact and elementary: the reflected path reaches the face
  u1 <= 1.2 at t = 0.7 / (0.8 P1*) = 103.95 ms, so no centred quadratic can
  exceed 103.95 ms there, whatever the evidence standard. The paper's 103.85
  ms quadratic is 0.1 ms below that bound. The best projective sets reach the
  safe-region exit (252.44 of 252.45 ms at baseline), except at `lam = 2`
  (118.5 of 165.7 ms), `tmax = 0.8` (220.0 of 252.5 ms) and `lam = 1.5, G = 0.8`
  (170.3 of 172.8 ms). So the 103.85 vs
  98.09 ms result reflects the particular projective instance in the
  repository (Q = I, w = (1.5, 0), c = 1/4, chosen for area over four
  modes), not a limit of the projective family. The gap grows as the
  equilibrium moves towards a safety face (lam = 0.5: +53 %, lam = 2:
  +687 %). Line loss G changes both limits by a few per cent and not the
  ratio. D rescales both exactly.
- `sm2`: the quadratic is limited by the dynamics as well as by symmetry
  (65 ms at baseline against a 112 ms symmetry bound). The projective margin
  is largest for heavy damping and an equilibrium near the angle face, and
  smallest for large inertia with light damping (M = 4, D = 0.75: 111.7 vs
  71.0 ms) and for a small equilibrium angle (d* = 0.3: 815.6 vs 510.6 ms).
  The repository's Benchmark 2 projective shape (fixed Q, w) loses validity
  as M grows or D falls; re-optimised projective shapes keep the margin.

## Optimiser variance

Projective values are lower bounds and move between runs with different
optimiser settings. An earlier run of this script (before a fixed
Nelder-Mead initial simplex and four extra seeds were added) found 234.1 ms
at box (1.05, 1.2), where the committed run found 101.7 ms; at M = 4,
D = 1.5 that earlier run found 93.4 ms where the committed run found
215.2 ms. The entry-limit winner did not change at any point between runs; the
area comparison at M = 4 (D = 1.5 and D = 0.75) was a tie in the earlier
runs and a projective win in the committed run. The
quadratic values agree between `quad_sec` (an SDP, global for its standard)
and `quad_grid` to within 2 % at every point.

## Limits

- Numerical certificates only; nothing here is Lean-checked or SOS-checked.
- The secant slope ranges come from sampling with a 0.1 % margin, not from
  interval bounds.
- The fault paths are the repository's modelled paths (`n1`: straight ray in
  direction (0.8, 0.3); `sm2`: full loss of P* with no electrical restoring
  force); other disturbances were not swept.
- The `n1` model assumes post-contingency redispatch that keeps the
  equilibrium fixed, as in the paper. It has no inertia, so the inertia
  sweep is on `sm2` only.
