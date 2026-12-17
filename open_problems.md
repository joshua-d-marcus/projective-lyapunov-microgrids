# Microgrids

[Problem area #25](https://github.com/joshua-d-marcus/projective-lyapunov-microgrids/issues/25) tracks the relationship between formal results and operational requirements.

## Coupled feeder contract

For issue #15 and epic #25, use the refusal option until the emitter can derive and verify coupled dynamics. The default MATPOWER and PyPSA paths must refuse unsupported certification before generating a file. Keep an explicit `--network-model decoupled` reproduction path, labelled as a normalized surrogate. Report the case-specific slack and branch limits separately from stability.

For the supplied radial case fix bus 1, unit voltages and non-slack damping D₂ = 1/10, D₃…D₉ = 1. Use the case injections and series impedances, child minus parent angles, and the rounded centres in Case9RadialAutoCert.lean. At e = (6,0,0,0,0,2,3,4)/25 prove that E_net = 0 and the coupled directional derivative of E_net is strictly negative. Bind the derivative to the actual E_net along any differentiable path with those instantaneous velocities. Check the exact boundary arithmetic with kernel decide and recompute independently using Python rational Taylor intervals.

Success means the negative sign, refusal tests, explicit opt-in reproduction, full lake build and standard-axiom check all pass. A nonnegative sign defeats this witness. A duplicate theorem for the same coupled field makes it redundant. The existing diagonal theorem and the other topology in Benchmark 7 are distinct. This is a transfer test, with no claim of physical instability or operational feasibility.

Use the [MATPOWER case format](https://matpower.org/docs/ref/matpower7.1/lib/caseformat.html)
and [series branch model](https://matpower.app/manual/matpower/Branches.html).
With angles measured in radians, let F(a) = (x sin(a) + r (1 − cos(a))) / (r² + x²).
Compute Dᵢ θ̇ᵢ = Pᵢ − Σⱼ F(θᵢ − θⱼ) and subtract the parent's velocity
from each child's velocity. In a three-bus lossless unit chain, moving only
the second edge by a gives the first edge velocity sin(a), while the
diagonal model gives zero. For the case file, the audit predicts dE/dt
between −0.133 and −0.132 for the specified damping. This value is a test target.

## Other open questions

- #9 asks for an almost-everywhere trajectory argument for the hybrid model.
- #14 asks for a verified meshed example above dimension eight.
- Require a feasible dispatch and explicit line and generator limits before using any certificate to make an operational decision.

## Operating limits

The independent stdlib check reads the case values as fractions. It encloses
sine and cosine by degree-18 Taylor polynomials with absolute error at most
|a|¹⁹/19!. Use nodal centres obtained by adding the rounded branch angles
from the slack. Hold bus 1 fixed. Give buses 3–5 radii 0.55 rad and other
non-slack buses 0.50 rad, then repeat with all radii divided by 500.

On each edge let A be the absolute centre difference plus both radii.
Here A < 1.12, so B cos(A) − G sin(A) bounds the directed slope from
below and sqrt(B² + G²) bounds it from above, where B = x/(r²+x²) and
G = r/(r²+x²). For a non-slack bus i sum slope times (radius i − radius j)
over its neighbours, using the upper slope for negative gaps. By the mean
value theorem this sum minus the absolute centre mismatch bounds the
inward margin at either face. The script checks positive margins.
At any equilibrium in the smaller box the same upper slope bounds the
variation in total slack injection. The resulting interval lies below
the −100 MW minimum. This calculation assumes unlimited slack balancing.

At e₀ = 0.1 with other errors zero, E = 0.15. The magnitude of active
power alone exceeds RATE_A on 2–1. Neither check certifies operation.
These interval computations and this face argument are outside Lean.
