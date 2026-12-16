import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import SinBounds
import CosBounds
import SOSReflect
import FiveBusSOSData

/-!
# Benchmark 4: 4D Lossy 5-Bus Heterogeneous Distribution Microgrid Ring
## Pure Algebraic Degree-6 SOS Positivstellensatz Certificate in Lean 4 (ZERO Interval Trees)

This module formally verifies a projective rational Lyapunov envelope `Ω_{{c₄}}` for a
4-dimensional lossy 5-bus heterogeneous droop-controlled distribution microgrid ring
(`B = 1`, `G = 2/5`, `R/X = 0.4`, `D = (1, 1, 1, 1, 2)`, `γ_max = 6/5`), where:
  1. Classical Bregman–cosine energy functions do NOT exist (`G > 0`, non-gradient vector field).
  2. Nagumo `ℓ_∞` polytopic invariance FAILS (outward normal flow reaches `+0.6369 > 0` on `∂S`).
  3. The certified 4D envelope `Ω_{{c₄}}` achieves `Vol₄(Ω_{{c₄}}) ≈ 1.4437` (`7.26%` of `S`,
     `1.72×` / `+72.0%` above the 4D Universal Single-Quadratic Ceiling `0.8394`).
  4. **ZERO interval trees**: global strict Lie-derivative negativity `V̇₄ < 0` on `Ω_{{c₄}} \ {{u*}}`
     is proved in a single pure algebraic Degree-6 SOS Positivstellensatz identity over `ℚ`,
     verified inside Lean 4's kernel via `SOSReflect` (strictly `[propext, Classical.choice, Quot.sound]`).

**ZERO `sorry`s, ZERO `native_decide`.**
-/

namespace DroopMicrogrid.FiveBusLossySOS

open DroopMicrogrid.SinBounds
open DroopMicrogrid.SOSReflect

/-! ### 1. Equilibrium, Projective Rational Lyapunov Function, and 4D Lossy ODE -/

noncomputable def uStar1 : ℝ := 9 / 10
noncomputable def uStar2 : ℝ := 2 / 5
noncomputable def uStar3 : ℝ := 1 / 10
noncomputable def uStar4 : ℝ := -1 / 5

noncomputable def gmax : ℝ := 6 / 5
noncomputable def c4 : ℝ := 4 / 25

/-- Numerator `N₄(u) = z₁² + (1/2)(z₁-z₂)² + (1/5)(z₂-z₃)² + (1/5)(z₃-z₄)² + (1/5)z₄²`. -/
noncomputable def N4 (u1 u2 u3 u4 : ℝ) : ℝ :=
  let z1 := u1 - uStar1
  let z2 := u2 - uStar2
  let z3 := u3 - uStar3
  let z4 := u4 - uStar4
  z1 ^ 2 + (1 / 2 : ℝ) * (z1 - z2) ^ 2 + (1 / 5 : ℝ) * (z2 - z3) ^ 2 +
    (1 / 5 : ℝ) * (z3 - z4) ^ 2 + (1 / 5 : ℝ) * z4 ^ 2

/-- Projective denominator `L₄(u) = 1 - (9/2) z₁ + (1/2) z₄`. -/
noncomputable def L4 (u1 _u2 _u3 u4 : ℝ) : ℝ :=
  1 - (9 / 2 : ℝ) * (u1 - uStar1) + (1 / 2 : ℝ) * (u4 - uStar4)

/-- Projective rational Lyapunov function `V₄(u) = N₄(u) / L₄(u)`. -/
noncomputable def V4 (u1 u2 u3 u4 : ℝ) : ℝ :=
  N4 u1 u2 u3 u4 / L4 u1 u2 u3 u4

/-- Ellipsoidal slack `E₄(u) = c₄ L₄(u) - N₄(u)`. -/
noncomputable def E4 (u1 u2 u3 u4 : ℝ) : ℝ :=
  c4 * L4 u1 u2 u3 u4 - N4 u1 u2 u3 u4

/-- Certified projective sublevel set `Ω_{{c₄}}`. -/
def inOmega4 (u1 u2 u3 u4 : ℝ) : Prop :=
  0 ≤ E4 u1 u2 u3 u4

/-- Safe thermal/synchronization polytope `S ⊂ ℝ⁴`: all 5 ring edges satisfy `|e| ≤ 6/5`. -/
def inSafe4 (u1 u2 u3 u4 : ℝ) : Prop :=
  |u1| ≤ gmax ∧ |u1 - u2| ≤ gmax ∧ |u2 - u3| ≤ gmax ∧ |u3 - u4| ≤ gmax ∧ |u4| ≤ gmax

/-- Reduced 4D lossy 5-bus ring ODE right-hand side (`B = 1, G = 2/5, D = (1, 1, 1, 1, 2)`). -/
noncomputable def f4_1 (u1 u2 _u3 u4 : ℝ) : ℝ :=
  let ds0 := Real.sin u1 - Real.sin (9 / 10)
  let dc0 := Real.cos u1 - Real.cos (9 / 10)
  let ds1 := Real.sin (u1 - u2) - Real.sin (1 / 2)
  let dc1 := Real.cos (u1 - u2) - Real.cos (1 / 2)
  let ds4 := Real.sin u4 - Real.sin (-1 / 5)
  let dc4 := Real.cos u4 - Real.cos (-1 / 5)
  (-ds0 + (2 / 5 : ℝ) * dc0 - ds1 + (2 / 5 : ℝ) * dc1) -
    (1 / 2 : ℝ) * (ds0 + (2 / 5 : ℝ) * dc0 + ds4 + (2 / 5 : ℝ) * dc4)

noncomputable def f4_2 (u1 u2 u3 u4 : ℝ) : ℝ :=
  let ds0 := Real.sin u1 - Real.sin (9 / 10)
  let dc0 := Real.cos u1 - Real.cos (9 / 10)
  let ds1 := Real.sin (u1 - u2) - Real.sin (1 / 2)
  let dc1 := Real.cos (u1 - u2) - Real.cos (1 / 2)
  let ds2 := Real.sin (u2 - u3) - Real.sin (3 / 10)
  let dc2 := Real.cos (u2 - u3) - Real.cos (3 / 10)
  let ds4 := Real.sin u4 - Real.sin (-1 / 5)
  let dc4 := Real.cos u4 - Real.cos (-1 / 5)
  (ds1 + (2 / 5 : ℝ) * dc1 - ds2 + (2 / 5 : ℝ) * dc2) -
    (1 / 2 : ℝ) * (ds0 + (2 / 5 : ℝ) * dc0 + ds4 + (2 / 5 : ℝ) * dc4)

noncomputable def f4_3 (u1 u2 u3 u4 : ℝ) : ℝ :=
  let ds0 := Real.sin u1 - Real.sin (9 / 10)
  let dc0 := Real.cos u1 - Real.cos (9 / 10)
  let ds2 := Real.sin (u2 - u3) - Real.sin (3 / 10)
  let dc2 := Real.cos (u2 - u3) - Real.cos (3 / 10)
  let ds3 := Real.sin (u3 - u4) - Real.sin (3 / 10)
  let dc3 := Real.cos (u3 - u4) - Real.cos (3 / 10)
  let ds4 := Real.sin u4 - Real.sin (-1 / 5)
  let dc4 := Real.cos u4 - Real.cos (-1 / 5)
  (ds2 + (2 / 5 : ℝ) * dc2 - ds3 + (2 / 5 : ℝ) * dc3) -
    (1 / 2 : ℝ) * (ds0 + (2 / 5 : ℝ) * dc0 + ds4 + (2 / 5 : ℝ) * dc4)

noncomputable def f4_4 (u1 _u2 u3 u4 : ℝ) : ℝ :=
  let ds0 := Real.sin u1 - Real.sin (9 / 10)
  let dc0 := Real.cos u1 - Real.cos (9 / 10)
  let ds3 := Real.sin (u3 - u4) - Real.sin (3 / 10)
  let dc3 := Real.cos (u3 - u4) - Real.cos (3 / 10)
  let ds4 := Real.sin u4 - Real.sin (-1 / 5)
  let dc4 := Real.cos u4 - Real.cos (-1 / 5)
  (ds3 + (2 / 5 : ℝ) * dc3 - ds4 + (2 / 5 : ℝ) * dc4) -
    (1 / 2 : ℝ) * (ds0 + (2 / 5 : ℝ) * dc0 + ds4 + (2 / 5 : ℝ) * dc4)

/-- Partial derivative numerator `gᵢ = L₄ ∂N₄/∂uᵢ - N₄ ∂L₄/∂uᵢ`. -/
noncomputable def g4_1 (u1 u2 u3 u4 : ℝ) : ℝ :=
  L4 u1 u2 u3 u4 * (3 * (u1 - uStar1) - (u2 - uStar2)) + (9 / 2 : ℝ) * N4 u1 u2 u3 u4

noncomputable def g4_2 (u1 u2 u3 u4 : ℝ) : ℝ :=
  L4 u1 u2 u3 u4 * (-(u1 - uStar1) + (7 / 5 : ℝ) * (u2 - uStar2) - (2 / 5 : ℝ) * (u3 - uStar3))

noncomputable def g4_3 (u1 u2 u3 u4 : ℝ) : ℝ :=
  L4 u1 u2 u3 u4 * (-(2 / 5 : ℝ) * (u2 - uStar2) + (4 / 5 : ℝ) * (u3 - uStar3) - (2 / 5 : ℝ) * (u4 - uStar4))

noncomputable def g4_4 (u1 u2 u3 u4 : ℝ) : ℝ :=
  L4 u1 u2 u3 u4 * (-(2 / 5 : ℝ) * (u3 - uStar3) + (4 / 5 : ℝ) * (u4 - uStar4)) - (1 / 2 : ℝ) * N4 u1 u2 u3 u4

noncomputable def dV4_du1 (u1 u2 u3 u4 : ℝ) : ℝ := g4_1 u1 u2 u3 u4 / (L4 u1 u2 u3 u4) ^ 2
noncomputable def dV4_du2 (u1 u2 u3 u4 : ℝ) : ℝ := g4_2 u1 u2 u3 u4 / (L4 u1 u2 u3 u4) ^ 2
noncomputable def dV4_du3 (u1 u2 u3 u4 : ℝ) : ℝ := g4_3 u1 u2 u3 u4 / (L4 u1 u2 u3 u4) ^ 2
noncomputable def dV4_du4 (u1 u2 u3 u4 : ℝ) : ℝ := g4_4 u1 u2 u3 u4 / (L4 u1 u2 u3 u4) ^ 2

/-- Exact Lie derivative `V̇₄(u) = ∇V₄(u) · f₄(u)`. -/
noncomputable def Vdot4 (u1 u2 u3 u4 : ℝ) : ℝ :=
  dV4_du1 u1 u2 u3 u4 * f4_1 u1 u2 u3 u4 +
  dV4_du2 u1 u2 u3 u4 * f4_2 u1 u2 u3 u4 +
  dV4_du3 u1 u2 u3 u4 * f4_3 u1 u2 u3 u4 +
  dV4_du4 u1 u2 u3 u4 * f4_4 u1 u2 u3 u4

/-- Scaled Lie derivative numerator `Φ₄(u) = L₄(u)² V̇₄(u)`. -/
noncomputable def Phi4 (u1 u2 u3 u4 : ℝ) : ℝ :=
  g4_1 u1 u2 u3 u4 * f4_1 u1 u2 u3 u4 +
  g4_2 u1 u2 u3 u4 * f4_2 u1 u2 u3 u4 +
  g4_3 u1 u2 u3 u4 * f4_3 u1 u2 u3 u4 +
  g4_4 u1 u2 u3 u4 * f4_4 u1 u2 u3 u4

/-! ### 2. Machine-Checked Quotient-Rule `HasDerivAt` Proofs -/

theorem hasDerivAt_V4_u1 (u1 u2 u3 u4 : ℝ) (hL : L4 u1 u2 u3 u4 ≠ 0) :
    HasDerivAt (fun x => V4 x u2 u3 u4) (dV4_du1 u1 u2 u3 u4) u1 := by
  unfold V4 dV4_du1 g4_1
  have hN : HasDerivAt (fun x => N4 x u2 u3 u4) (3 * (u1 - uStar1) - (u2 - uStar2)) u1 := by
    unfold N4 uStar1 uStar2 uStar3 uStar4
    have h1 : HasDerivAt (fun x => (x - 9 / 10 : ℝ) ^ 2) (2 * (u1 - 9 / 10)) u1 := by
      convert (hasDerivAt_pow 2 (u1 - 9 / 10)).comp u1 ((hasDerivAt_id u1).sub_const (9 / 10)) using 1; ring
    have h2 : HasDerivAt (fun x => (1 / 2 : ℝ) * ((x - 9 / 10) - (u2 - 2 / 5)) ^ 2) ((u1 - 9 / 10) - (u2 - 2 / 5)) u1 := by
      convert ((hasDerivAt_pow 2 ((u1 - 9 / 10) - (u2 - 2 / 5))).comp u1
        (((hasDerivAt_id u1).sub_const (9 / 10)).sub_const (u2 - 2 / 5))).const_mul (1 / 2 : ℝ) using 1; ring
    convert (((h1.add h2).add (hasDerivAt_const u1 _)).add (hasDerivAt_const u1 _)).add (hasDerivAt_const u1 _) using 1; ring
  have hLd : HasDerivAt (fun x => L4 x u2 u3 u4) (-9 / 2) u1 := by
    unfold L4 uStar1 uStar4
    convert ((hasDerivAt_const u1 (1 : ℝ)).sub (((hasDerivAt_id u1).sub_const (9 / 10)).const_mul (9 / 2 : ℝ))).add
      (hasDerivAt_const u1 _) using 1; ring
  convert hN.div hLd hL using 1; ring

theorem hasDerivAt_V4_u2 (u1 u2 u3 u4 : ℝ) (hL : L4 u1 u2 u3 u4 ≠ 0) :
    HasDerivAt (fun x => V4 u1 x u3 u4) (dV4_du2 u1 u2 u3 u4) u2 := by
  unfold V4 dV4_du2 g4_2
  have hN : HasDerivAt (fun x => N4 u1 x u3 u4)
      (-(u1 - uStar1) + (7 / 5 : ℝ) * (u2 - uStar2) - (2 / 5 : ℝ) * (u3 - uStar3)) u2 := by
    unfold N4 uStar1 uStar2 uStar3 uStar4
    have h1 : HasDerivAt (fun x => (1 / 2 : ℝ) * ((u1 - 9 / 10) - (x - 2 / 5)) ^ 2)
        (-((u1 - 9 / 10) - (u2 - 2 / 5))) u2 := by
      convert ((hasDerivAt_pow 2 ((u1 - 9 / 10) - (u2 - 2 / 5))).comp u2
        ((hasDerivAt_const u2 (u1 - 9 / 10)).sub ((hasDerivAt_id u2).sub_const (2 / 5)))).const_mul (1 / 2 : ℝ) using 1; ring
    have h2 : HasDerivAt (fun x => (1 / 5 : ℝ) * ((x - 2 / 5) - (u3 - 1 / 10)) ^ 2)
        ((2 / 5 : ℝ) * ((u2 - 2 / 5) - (u3 - 1 / 10))) u2 := by
      convert ((hasDerivAt_pow 2 ((u2 - 2 / 5) - (u3 - 1 / 10))).comp u2
        (((hasDerivAt_id u2).sub_const (2 / 5)).sub_const (u3 - 1 / 10))).const_mul (1 / 5 : ℝ) using 1; ring
    convert ((((hasDerivAt_const u2 _).add h1).add h2).add (hasDerivAt_const u2 _)).add (hasDerivAt_const u2 _) using 1; ring
  have hLd : HasDerivAt (fun x => L4 u1 x u3 u4) 0 u2 := hasDerivAt_const u2 _
  convert hN.div hLd hL using 1; ring

theorem hasDerivAt_V4_u3 (u1 u2 u3 u4 : ℝ) (hL : L4 u1 u2 u3 u4 ≠ 0) :
    HasDerivAt (fun x => V4 u1 u2 x u4) (dV4_du3 u1 u2 u3 u4) u3 := by
  unfold V4 dV4_du3 g4_3
  have hN : HasDerivAt (fun x => N4 u1 u2 x u4)
      (-(2 / 5 : ℝ) * (u2 - uStar2) + (4 / 5 : ℝ) * (u3 - uStar3) - (2 / 5 : ℝ) * (u4 - uStar4)) u3 := by
    unfold N4 uStar1 uStar2 uStar3 uStar4
    have h1 : HasDerivAt (fun x => (1 / 5 : ℝ) * ((u2 - 2 / 5) - (x - 1 / 10)) ^ 2)
        (-(2 / 5 : ℝ) * ((u2 - 2 / 5) - (u3 - 1 / 10))) u3 := by
      convert ((hasDerivAt_pow 2 ((u2 - 2 / 5) - (u3 - 1 / 10))).comp u3
        ((hasDerivAt_const u3 (u2 - 2 / 5)).sub ((hasDerivAt_id u3).sub_const (1 / 10)))).const_mul (1 / 5 : ℝ) using 1; ring
    have h2 : HasDerivAt (fun x => (1 / 5 : ℝ) * ((x - 1 / 10) - (u4 - -1 / 5)) ^ 2)
        ((2 / 5 : ℝ) * ((u3 - 1 / 10) - (u4 - -1 / 5))) u3 := by
      convert ((hasDerivAt_pow 2 ((u3 - 1 / 10) - (u4 - -1 / 5))).comp u3
        (((hasDerivAt_id u3).sub_const (1 / 10)).sub_const (u4 - -1 / 5))).const_mul (1 / 5 : ℝ) using 1; ring
    convert ((((hasDerivAt_const u3 _).add (hasDerivAt_const u3 _)).add h1).add h2).add (hasDerivAt_const u3 _) using 1; ring
  have hLd : HasDerivAt (fun x => L4 u1 u2 x u4) 0 u3 := hasDerivAt_const u3 _
  convert hN.div hLd hL using 1; ring

theorem hasDerivAt_V4_u4 (u1 u2 u3 u4 : ℝ) (hL : L4 u1 u2 u3 u4 ≠ 0) :
    HasDerivAt (fun x => V4 u1 u2 u3 x) (dV4_du4 u1 u2 u3 u4) u4 := by
  unfold V4 dV4_du4 g4_4
  have hN : HasDerivAt (fun x => N4 u1 u2 u3 x)
      (-(2 / 5 : ℝ) * (u3 - uStar3) + (4 / 5 : ℝ) * (u4 - uStar4)) u4 := by
    unfold N4 uStar1 uStar2 uStar3 uStar4
    have h1 : HasDerivAt (fun x => (1 / 5 : ℝ) * ((u3 - 1 / 10) - (x - -1 / 5)) ^ 2)
        (-(2 / 5 : ℝ) * ((u3 - 1 / 10) - (u4 - -1 / 5))) u4 := by
      convert ((hasDerivAt_pow 2 ((u3 - 1 / 10) - (u4 - -1 / 5))).comp u4
        ((hasDerivAt_const u4 (u3 - 1 / 10)).sub ((hasDerivAt_id u4).sub_const (-1 / 5)))).const_mul (1 / 5 : ℝ) using 1; ring
    have h2 : HasDerivAt (fun x => (1 / 5 : ℝ) * (x - -1 / 5) ^ 2)
        ((2 / 5 : ℝ) * (u4 - -1 / 5)) u4 := by
      convert ((hasDerivAt_pow 2 (u4 - -1 / 5)).comp u4 ((hasDerivAt_id u4).sub_const (-1 / 5))).const_mul (1 / 5 : ℝ) using 1; ring
    convert ((((hasDerivAt_const u4 _).add (hasDerivAt_const u4 _)).add (hasDerivAt_const u4 _)).add h1).add h2 using 1; ring
  have hLd : HasDerivAt (fun x => L4 u1 u2 u3 x) (1 / 2) u4 := by
    unfold L4 uStar1 uStar4
    convert ((hasDerivAt_const u4 _).add (((hasDerivAt_id u4).sub_const (-1 / 5)).const_mul (1 / 2 : ℝ))) using 1; ring
  convert hN.div hLd hL using 1; ring

/-! ### 3. All 11 Exact Rational 4D S-Lemma SOS Witnesses (`Ω_{{c₄}} ⊆ S` and `L₄ ≥ 1/5`) -/

private lemma slemma_e04_le (u1 u2 u3 u4 : ℝ) (h : inOmega4 u1 u2 u3 u4) :
    0 ≤ (3 / 10 : ℝ) - ((1 : ℝ) * (u1 - uStar1)) := by
  have hE : 0 ≤ E4 u1 u2 u3 u4 := h
  have hid : (3 / 10 : ℝ) - ((1 : ℝ) * (u1 - uStar1)) - (23 / 25 : ℝ) * E4 u1 u2 u3 u4 =
      (69 / 50 : ℝ) * ((1 : ℝ) * (u1 - uStar1) + (-1 / 3 : ℝ) * (u2 - uStar2) + (-211 / 1725 : ℝ)) ^ 2 +
      (184 / 375 : ℝ) * ((1 : ℝ) * (u2 - uStar2) + (-3 / 8 : ℝ) * (u3 - uStar3) + (-211 / 1840 : ℝ)) ^ 2 +
      (299 / 1000 : ℝ) * ((1 : ℝ) * (u3 - uStar3) + (-8 / 13 : ℝ) * (u4 - uStar4) + (-211 / 2990 : ℝ)) ^ 2 +
      (414 / 1625 : ℝ) * ((1 : ℝ) * (u4 - uStar4) + (-809 / 4140 : ℝ)) ^ 2 +
      (2962243 / 25875000 : ℝ) * ((1 : ℝ)) ^ 2 := by
    unfold E4 N4 L4 c4 uStar1 uStar2 uStar3 uStar4; ring
  have hsos : 0 ≤ (69 / 50 : ℝ) * ((1 : ℝ) * (u1 - uStar1) + (-1 / 3 : ℝ) * (u2 - uStar2) + (-211 / 1725 : ℝ)) ^ 2 +
      (184 / 375 : ℝ) * ((1 : ℝ) * (u2 - uStar2) + (-3 / 8 : ℝ) * (u3 - uStar3) + (-211 / 1840 : ℝ)) ^ 2 +
      (299 / 1000 : ℝ) * ((1 : ℝ) * (u3 - uStar3) + (-8 / 13 : ℝ) * (u4 - uStar4) + (-211 / 2990 : ℝ)) ^ 2 +
      (414 / 1625 : ℝ) * ((1 : ℝ) * (u4 - uStar4) + (-809 / 4140 : ℝ)) ^ 2 +
      (2962243 / 25875000 : ℝ) * ((1 : ℝ)) ^ 2 := by positivity
  nlinarith

private lemma slemma_e04_ge (u1 u2 u3 u4 : ℝ) (h : inOmega4 u1 u2 u3 u4) :
    0 ≤ (21 / 10 : ℝ) - ((-1 : ℝ) * (u1 - uStar1)) := by
  have hE : 0 ≤ E4 u1 u2 u3 u4 := h
  have hid : (21 / 10 : ℝ) - ((-1 : ℝ) * (u1 - uStar1)) - (23 / 25 : ℝ) * E4 u1 u2 u3 u4 =
      (69 / 50 : ℝ) * ((1 : ℝ) * (u1 - uStar1) + (-1 / 3 : ℝ) * (u2 - uStar2) + (1039 / 1725 : ℝ)) ^ 2 +
      (184 / 375 : ℝ) * ((1 : ℝ) * (u2 - uStar2) + (-3 / 8 : ℝ) * (u3 - uStar3) + (1039 / 1840 : ℝ)) ^ 2 +
      (299 / 1000 : ℝ) * ((1 : ℝ) * (u3 - uStar3) + (-8 / 13 : ℝ) * (u4 - uStar4) + (1039 / 2990 : ℝ)) ^ 2 +
      (414 / 1625 : ℝ) * ((1 : ℝ) * (u4 - uStar4) + (49 / 460 : ℝ)) ^ 2 +
      (3613027 / 2875000 : ℝ) * ((1 : ℝ)) ^ 2 := by
    unfold E4 N4 L4 c4 uStar1 uStar2 uStar3 uStar4; ring
  have hsos : 0 ≤ (69 / 50 : ℝ) * ((1 : ℝ) * (u1 - uStar1) + (-1 / 3 : ℝ) * (u2 - uStar2) + (1039 / 1725 : ℝ)) ^ 2 +
      (184 / 375 : ℝ) * ((1 : ℝ) * (u2 - uStar2) + (-3 / 8 : ℝ) * (u3 - uStar3) + (1039 / 1840 : ℝ)) ^ 2 +
      (299 / 1000 : ℝ) * ((1 : ℝ) * (u3 - uStar3) + (-8 / 13 : ℝ) * (u4 - uStar4) + (1039 / 2990 : ℝ)) ^ 2 +
      (414 / 1625 : ℝ) * ((1 : ℝ) * (u4 - uStar4) + (49 / 460 : ℝ)) ^ 2 +
      (3613027 / 2875000 : ℝ) * ((1 : ℝ)) ^ 2 := by positivity
  nlinarith

private lemma slemma_e01_le (u1 u2 u3 u4 : ℝ) (h : inOmega4 u1 u2 u3 u4) :
    0 ≤ (7 / 10 : ℝ) - ((1 : ℝ) * (u1 - uStar1) + (-1 : ℝ) * (u2 - uStar2)) := by
  have hE : 0 ≤ E4 u1 u2 u3 u4 := h
  have hid : (7 / 10 : ℝ) - ((1 : ℝ) * (u1 - uStar1) + (-1 : ℝ) * (u2 - uStar2)) - (63 / 50 : ℝ) * E4 u1 u2 u3 u4 =
      (189 / 100 : ℝ) * ((1 : ℝ) * (u1 - uStar1) + (-1 / 3 : ℝ) * (u2 - uStar2) + (-116 / 4725 : ℝ)) ^ 2 +
      (84 / 125 : ℝ) * ((1 : ℝ) * (u2 - uStar2) + (-3 / 8 : ℝ) * (u3 - uStar3) + (1817 / 2520 : ℝ)) ^ 2 +
      (819 / 2000 : ℝ) * ((1 : ℝ) * (u3 - uStar3) + (-8 / 13 : ℝ) * (u4 - uStar4) + (1817 / 4095 : ℝ)) ^ 2 +
      (567 / 1625 : ℝ) * ((1 : ℝ) * (u4 - uStar4) + (499 / 2835 : ℝ)) ^ 2 +
      (1000481 / 17718750 : ℝ) * ((1 : ℝ)) ^ 2 := by
    unfold E4 N4 L4 c4 uStar1 uStar2 uStar3 uStar4; ring
  have hsos : 0 ≤ (189 / 100 : ℝ) * ((1 : ℝ) * (u1 - uStar1) + (-1 / 3 : ℝ) * (u2 - uStar2) + (-116 / 4725 : ℝ)) ^ 2 +
      (84 / 125 : ℝ) * ((1 : ℝ) * (u2 - uStar2) + (-3 / 8 : ℝ) * (u3 - uStar3) + (1817 / 2520 : ℝ)) ^ 2 +
      (819 / 2000 : ℝ) * ((1 : ℝ) * (u3 - uStar3) + (-8 / 13 : ℝ) * (u4 - uStar4) + (1817 / 4095 : ℝ)) ^ 2 +
      (567 / 1625 : ℝ) * ((1 : ℝ) * (u4 - uStar4) + (499 / 2835 : ℝ)) ^ 2 +
      (1000481 / 17718750 : ℝ) * ((1 : ℝ)) ^ 2 := by positivity
  nlinarith

private lemma slemma_e01_ge (u1 u2 u3 u4 : ℝ) (h : inOmega4 u1 u2 u3 u4) :
    0 ≤ (17 / 10 : ℝ) - ((-1 : ℝ) * (u1 - uStar1) + (1 : ℝ) * (u2 - uStar2)) := by
  have hE : 0 ≤ E4 u1 u2 u3 u4 := h
  have hid : (17 / 10 : ℝ) - ((-1 : ℝ) * (u1 - uStar1) + (1 : ℝ) * (u2 - uStar2)) - (63 / 50 : ℝ) * E4 u1 u2 u3 u4 =
      (189 / 100 : ℝ) * ((1 : ℝ) * (u1 - uStar1) + (-1 / 3 : ℝ) * (u2 - uStar2) + (2384 / 4725 : ℝ)) ^ 2 +
      (84 / 125 : ℝ) * ((1 : ℝ) * (u2 - uStar2) + (-3 / 8 : ℝ) * (u3 - uStar3) + (-683 / 2520 : ℝ)) ^ 2 +
      (819 / 2000 : ℝ) * ((1 : ℝ) * (u3 - uStar3) + (-8 / 13 : ℝ) * (u4 - uStar4) + (-683 / 4095 : ℝ)) ^ 2 +
      (567 / 1625 : ℝ) * ((1 : ℝ) * (u4 - uStar4) + (-751 / 2835 : ℝ)) ^ 2 +
      (16514231 / 17718750 : ℝ) * ((1 : ℝ)) ^ 2 := by
    unfold E4 N4 L4 c4 uStar1 uStar2 uStar3 uStar4; ring
  have hsos : 0 ≤ (189 / 100 : ℝ) * ((1 : ℝ) * (u1 - uStar1) + (-1 / 3 : ℝ) * (u2 - uStar2) + (2384 / 4725 : ℝ)) ^ 2 +
      (84 / 125 : ℝ) * ((1 : ℝ) * (u2 - uStar2) + (-3 / 8 : ℝ) * (u3 - uStar3) + (-683 / 2520 : ℝ)) ^ 2 +
      (819 / 2000 : ℝ) * ((1 : ℝ) * (u3 - uStar3) + (-8 / 13 : ℝ) * (u4 - uStar4) + (-683 / 4095 : ℝ)) ^ 2 +
      (567 / 1625 : ℝ) * ((1 : ℝ) * (u4 - uStar4) + (-751 / 2835 : ℝ)) ^ 2 +
      (16514231 / 17718750 : ℝ) * ((1 : ℝ)) ^ 2 := by positivity
  nlinarith

private lemma slemma_e12_le (u1 u2 u3 u4 : ℝ) (h : inOmega4 u1 u2 u3 u4) :
    0 ≤ (9 / 10 : ℝ) - ((1 : ℝ) * (u2 - uStar2) + (-1 : ℝ) * (u3 - uStar3)) := by
  have hE : 0 ≤ E4 u1 u2 u3 u4 := h
  have hid : (9 / 10 : ℝ) - ((1 : ℝ) * (u2 - uStar2) + (-1 : ℝ) * (u3 - uStar3)) - (9 / 5 : ℝ) * E4 u1 u2 u3 u4 =
      (27 / 10 : ℝ) * ((1 : ℝ) * (u1 - uStar1) + (-1 / 3 : ℝ) * (u2 - uStar2) + (6 / 25 : ℝ)) ^ 2 +
      (24 / 25 : ℝ) * ((1 : ℝ) * (u2 - uStar2) + (-3 / 8 : ℝ) * (u3 - uStar3) + (-71 / 240 : ℝ)) ^ 2 +
      (117 / 200 : ℝ) * ((1 : ℝ) * (u3 - uStar3) + (-8 / 13 : ℝ) * (u4 - uStar4) + (787 / 1170 : ℝ)) ^ 2 +
      (162 / 325 : ℝ) * ((1 : ℝ) * (u4 - uStar4) + (553 / 1620 : ℝ)) ^ 2 +
      (100627 / 2025000 : ℝ) * ((1 : ℝ)) ^ 2 := by
    unfold E4 N4 L4 c4 uStar1 uStar2 uStar3 uStar4; ring
  have hsos : 0 ≤ (27 / 10 : ℝ) * ((1 : ℝ) * (u1 - uStar1) + (-1 / 3 : ℝ) * (u2 - uStar2) + (6 / 25 : ℝ)) ^ 2 +
      (24 / 25 : ℝ) * ((1 : ℝ) * (u2 - uStar2) + (-3 / 8 : ℝ) * (u3 - uStar3) + (-71 / 240 : ℝ)) ^ 2 +
      (117 / 200 : ℝ) * ((1 : ℝ) * (u3 - uStar3) + (-8 / 13 : ℝ) * (u4 - uStar4) + (787 / 1170 : ℝ)) ^ 2 +
      (162 / 325 : ℝ) * ((1 : ℝ) * (u4 - uStar4) + (553 / 1620 : ℝ)) ^ 2 +
      (100627 / 2025000 : ℝ) * ((1 : ℝ)) ^ 2 := by positivity
  nlinarith

private lemma slemma_e12_ge (u1 u2 u3 u4 : ℝ) (h : inOmega4 u1 u2 u3 u4) :
    0 ≤ (3 / 2 : ℝ) - ((-1 : ℝ) * (u2 - uStar2) + (1 : ℝ) * (u3 - uStar3)) := by
  have hE : 0 ≤ E4 u1 u2 u3 u4 := h
  have hid : (3 / 2 : ℝ) - ((-1 : ℝ) * (u2 - uStar2) + (1 : ℝ) * (u3 - uStar3)) - (9 / 5 : ℝ) * E4 u1 u2 u3 u4 =
      (27 / 10 : ℝ) * ((1 : ℝ) * (u1 - uStar1) + (-1 / 3 : ℝ) * (u2 - uStar2) + (6 / 25 : ℝ)) ^ 2 +
      (24 / 25 : ℝ) * ((1 : ℝ) * (u2 - uStar2) + (-3 / 8 : ℝ) * (u3 - uStar3) + (179 / 240 : ℝ)) ^ 2 +
      (117 / 200 : ℝ) * ((1 : ℝ) * (u3 - uStar3) + (-8 / 13 : ℝ) * (u4 - uStar4) + (-463 / 1170 : ℝ)) ^ 2 +
      (162 / 325 : ℝ) * ((1 : ℝ) * (u4 - uStar4) + (-697 / 1620 : ℝ)) ^ 2 +
      (685627 / 2025000 : ℝ) * ((1 : ℝ)) ^ 2 := by
    unfold E4 N4 L4 c4 uStar1 uStar2 uStar3 uStar4; ring
  have hsos : 0 ≤ (27 / 10 : ℝ) * ((1 : ℝ) * (u1 - uStar1) + (-1 / 3 : ℝ) * (u2 - uStar2) + (6 / 25 : ℝ)) ^ 2 +
      (24 / 25 : ℝ) * ((1 : ℝ) * (u2 - uStar2) + (-3 / 8 : ℝ) * (u3 - uStar3) + (179 / 240 : ℝ)) ^ 2 +
      (117 / 200 : ℝ) * ((1 : ℝ) * (u3 - uStar3) + (-8 / 13 : ℝ) * (u4 - uStar4) + (-463 / 1170 : ℝ)) ^ 2 +
      (162 / 325 : ℝ) * ((1 : ℝ) * (u4 - uStar4) + (-697 / 1620 : ℝ)) ^ 2 +
      (685627 / 2025000 : ℝ) * ((1 : ℝ)) ^ 2 := by positivity
  nlinarith

private lemma slemma_e23_le (u1 u2 u3 u4 : ℝ) (h : inOmega4 u1 u2 u3 u4) :
    0 ≤ (9 / 10 : ℝ) - ((1 : ℝ) * (u3 - uStar3) + (-1 : ℝ) * (u4 - uStar4)) := by
  have hE : 0 ≤ E4 u1 u2 u3 u4 := h
  have hid : (9 / 10 : ℝ) - ((1 : ℝ) * (u3 - uStar3) + (-1 : ℝ) * (u4 - uStar4)) - (9 / 5 : ℝ) * E4 u1 u2 u3 u4 =
      (27 / 10 : ℝ) * ((1 : ℝ) * (u1 - uStar1) + (-1 / 3 : ℝ) * (u2 - uStar2) + (6 / 25 : ℝ)) ^ 2 +
      (24 / 25 : ℝ) * ((1 : ℝ) * (u2 - uStar2) + (-3 / 8 : ℝ) * (u3 - uStar3) + (9 / 40 : ℝ)) ^ 2 +
      (117 / 200 : ℝ) * ((1 : ℝ) * (u3 - uStar3) + (-8 / 13 : ℝ) * (u4 - uStar4) + (-419 / 585 : ℝ)) ^ 2 +
      (162 / 325 : ℝ) * ((1 : ℝ) * (u4 - uStar4) + (553 / 1620 : ℝ)) ^ 2 +
      (100627 / 2025000 : ℝ) * ((1 : ℝ)) ^ 2 := by
    unfold E4 N4 L4 c4 uStar1 uStar2 uStar3 uStar4; ring
  have hsos : 0 ≤ (27 / 10 : ℝ) * ((1 : ℝ) * (u1 - uStar1) + (-1 / 3 : ℝ) * (u2 - uStar2) + (6 / 25 : ℝ)) ^ 2 +
      (24 / 25 : ℝ) * ((1 : ℝ) * (u2 - uStar2) + (-3 / 8 : ℝ) * (u3 - uStar3) + (9 / 40 : ℝ)) ^ 2 +
      (117 / 200 : ℝ) * ((1 : ℝ) * (u3 - uStar3) + (-8 / 13 : ℝ) * (u4 - uStar4) + (-419 / 585 : ℝ)) ^ 2 +
      (162 / 325 : ℝ) * ((1 : ℝ) * (u4 - uStar4) + (553 / 1620 : ℝ)) ^ 2 +
      (100627 / 2025000 : ℝ) * ((1 : ℝ)) ^ 2 := by positivity
  nlinarith

private lemma slemma_e23_ge (u1 u2 u3 u4 : ℝ) (h : inOmega4 u1 u2 u3 u4) :
    0 ≤ (3 / 2 : ℝ) - ((-1 : ℝ) * (u3 - uStar3) + (1 : ℝ) * (u4 - uStar4)) := by
  have hE : 0 ≤ E4 u1 u2 u3 u4 := h
  have hid : (3 / 2 : ℝ) - ((-1 : ℝ) * (u3 - uStar3) + (1 : ℝ) * (u4 - uStar4)) - (9 / 5 : ℝ) * E4 u1 u2 u3 u4 =
      (27 / 10 : ℝ) * ((1 : ℝ) * (u1 - uStar1) + (-1 / 3 : ℝ) * (u2 - uStar2) + (6 / 25 : ℝ)) ^ 2 +
      (24 / 25 : ℝ) * ((1 : ℝ) * (u2 - uStar2) + (-3 / 8 : ℝ) * (u3 - uStar3) + (9 / 40 : ℝ)) ^ 2 +
      (117 / 200 : ℝ) * ((1 : ℝ) * (u3 - uStar3) + (-8 / 13 : ℝ) * (u4 - uStar4) + (581 / 585 : ℝ)) ^ 2 +
      (162 / 325 : ℝ) * ((1 : ℝ) * (u4 - uStar4) + (-697 / 1620 : ℝ)) ^ 2 +
      (685627 / 2025000 : ℝ) * ((1 : ℝ)) ^ 2 := by
    unfold E4 N4 L4 c4 uStar1 uStar2 uStar3 uStar4; ring
  have hsos : 0 ≤ (27 / 10 : ℝ) * ((1 : ℝ) * (u1 - uStar1) + (-1 / 3 : ℝ) * (u2 - uStar2) + (6 / 25 : ℝ)) ^ 2 +
      (24 / 25 : ℝ) * ((1 : ℝ) * (u2 - uStar2) + (-3 / 8 : ℝ) * (u3 - uStar3) + (9 / 40 : ℝ)) ^ 2 +
      (117 / 200 : ℝ) * ((1 : ℝ) * (u3 - uStar3) + (-8 / 13 : ℝ) * (u4 - uStar4) + (581 / 585 : ℝ)) ^ 2 +
      (162 / 325 : ℝ) * ((1 : ℝ) * (u4 - uStar4) + (-697 / 1620 : ℝ)) ^ 2 +
      (685627 / 2025000 : ℝ) * ((1 : ℝ)) ^ 2 := by positivity
  nlinarith

private lemma slemma_e34_le (u1 u2 u3 u4 : ℝ) (h : inOmega4 u1 u2 u3 u4) :
    0 ≤ (7 / 5 : ℝ) - ((1 : ℝ) * (u4 - uStar4)) := by
  have hE : 0 ≤ E4 u1 u2 u3 u4 := h
  have hid : (7 / 5 : ℝ) - ((1 : ℝ) * (u4 - uStar4)) - (9 / 5 : ℝ) * E4 u1 u2 u3 u4 =
      (27 / 10 : ℝ) * ((1 : ℝ) * (u1 - uStar1) + (-1 / 3 : ℝ) * (u2 - uStar2) + (6 / 25 : ℝ)) ^ 2 +
      (24 / 25 : ℝ) * ((1 : ℝ) * (u2 - uStar2) + (-3 / 8 : ℝ) * (u3 - uStar3) + (9 / 40 : ℝ)) ^ 2 +
      (117 / 200 : ℝ) * ((1 : ℝ) * (u3 - uStar3) + (-8 / 13 : ℝ) * (u4 - uStar4) + (9 / 65 : ℝ)) ^ 2 +
      (162 / 325 : ℝ) * ((1 : ℝ) * (u4 - uStar4) + (-1697 / 1620 : ℝ)) ^ 2 +
      (708127 / 2025000 : ℝ) * ((1 : ℝ)) ^ 2 := by
    unfold E4 N4 L4 c4 uStar1 uStar2 uStar3 uStar4; ring
  have hsos : 0 ≤ (27 / 10 : ℝ) * ((1 : ℝ) * (u1 - uStar1) + (-1 / 3 : ℝ) * (u2 - uStar2) + (6 / 25 : ℝ)) ^ 2 +
      (24 / 25 : ℝ) * ((1 : ℝ) * (u2 - uStar2) + (-3 / 8 : ℝ) * (u3 - uStar3) + (9 / 40 : ℝ)) ^ 2 +
      (117 / 200 : ℝ) * ((1 : ℝ) * (u3 - uStar3) + (-8 / 13 : ℝ) * (u4 - uStar4) + (9 / 65 : ℝ)) ^ 2 +
      (162 / 325 : ℝ) * ((1 : ℝ) * (u4 - uStar4) + (-1697 / 1620 : ℝ)) ^ 2 +
      (708127 / 2025000 : ℝ) * ((1 : ℝ)) ^ 2 := by positivity
  nlinarith

private lemma slemma_e34_ge (u1 u2 u3 u4 : ℝ) (h : inOmega4 u1 u2 u3 u4) :
    0 ≤ (1 : ℝ) - ((-1 : ℝ) * (u4 - uStar4)) := by
  have hE : 0 ≤ E4 u1 u2 u3 u4 := h
  have hid : (1 : ℝ) - ((-1 : ℝ) * (u4 - uStar4)) - (9 / 5 : ℝ) * E4 u1 u2 u3 u4 =
      (27 / 10 : ℝ) * ((1 : ℝ) * (u1 - uStar1) + (-1 / 3 : ℝ) * (u2 - uStar2) + (6 / 25 : ℝ)) ^ 2 +
      (24 / 25 : ℝ) * ((1 : ℝ) * (u2 - uStar2) + (-3 / 8 : ℝ) * (u3 - uStar3) + (9 / 40 : ℝ)) ^ 2 +
      (117 / 200 : ℝ) * ((1 : ℝ) * (u3 - uStar3) + (-8 / 13 : ℝ) * (u4 - uStar4) + (9 / 65 : ℝ)) ^ 2 +
      (162 / 325 : ℝ) * ((1 : ℝ) * (u4 - uStar4) + (1553 / 1620 : ℝ)) ^ 2 +
      (78127 / 2025000 : ℝ) * ((1 : ℝ)) ^ 2 := by
    unfold E4 N4 L4 c4 uStar1 uStar2 uStar3 uStar4; ring
  have hsos : 0 ≤ (27 / 10 : ℝ) * ((1 : ℝ) * (u1 - uStar1) + (-1 / 3 : ℝ) * (u2 - uStar2) + (6 / 25 : ℝ)) ^ 2 +
      (24 / 25 : ℝ) * ((1 : ℝ) * (u2 - uStar2) + (-3 / 8 : ℝ) * (u3 - uStar3) + (9 / 40 : ℝ)) ^ 2 +
      (117 / 200 : ℝ) * ((1 : ℝ) * (u3 - uStar3) + (-8 / 13 : ℝ) * (u4 - uStar4) + (9 / 65 : ℝ)) ^ 2 +
      (162 / 325 : ℝ) * ((1 : ℝ) * (u4 - uStar4) + (1553 / 1620 : ℝ)) ^ 2 +
      (78127 / 2025000 : ℝ) * ((1 : ℝ)) ^ 2 := by positivity
  nlinarith

private lemma slemma_denom_ge (u1 u2 u3 u4 : ℝ) (h : inOmega4 u1 u2 u3 u4) :
    0 ≤ (4 / 5 : ℝ) - ((9 / 2 : ℝ) * (u1 - uStar1) + (-1 / 2 : ℝ) * (u4 - uStar4)) := by
  have hE : 0 ≤ E4 u1 u2 u3 u4 := h
  have hid : (4 / 5 : ℝ) - ((9 / 2 : ℝ) * (u1 - uStar1) + (-1 / 2 : ℝ) * (u4 - uStar4)) - (409 / 100 : ℝ) * E4 u1 u2 u3 u4 =
      (1227 / 200 : ℝ) * ((1 : ℝ) * (u1 - uStar1) + (-1 / 3 : ℝ) * (u2 - uStar2) + (-1296 / 10225 : ℝ)) ^ 2 +
      (818 / 375 : ℝ) * ((1 : ℝ) * (u2 - uStar2) + (-3 / 8 : ℝ) * (u3 - uStar3) + (-243 / 2045 : ℝ)) ^ 2 +
      (5317 / 4000 : ℝ) * ((1 : ℝ) * (u3 - uStar3) + (-8 / 13 : ℝ) * (u4 - uStar4) + (-1944 / 26585 : ℝ)) ^ 2 +
      (3681 / 3250 : ℝ) * ((1 : ℝ) * (u4 - uStar4) + (48 / 2045 : ℝ)) ^ 2 +
      (54379 / 6390625 : ℝ) * ((1 : ℝ)) ^ 2 := by
    unfold E4 N4 L4 c4 uStar1 uStar2 uStar3 uStar4; ring
  have hsos : 0 ≤ (1227 / 200 : ℝ) * ((1 : ℝ) * (u1 - uStar1) + (-1 / 3 : ℝ) * (u2 - uStar2) + (-1296 / 10225 : ℝ)) ^ 2 +
      (818 / 375 : ℝ) * ((1 : ℝ) * (u2 - uStar2) + (-3 / 8 : ℝ) * (u3 - uStar3) + (-243 / 2045 : ℝ)) ^ 2 +
      (5317 / 4000 : ℝ) * ((1 : ℝ) * (u3 - uStar3) + (-8 / 13 : ℝ) * (u4 - uStar4) + (-1944 / 26585 : ℝ)) ^ 2 +
      (3681 / 3250 : ℝ) * ((1 : ℝ) * (u4 - uStar4) + (48 / 2045 : ℝ)) ^ 2 +
      (54379 / 6390625 : ℝ) * ((1 : ℝ)) ^ 2 := by positivity
  nlinarith

theorem omega4_denom_ge (u1 u2 u3 u4 : ℝ) (h : inOmega4 u1 u2 u3 u4) :
    (1 / 5 : ℝ) ≤ L4 u1 u2 u3 u4 := by
  have h1 := slemma_denom_ge u1 u2 u3 u4 h
  unfold L4 uStar1 uStar4 at *
  linarith

theorem omega4_subset_safe (u1 u2 u3 u4 : ℝ) (h : inOmega4 u1 u2 u3 u4) :
    inSafe4 u1 u2 u3 u4 := by
  have h0u := slemma_e04_le u1 u2 u3 u4 h
  have h0l := slemma_e04_ge u1 u2 u3 u4 h
  have h1u := slemma_e01_le u1 u2 u3 u4 h
  have h1l := slemma_e01_ge u1 u2 u3 u4 h
  have h2u := slemma_e12_le u1 u2 u3 u4 h
  have h2l := slemma_e12_ge u1 u2 u3 u4 h
  have h3u := slemma_e23_le u1 u2 u3 u4 h
  have h3l := slemma_e23_ge u1 u2 u3 u4 h
  have h4u := slemma_e34_le u1 u2 u3 u4 h
  have h4l := slemma_e34_ge u1 u2 u3 u4 h
  unfold inSafe4 gmax uStar1 uStar2 uStar3 uStar4 at *
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
          abs_le.mpr ⟨by linarith, by linarith⟩,
          abs_le.mpr ⟨by linarith, by linarith⟩,
          abs_le.mpr ⟨by linarith, by linarith⟩,
          abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem omega4_iff_sublevel (u1 u2 u3 u4 : ℝ) :
    inOmega4 u1 u2 u3 u4 ↔ 0 < L4 u1 u2 u3 u4 ∧ V4 u1 u2 u3 u4 ≤ c4 := by
  constructor
  · intro h
    have hL : 0 < L4 u1 u2 u3 u4 := by linarith [omega4_denom_ge u1 u2 u3 u4 h]
    refine ⟨hL, ?_⟩
    unfold V4
    rw [div_le_iff₀ hL]
    unfold inOmega4 E4 at h
    linarith
  · rintro ⟨hL, hV⟩
    unfold V4 at hV
    rw [div_le_iff₀ hL] at hV
    unfold inOmega4 E4
    linarith

/-! ### 4. Equilibrium Trig Constant Bounds (`|sin d* - sr| ≤ 1/10000`, `|cos d* - cr| ≤ 1/10000`) -/

private lemma sin_bound_of_fp (n : ℤ) (a sr : ℝ) (ha : a = (n : ℝ) / SCALER)
    (hlo : sr - 1 / 10000 ≤ (sinLo n : ℝ) / SCALER)
    (hhi : (sinHi n : ℝ) / SCALER ≤ sr + 1 / 10000) :
    |Real.sin a - sr| ≤ 1 / 10000 := by
  rw [ha, abs_le]
  have h1 := sinLo_le_sin n
  have h2 := sin_le_sinHi n
  constructor <;> linarith

private lemma cos_bound_of_fp (n : ℤ) (hn : 0 ≤ n) (a cr : ℝ) (ha : Real.cos a = Real.cos ((n : ℝ) / SCALER))
    (hlo : cr - 1 / 10000 ≤ (cosLoNonneg n : ℝ) / SCALER)
    (hhi : (cosHiNonneg n : ℝ) / SCALER ≤ cr + 1 / 10000) :
    |Real.cos a - cr| ≤ 1 / 10000 := by
  rw [ha, abs_le]
  have h1 := cosLoNonneg_le_cos hn
  have h2 := cos_le_cosHiNonneg hn
  constructor <;> linarith

private lemma hs_d0 : |Real.sin (9 / 10 : ℝ) - (7833 / 10000 : ℝ)| ≤ 1 / 10000 :=
  sin_bound_of_fp 900000 (9 / 10 : ℝ) (7833 / 10000 : ℝ) (by unfold SCALER SCALE; norm_num)
    (by unfold sinLo sinLoNonneg sinHiNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold sinHi sinHiNonneg sinLoNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma hc_d0 : |Real.cos (9 / 10 : ℝ) - (777 / 1250 : ℝ)| ≤ 1 / 10000 :=
  cos_bound_of_fp 900000 (by norm_num) (9 / 10 : ℝ) (777 / 1250 : ℝ) (by unfold SCALER SCALE; norm_num)
    (by unfold cosLoNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold cosHiNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma hs_d1 : |Real.sin (1 / 2 : ℝ) - (2397 / 5000 : ℝ)| ≤ 1 / 10000 :=
  sin_bound_of_fp 500000 (1 / 2 : ℝ) (2397 / 5000 : ℝ) (by unfold SCALER SCALE; norm_num)
    (by unfold sinLo sinLoNonneg sinHiNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold sinHi sinHiNonneg sinLoNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma hc_d1 : |Real.cos (1 / 2 : ℝ) - (1097 / 1250 : ℝ)| ≤ 1 / 10000 :=
  cos_bound_of_fp 500000 (by norm_num) (1 / 2 : ℝ) (1097 / 1250 : ℝ) (by unfold SCALER SCALE; norm_num)
    (by unfold cosLoNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold cosHiNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma hs_d2 : |Real.sin (3 / 10 : ℝ) - (591 / 2000 : ℝ)| ≤ 1 / 10000 :=
  sin_bound_of_fp 300000 (3 / 10 : ℝ) (591 / 2000 : ℝ) (by unfold SCALER SCALE; norm_num)
    (by unfold sinLo sinLoNonneg sinHiNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold sinHi sinHiNonneg sinLoNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma hc_d2 : |Real.cos (3 / 10 : ℝ) - (9553 / 10000 : ℝ)| ≤ 1 / 10000 :=
  cos_bound_of_fp 300000 (by norm_num) (3 / 10 : ℝ) (9553 / 10000 : ℝ) (by unfold SCALER SCALE; norm_num)
    (by unfold cosLoNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold cosHiNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma hs_d4 : |Real.sin (-1 / 5 : ℝ) - (-1987 / 10000 : ℝ)| ≤ 1 / 10000 :=
  sin_bound_of_fp (-200000) (-1 / 5 : ℝ) (-1987 / 10000 : ℝ) (by unfold SCALER SCALE; norm_num)
    (by unfold sinLo sinLoNonneg sinHiNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold sinHi sinHiNonneg sinLoNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma hc_d4 : |Real.cos (-1 / 5 : ℝ) - (9801 / 10000 : ℝ)| ≤ 1 / 10000 :=
  cos_bound_of_fp 200000 (by norm_num) (-1 / 5 : ℝ) (9801 / 10000 : ℝ) (by rw [show (-1 / 5 : ℝ) = -(1 / 5 : ℝ) by norm_num, Real.cos_neg]; unfold SCALER SCALE; norm_num)
    (by unfold cosLoNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold cosHiNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma eval_E4_int_poly (z1 z2 z3 z4 : ℝ) :
    evalPolyList z1 z2 z3 z4 E4_int_poly = (50 : ℝ) * E4 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4) := by
  simp only [E4_int_poly, evalPolyList, mon4]
  unfold E4 N4 L4 c4 uStar1 uStar2 uStar3 uStar4
  ring

private def wRows_0 : List (Fin 34) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]
private def wChunkList_0 : List (Exp4 × ℤ) := [
  ((0, 0, 0, 2), 411345990720), ((0, 0, 0, 3), 217707144480), ((0, 0, 0, 4), -164566848880), ((0, 0, 1, 1), -596910948480),
  ((0, 0, 1, 2), -249045269760), ((0, 0, 1, 3), 202488555360), ((0, 0, 2, 0), 453174704640), ((0, 0, 2, 1), 178893771840),
  ((0, 0, 2, 2), -187890353280), ((0, 0, 3, 0), 43486329600), ((0, 0, 3, 1), 40253691520), ((0, 0, 4, 0), -35190662080),
  ((0, 1, 0, 1), 192875417280), ((0, 1, 0, 2), -190967938560), ((0, 1, 0, 3), 97093008880), ((0, 1, 1, 0), -814014915840),
  ((0, 1, 1, 1), 1207100160), ((0, 1, 1, 2), -66549978432), ((0, 1, 2, 0), -347867956800), ((0, 1, 2, 1), 129370953600),
  ((0, 1, 3, 0), 54081986560), ((0, 2, 0, 0), 857043472320), ((0, 2, 0, 1), 314438055120), ((0, 2, 0, 2), 24630984000),
  ((0, 2, 1, 0), 311021172000), ((0, 2, 1, 1), -189689171112), ((0, 2, 2, 0), -112373241120), ((0, 3, 0, 0), -375525372600),
  ((0, 3, 0, 1), 130433325400), ((0, 3, 1, 0), 96260342080), ((0, 4, 0, 0), -162771756280), ((1, 0, 0, 1), 361287460800),
  ((1, 0, 0, 2), -365140722240), ((1, 0, 0, 3), -213446631440), ((1, 0, 1, 0), 319247510400), ((1, 0, 1, 1), 921383789760),
  ((1, 0, 1, 2), 207189399312), ((1, 0, 2, 0), -481894721280), ((1, 0, 2, 1), -77305552128), ((1, 0, 3, 0), 24973580800),
  ((1, 1, 0, 0), -1893677486400), ((1, 1, 0, 1), -1223971687680), ((1, 1, 0, 2), -514465900704), ((1, 1, 0, 3), 57953866740),
  ((1, 1, 1, 0), 1639124202240), ((1, 1, 1, 1), 641307013200), ((1, 1, 1, 2), 45099776880), ((1, 1, 2, 0), -229499790912),
  ((1, 1, 2, 1), 19415770560), ((1, 1, 3, 0), -65287334280), ((1, 2, 0, 0), -1462117319460), ((1, 2, 0, 1), -505745633232),
  ((1, 2, 0, 2), -419532589224), ((1, 2, 1, 0), 570229468704), ((1, 2, 1, 1), 166567708080), ((1, 2, 2, 0), 48144847968),
  ((1, 3, 0, 0), -341985317940), ((1, 3, 0, 1), 122376587340), ((1, 3, 1, 0), -24910042500), ((1, 4, 0, 0), -205501171680),
  ((2, 0, 0, 0), 1459193400000), ((2, 0, 0, 1), -378288174600), ((2, 0, 0, 2), 241551563760), ((2, 0, 0, 3), 125196051960),
  ((2, 0, 1, 0), -1034999305200), ((2, 0, 1, 1), -44059161888), ((2, 0, 1, 2), -96757239096), ((2, 0, 2, 0), -70693988400),
  ((2, 0, 2, 1), 148107549240), ((2, 0, 3, 0), 26327012040), ((2, 1, 0, 0), 4549610847600), ((2, 1, 0, 1), 132529006260),
  ((2, 1, 0, 2), 538127416512), ((2, 1, 1, 0), -576266710320), ((2, 1, 1, 1), -126533877120), ((2, 1, 2, 0), 248577634368),
  ((2, 2, 0, 0), 2045328841440), ((2, 2, 0, 1), -124324229232), ((2, 2, 1, 0), -31024185696), ((2, 3, 0, 0), 666081553200),
  ((3, 0, 0, 0), -3055074498000), ((3, 0, 0, 1), -85936932900), ((3, 0, 0, 2), -453150189240), ((3, 0, 1, 0), 308183580600),
  ((3, 0, 1, 1), -102318392400), ((3, 0, 2, 0), -156709084560), ((3, 1, 0, 0), -2056373874800), ((3, 1, 0, 1), 278500761000),
  ((3, 1, 1, 0), 345196590480), ((3, 2, 0, 0), -309432318720), ((4, 0, 0, 0), 1740682944000), ((4, 0, 0, 1), 103630247700),
  ((4, 0, 1, 0), 299349225000), ((4, 1, 0, 0), -445676553000), ((5, 0, 0, 0), 67788630000)
]
set_option maxHeartbeats 800000 in
set_option maxRecDepth 2500 in
private lemma hwChunk_0 : (zeroTree.insertQuadFormRows 1 W_mat mons3 wRows_0).toList = wChunkList_0 := by decide

private def wRows_1 : List (Fin 34) := [⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩]
private def wChunkList_1 : List (Exp4 × ℤ) := [
  ((0, 0, 2, 1), 47362885920), ((0, 0, 2, 2), 140288823360), ((0, 0, 2, 3), 28169212960), ((0, 0, 3, 0), 43486329600),
  ((0, 0, 3, 1), -185001154240), ((0, 0, 3, 2), -84645193920), ((0, 0, 4, 0), 194129337920), ((0, 0, 4, 1), 38664222240),
  ((0, 0, 5, 0), -13764297120), ((0, 1, 0, 2), -189479969280), ((0, 1, 0, 3), -89171495560), ((0, 1, 0, 4), 70551403440),
  ((0, 1, 1, 1), 158472733440), ((0, 1, 1, 2), -101822652288), ((0, 1, 1, 3), -59882917920), ((0, 1, 2, 0), -347867956800),
  ((0, 1, 2, 1), -5197046400), ((0, 1, 2, 2), 72390392928), ((0, 1, 3, 0), -298466013440), ((0, 1, 3, 1), 18314191980),
  ((0, 1, 4, 0), 36545238240), ((0, 2, 0, 1), 314438055120), ((0, 2, 0, 2), 422286984000), ((0, 2, 0, 3), -10383975280),
  ((0, 2, 1, 0), 311021172000), ((0, 2, 1, 1), -324257171112), ((0, 2, 1, 2), -66479859432), ((0, 2, 2, 0), 667324138320),
  ((0, 2, 2, 1), -111054692448), ((0, 2, 3, 0), -57756131160), ((0, 3, 0, 0), -375525372600), ((0, 3, 0, 1), -183558674600),
  ((0, 3, 0, 2), 96020324960), ((0, 3, 1, 0), -451083657920), ((0, 3, 1, 1), 112837318020), ((0, 3, 2, 0), 193396155120),
  ((0, 4, 0, 0), 447824243720), ((0, 4, 0, 1), -139134602880), ((0, 4, 1, 0), -161695260720), ((0, 5, 0, 0), 249623216640),
  ((1, 0, 0, 2), -417812361120), ((1, 0, 0, 3), -166069315720), ((1, 0, 0, 4), 283236376920), ((1, 0, 1, 1), 751511859840),
  ((1, 0, 1, 2), 172650266208), ((1, 0, 1, 3), -668282086080), ((1, 0, 2, 0), -481894721280), ((1, 0, 2, 1), -63697552128),
  ((1, 0, 2, 2), 835952916960), ((1, 0, 3, 0), -271630419200), ((1, 0, 3, 1), -548643857580), ((1, 0, 4, 0), 304466379840),
  ((1, 1, 0, 1), -853527843840), ((1, 1, 0, 2), 250925049648), ((1, 1, 0, 3), -78384266520), ((1, 1, 1, 0), 901840101120),
  ((1, 1, 1, 1), -249304789440), ((1, 1, 1, 2), 80103107520), ((1, 1, 2, 0), 413082156816), ((1, 1, 2, 1), 82210852800),
  ((1, 1, 3, 0), -556222002840), ((1, 2, 0, 0), 253843560180), ((1, 2, 0, 1), 252265775076), ((1, 2, 0, 2), 259198232328),
  ((1, 2, 1, 0), -705445898472), ((1, 2, 1, 1), -259581459600), ((1, 2, 2, 0), 513879391872), ((1, 3, 0, 0), -67711105980),
  ((1, 3, 0, 1), 54145762020), ((1, 3, 1, 0), -350166127500), ((1, 4, 0, 0), -181561171680), ((2, 0, 0, 1), -175152058200),
  ((2, 0, 0, 2), 922365187920), ((2, 0, 0, 3), 191220051960), ((2, 0, 1, 0), -348023768400), ((2, 0, 1, 1), -1685481580944),
  ((2, 0, 1, 2), -392594478192), ((2, 0, 2, 0), 1068810674400), ((2, 0, 2, 1), -21121352280), ((2, 0, 3, 0), 207886024080),
  ((2, 1, 0, 1), 478286802504), ((2, 1, 0, 2), 310823416512), ((2, 1, 1, 0), -545657884128), ((2, 1, 1, 1), -567815754240),
  ((2, 1, 2, 0), 131072451552), ((2, 2, 0, 0), -471719789640), ((2, 2, 0, 1), -290310343848), ((2, 2, 1, 0), 168041721456),
  ((2, 3, 0, 0), -35131223400), ((3, 0, 0, 1), 23938355700), ((3, 0, 0, 2), -436014189240), ((3, 0, 1, 0), 469975860200),
  ((3, 0, 1, 1), 1084343215200), ((3, 0, 2, 0), -959294169120), ((3, 1, 0, 1), -22639239000), ((3, 1, 1, 0), 157708590480),
  ((3, 2, 0, 0), 30251840640), ((4, 0, 0, 1), -13549752300), ((4, 0, 1, 0), 143109225000)
]
set_option maxHeartbeats 800000 in
set_option maxRecDepth 2500 in
private lemma hwChunk_1 : (zeroTree.insertQuadFormRows 1 W_mat mons3 wRows_1).toList = wChunkList_1 := by decide

private def wRows_2 : List (Fin 34) := [⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩]
private def wChunkList_2 : List (Exp4 × ℤ) := [
  ((0, 0, 0, 3), 217707144480), ((0, 0, 0, 4), 395125151120), ((0, 0, 0, 5), -47186522880), ((0, 0, 1, 2), -249045269760),
  ((0, 0, 1, 3), -662879444640), ((0, 0, 1, 4), -103209120), ((0, 0, 2, 1), 131530885920), ((0, 0, 2, 2), 605405646720),
  ((0, 0, 2, 3), -11197574080), ((0, 0, 3, 1), -185001154240), ((0, 0, 3, 2), 12653612160), ((0, 0, 4, 1), -15263777760),
  ((0, 1, 0, 2), -1487969280), ((0, 1, 0, 3), -89171495560), ((0, 1, 0, 4), -82412596560), ((0, 1, 1, 1), -157265633280),
  ((0, 1, 1, 2), -101822652288), ((0, 1, 1, 3), 130629082080), ((0, 1, 2, 1), 109651651200), ((0, 1, 2, 2), -51279738048),
  ((0, 1, 3, 1), 42392730660), ((0, 2, 0, 2), 59691492000), ((0, 2, 0, 3), -15649987640), ((0, 2, 1, 1), -62725723704),
  ((0, 2, 1, 2), -57927906288), ((0, 2, 2, 1), -6280673112), ((0, 3, 0, 2), 28228162480), ((0, 3, 1, 1), -34711560660),
  ((1, 0, 0, 2), 52671638880), ((1, 0, 0, 3), -166069315720), ((1, 0, 0, 4), 165048376920), ((1, 0, 1, 1), 169871929920),
  ((1, 0, 1, 2), 172650266208), ((1, 0, 1, 3), -239882086080), ((1, 0, 2, 1), -175120517376), ((1, 0, 2, 2), 320337944640),
  ((1, 0, 3, 1), -206149285860), ((1, 1, 0, 2), -57237475176), ((1, 1, 0, 3), -85434133260), ((1, 1, 1, 1), 406771802640),
  ((1, 1, 1, 2), 102547553760), ((1, 1, 2, 1), 37307770560), ((1, 2, 0, 2), -200040589224), ((1, 2, 1, 1), 298867708080),
  ((2, 0, 0, 2), -36197624160), ((2, 0, 0, 3), 143544103920), ((2, 0, 0, 4), -208200143760), ((2, 0, 1, 1), -163958371416),
  ((2, 0, 1, 2), 46411043616), ((2, 0, 1, 3), 603644039040), ((2, 0, 2, 0), 113943337200), ((2, 0, 2, 1), 111178647720),
  ((2, 0, 2, 2), -845943911280), ((2, 0, 3, 0), 103691012040), ((2, 0, 3, 1), 632828199360), ((2, 0, 4, 0), -263593668240),
  ((2, 1, 0, 1), 73574802504), ((2, 1, 0, 2), -92196875232), ((2, 1, 0, 3), -19112311680), ((2, 1, 1, 0), -581884128),
  ((2, 1, 1, 1), -89267754240), ((2, 1, 1, 2), 127336992552), ((2, 1, 2, 0), -50294365632), ((2, 1, 2, 1), -336842426088),
  ((2, 1, 3, 0), 554600499600), ((2, 2, 0, 0), -117155789640), ((2, 2, 0, 1), -62080229232), ((2, 2, 0, 2), -49452012720),
  ((2, 2, 1, 0), 84895814304), ((2, 2, 1, 1), 67394253276), ((2, 2, 2, 0), -602110485720), ((2, 3, 0, 0), -35131223400),
  ((2, 3, 0, 1), -32194323000), ((2, 3, 1, 0), 334103925120), ((2, 4, 0, 0), -79148839560), ((3, 0, 0, 1), -109875288600),
  ((3, 0, 0, 2), -404874567720), ((3, 0, 0, 3), -208143628560), ((3, 0, 1, 0), -161792279600), ((3, 0, 1, 1), 928594430400),
  ((3, 0, 1, 2), 353534171760), ((3, 0, 2, 0), -959294169120), ((3, 0, 2, 1), -241096539600), ((3, 0, 3, 0), -160167941640),
  ((3, 1, 0, 0), 286371062600), ((3, 1, 0, 1), -227368858500), ((3, 1, 0, 2), -118279042560), ((3, 1, 1, 0), 334716885720),
  ((3, 1, 1, 1), 494305149240), ((3, 1, 2, 0), 65416247820), ((3, 2, 0, 0), 258323681280), ((3, 2, 0, 1), -69329621340),
  ((3, 2, 1, 0), -270759489840), ((3, 3, 0, 0), 262080135660), ((4, 0, 0, 0), -128712528000), ((4, 0, 0, 1), 90080495400),
  ((4, 0, 0, 2), 522428347560), ((4, 0, 1, 0), 442458450000), ((4, 0, 1, 1), -1157387318325), ((4, 0, 2, 0), 1497879565140),
  ((4, 1, 0, 0), -445676553000), ((4, 1, 0, 1), 92047117050), ((4, 1, 1, 0), -851020819740), ((4, 2, 0, 0), 81970961940),
  ((5, 0, 0, 0), 67788630000), ((5, 0, 0, 1), 98735830200), ((5, 0, 1, 0), -388288328400), ((5, 1, 0, 0), 69966369900),
  ((6, 0, 0, 0), 100117825500)
]
set_option maxHeartbeats 800000 in
set_option maxRecDepth 2500 in
private lemma hwChunk_2 : (zeroTree.insertQuadFormRows 1 W_mat mons3 wRows_2).toList = wChunkList_2 := by decide

private def wRows_3 : List (Fin 34) := [⟨18, by decide⟩, ⟨19, by decide⟩, ⟨20, by decide⟩, ⟨21, by decide⟩, ⟨22, by decide⟩, ⟨23, by decide⟩]
private def wChunkList_3 : List (Exp4 × ℤ) := [
  ((1, 0, 0, 3), -68293315720), ((1, 0, 0, 4), 165048376920), ((1, 0, 0, 5), 87205023360), ((1, 0, 1, 2), 110910266208),
  ((1, 0, 1, 3), -239882086080), ((1, 0, 1, 4), -159383896560), ((1, 0, 2, 1), 41870965248), ((1, 0, 2, 2), 426452916960),
  ((1, 0, 2, 3), 173954143440), ((1, 0, 3, 0), 62508790400), ((1, 0, 3, 1), -293858571720), ((1, 0, 3, 2), -81120498480),
  ((1, 0, 4, 0), 106369189920), ((1, 0, 4, 1), 13915419840), ((1, 0, 5, 0), 13257347040), ((1, 1, 0, 2), -424182950352),
  ((1, 1, 0, 3), -178176266520), ((1, 1, 0, 4), -58906615320), ((1, 1, 1, 1), 36923407920), ((1, 1, 1, 2), 28947107520),
  ((1, 1, 1, 3), -32573257920), ((1, 1, 2, 0), -182159895456), ((1, 1, 2, 1), 95303082240), ((1, 1, 2, 2), -1543421880),
  ((1, 1, 3, 0), -253046668560), ((1, 1, 3, 1), -75308496480), ((1, 1, 4, 0), -86825445840), ((1, 2, 0, 1), 132309183384),
  ((1, 2, 0, 2), 122362232328), ((1, 2, 0, 3), 15867716760), ((1, 2, 1, 0), 208254734352), ((1, 2, 1, 1), 127242832320),
  ((1, 2, 1, 2), -622445040), ((1, 2, 2, 0), 180470543904), ((1, 2, 2, 1), 86748308640), ((1, 2, 3, 0), 113700678840),
  ((1, 3, 0, 0), -354739105980), ((1, 3, 0, 1), -198010825320), ((1, 3, 0, 2), 163864751400), ((1, 3, 1, 0), -40244085000),
  ((1, 3, 1, 1), -232294096440), ((1, 3, 2, 0), -119638387260), ((1, 4, 0, 0), -181561171680), ((1, 4, 0, 1), 39125623320),
  ((1, 4, 1, 0), 87131381400), ((1, 5, 0, 0), -158994485370), ((2, 0, 0, 2), 277749187920), ((2, 0, 0, 3), 191220051960),
  ((2, 0, 0, 4), 309407856240), ((2, 0, 1, 1), 119899209528), ((2, 0, 1, 2), -392594478192), ((2, 0, 1, 3), -108507960960),
  ((2, 0, 2, 0), -31712662800), ((2, 0, 2, 1), 37411098480), ((2, 0, 2, 2), 370470133080), ((2, 0, 3, 0), 104195012040),
  ((2, 0, 3, 1), -51855800640), ((2, 0, 4, 0), 283246331760), ((2, 1, 0, 1), -419332598748), ((2, 1, 0, 2), 638927416512),
  ((2, 1, 0, 3), -123944311680), ((2, 1, 1, 0), -30026942064), ((2, 1, 1, 1), -244484815680), ((2, 1, 1, 2), -176801343264),
  ((2, 1, 2, 0), 316617634368), ((2, 1, 2, 1), -186875234784), ((2, 1, 3, 0), -78675500400), ((2, 2, 0, 0), 610116210360),
  ((2, 2, 0, 1), -543652229232), ((2, 2, 0, 2), 263375980920), ((2, 2, 1, 0), 257011814304), ((2, 2, 1, 1), 342195004368),
  ((2, 2, 2, 0), 54812271420), ((2, 3, 0, 0), 829228776600), ((2, 3, 0, 1), -370378323000), ((2, 3, 1, 0), 175343925120),
  ((2, 4, 0, 0), 789243160440), ((3, 0, 0, 2), -453150189240), ((3, 0, 0, 3), -186097814280), ((3, 0, 1, 1), -102318392400),
  ((3, 0, 1, 2), 280965447840), ((3, 0, 2, 0), -156709084560), ((3, 0, 2, 1), -205251026400), ((3, 0, 3, 0), -182395970820),
  ((3, 1, 0, 1), 483230380500), ((3, 1, 0, 2), -69780695040), ((3, 1, 1, 0), 168188295240), ((3, 1, 1, 1), 474678861930),
  ((3, 1, 2, 0), 144578831880), ((3, 2, 0, 0), -537504159360), ((3, 2, 0, 1), -102499747560), ((3, 2, 1, 0), -323138326560),
  ((3, 3, 0, 0), 267876067830), ((4, 0, 0, 2), -18127826220), ((4, 0, 1, 1), 10852227225), ((4, 0, 2, 0), 71311782570),
  ((4, 1, 0, 1), -20557627650), ((4, 1, 1, 0), -39233606580), ((4, 2, 0, 0), -129870519030)
]
set_option maxHeartbeats 800000 in
set_option maxRecDepth 2500 in
private lemma hwChunk_3 : (zeroTree.insertQuadFormRows 1 W_mat mons3 wRows_3).toList = wChunkList_3 := by decide

private def wRows_4 : List (Fin 34) := [⟨24, by decide⟩, ⟨25, by decide⟩, ⟨26, by decide⟩, ⟨27, by decide⟩, ⟨28, by decide⟩, ⟨29, by decide⟩]
private def wChunkList_4 : List (Exp4 × ℤ) := [
  ((0, 1, 0, 3), 97812504440), ((0, 1, 0, 4), -82412596560), ((0, 1, 0, 5), -51945768000), ((0, 1, 1, 2), -115934652288),
  ((0, 1, 1, 3), 130629082080), ((0, 1, 1, 4), -37419918480), ((0, 1, 2, 1), 97083302400), ((0, 1, 2, 2), -83345607072),
  ((0, 1, 2, 3), 50372637840), ((0, 1, 3, 0), 1714993280), ((0, 1, 3, 1), 52025461320), ((0, 1, 3, 2), -197758537200),
  ((0, 1, 4, 0), 29738619120), ((0, 1, 4, 1), 124269616800), ((0, 1, 5, 0), -88796302560), ((0, 2, 0, 2), 24630984000),
  ((0, 2, 0, 3), -41127975280), ((0, 2, 0, 4), 381471617520), ((0, 2, 1, 1), -189689171112), ((0, 2, 1, 2), -27151812576),
  ((0, 2, 1, 3), -260879949120), ((0, 2, 2, 0), -112373241120), ((0, 2, 2, 1), -150618692448), ((0, 2, 2, 2), 484533390600),
  ((0, 2, 3, 0), -2384087440), ((0, 2, 3, 1), -213887761920), ((0, 2, 4, 0), 295103245920), ((0, 3, 0, 1), 130433325400),
  ((0, 3, 0, 2), 124248487440), ((0, 3, 0, 3), -306558008820), ((0, 3, 1, 0), 96260342080), ((0, 3, 1, 1), 78125757360),
  ((0, 3, 1, 2), 75747525000), ((0, 3, 2, 0), 193396155120), ((0, 3, 2, 1), -127860100200), ((0, 3, 3, 0), -234908605260),
  ((0, 4, 0, 0), -162771756280), ((0, 4, 0, 1), -139134602880), ((0, 4, 0, 2), 305348010660), ((0, 4, 1, 0), -161695260720),
  ((0, 4, 1, 1), 24118868340), ((0, 4, 2, 0), 358252534710), ((0, 5, 0, 0), 249623216640), ((0, 5, 0, 1), -174973347360),
  ((0, 5, 1, 0), -160420775760), ((0, 6, 0, 0), 214716578790), ((1, 1, 0, 2), -33045475176), ((1, 1, 0, 3), 14357866740),
  ((1, 1, 0, 4), -166541307660), ((1, 1, 1, 1), 197611802640), ((1, 1, 1, 2), 153703553760), ((1, 1, 1, 3), 140079371040),
  ((1, 1, 2, 0), -18881947728), ((1, 1, 2, 1), 24215541120), ((1, 1, 2, 2), -171278053128), ((1, 1, 3, 0), -303175334280),
  ((1, 1, 3, 1), -17116248240), ((1, 1, 4, 0), -100364722920), ((1, 2, 0, 1), -183703408308), ((1, 2, 0, 2), -482737178448),
  ((1, 2, 0, 3), 76602477840), ((1, 2, 1, 0), 206187367176), ((1, 2, 1, 1), 78611124240), ((1, 2, 1, 2), -157342756032),
  ((1, 2, 2, 0), 381553695936), ((1, 2, 2, 1), 229872246912), ((1, 2, 3, 0), 37328452560), ((1, 3, 0, 0), 80464894020),
  ((1, 3, 0, 1), 374533174680), ((1, 3, 0, 2), 163864751400), ((1, 3, 1, 0), -334832085000), ((1, 3, 1, 1), -232294096440),
  ((1, 3, 2, 0), -119638387260), ((1, 4, 0, 0), -205501171680), ((1, 4, 0, 1), 39125623320), ((1, 4, 1, 0), 87131381400),
  ((1, 5, 0, 0), -158994485370), ((2, 1, 0, 2), 159443708256), ((2, 1, 0, 3), 34543844160), ((2, 1, 1, 1), -292586938560),
  ((2, 1, 1, 2), -34976671632), ((2, 1, 2, 0), 113326817184), ((2, 1, 2, 1), -217421617392), ((2, 1, 3, 0), 487594249800),
  ((2, 2, 0, 1), 191097885384), ((2, 2, 0, 2), -49452012720), ((2, 2, 1, 0), -204890092848), ((2, 2, 1, 1), 67394253276),
  ((2, 2, 2, 0), -602110485720), ((2, 3, 0, 0), -163147223400), ((2, 3, 0, 1), -32194323000), ((2, 3, 1, 0), 334103925120),
  ((2, 4, 0, 0), -79148839560), ((3, 1, 0, 2), -48498347520), ((3, 1, 1, 1), 19626287310), ((3, 1, 2, 0), -79162584060),
  ((3, 2, 0, 1), 33170126220), ((3, 2, 1, 0), 52378836720), ((3, 3, 0, 0), -5795932170)
]
set_option maxHeartbeats 800000 in
set_option maxRecDepth 2500 in
private lemma hwChunk_4 : (zeroTree.insertQuadFormRows 1 W_mat mons3 wRows_4).toList = wChunkList_4 := by decide

private def wRows_5 : List (Fin 34) := [⟨30, by decide⟩, ⟨31, by decide⟩, ⟨32, by decide⟩, ⟨33, by decide⟩]
private def wChunkList_5 : List (Exp4 × ℤ) := [
  ((0, 0, 0, 4), -164566848880), ((0, 0, 0, 5), -47186522880), ((0, 0, 0, 6), 156434358360), ((0, 0, 1, 3), 202488555360),
  ((0, 0, 1, 4), -103209120), ((0, 0, 1, 5), -325360183680), ((0, 0, 2, 2), -187890353280), ((0, 0, 2, 3), 16971638880),
  ((0, 0, 2, 4), 567371367360), ((0, 0, 3, 1), 40253691520), ((0, 0, 3, 2), -71991581760), ((0, 0, 3, 3), -511522818240),
  ((0, 0, 4, 0), -35190662080), ((0, 0, 4, 1), 23400444480), ((0, 0, 4, 2), 452682951840), ((0, 0, 5, 0), -13764297120),
  ((0, 0, 5, 1), -212268087360), ((0, 0, 6, 0), 95054302560), ((0, 1, 0, 3), -719495560), ((0, 1, 0, 4), 70551403440),
  ((0, 1, 0, 5), -51945768000), ((0, 1, 1, 2), 49384673856), ((0, 1, 1, 3), -59882917920), ((0, 1, 1, 4), -37419918480),
  ((0, 1, 2, 1), 32287651200), ((0, 1, 2, 2), 104456261952), ((0, 1, 2, 3), 50372637840), ((0, 1, 3, 0), 52366993280),
  ((0, 1, 3, 1), 8681461320), ((0, 1, 3, 2), -197758537200), ((0, 1, 4, 0), 6806619120), ((0, 1, 4, 1), 124269616800),
  ((0, 1, 5, 0), -88796302560), ((0, 2, 0, 3), 15094012360), ((0, 2, 0, 4), 36007808760), ((0, 2, 1, 2), -97255953144),
  ((0, 2, 1, 3), -62903974560), ((0, 2, 2, 1), 33283326888), ((0, 2, 2, 2), 247842156240), ((0, 2, 3, 0), -55372043720),
  ((0, 2, 3, 1), -160115880960), ((0, 2, 4, 0), 69935622960), ((0, 3, 0, 3), 25493997060), ((0, 3, 1, 2), -112160895000),
  ((0, 3, 2, 1), 45693579960), ((0, 3, 3, 0), -32942868420), ((1, 0, 0, 3), -145153315720), ((1, 0, 0, 4), 283236376920),
  ((1, 0, 0, 5), 87205023360), ((1, 0, 1, 2), 96279133104), ((1, 0, 1, 3), -668282086080), ((1, 0, 1, 4), -159383896560),
  ((1, 0, 2, 1), -119176517376), ((1, 0, 2, 2), 729837944640), ((1, 0, 2, 3), 173954143440), ((1, 0, 3, 0), -37535209600),
  ((1, 0, 3, 1), -460934571720), ((1, 0, 3, 2), -81120498480), ((1, 0, 4, 0), 198097189920), ((1, 0, 4, 1), 13915419840),
  ((1, 0, 5, 0), 13257347040), ((1, 1, 0, 3), 57953866740), ((1, 1, 0, 4), 107634692340), ((1, 1, 1, 2), 45099776880),
  ((1, 1, 1, 3), -172652628960), ((1, 1, 2, 1), 19415770560), ((1, 1, 2, 2), 169734631248), ((1, 1, 3, 0), -65287334280),
  ((1, 1, 3, 1), -58192248240), ((1, 1, 4, 0), 13539277080), ((1, 2, 0, 3), -60734761080), ((1, 2, 1, 2), 156720310992),
  ((1, 2, 2, 1), -143123938272), ((1, 2, 3, 0), 76372226280), ((2, 0, 0, 3), 125196051960), ((2, 0, 0, 4), -208200143760),
  ((2, 0, 1, 2), -96757239096), ((2, 0, 1, 3), 603644039040), ((2, 0, 2, 1), 148107549240), ((2, 0, 2, 2), -845943911280),
  ((2, 0, 3, 0), 26327012040), ((2, 0, 3, 1), 632828199360), ((2, 0, 4, 0), -263593668240), ((2, 1, 0, 3), -53656155840),
  ((2, 1, 1, 2), 162313664184), ((2, 1, 2, 1), -119420808696), ((2, 1, 3, 0), 67006249800), ((3, 0, 0, 3), -22045814280),
  ((3, 0, 1, 2), 72568723920), ((3, 0, 2, 1), -35845513200), ((3, 0, 3, 0), 22228029180)
]
set_option maxHeartbeats 800000 in
set_option maxRecDepth 2500 in
private lemma hwChunk_5 : (zeroTree.insertQuadFormRows 1 W_mat mons3 wRows_5).toList = wChunkList_5 := by decide

private lemma hwRows_flatten : [wRows_0, wRows_1, wRows_2, wRows_3, wRows_4, wRows_5].flatten = List.finRange 34 := by decide

private def W_half0_list : List (Exp4 × ℤ) := [
  ((0, 0, 0, 2), 411345990720), ((0, 0, 0, 3), 435414288960), ((0, 0, 0, 4), 230558302240), ((0, 0, 0, 5), -47186522880),
  ((0, 0, 1, 1), -596910948480), ((0, 0, 1, 2), -498090539520), ((0, 0, 1, 3), -460390889280), ((0, 0, 1, 4), -103209120),
  ((0, 0, 2, 0), 453174704640), ((0, 0, 2, 1), 357787543680), ((0, 0, 2, 2), 557804116800), ((0, 0, 2, 3), 16971638880),
  ((0, 0, 3, 0), 86972659200), ((0, 0, 3, 1), -329748616960), ((0, 0, 3, 2), -71991581760), ((0, 0, 4, 0), 158938675840),
  ((0, 0, 4, 1), 23400444480), ((0, 0, 5, 0), -13764297120), ((0, 1, 0, 1), 192875417280), ((0, 1, 0, 2), -381935877120),
  ((0, 1, 0, 3), -81249982240), ((0, 1, 0, 4), -11861193120), ((0, 1, 1, 0), -814014915840), ((0, 1, 1, 1), 2414200320),
  ((0, 1, 1, 2), -270195283008), ((0, 1, 1, 3), 70746164160), ((0, 1, 2, 0), -695735913600), ((0, 1, 2, 1), 233825558400),
  ((0, 1, 2, 2), 21110654880), ((0, 1, 3, 0), -244384026880), ((0, 1, 3, 1), 60706922640), ((0, 1, 4, 0), 36545238240),
  ((0, 2, 0, 0), 857043472320), ((0, 2, 0, 1), 628876110240), ((0, 2, 0, 2), 506609460000), ((0, 2, 0, 3), -26033962920),
  ((0, 2, 1, 0), 622042344000), ((0, 2, 1, 1), -576672065928), ((0, 2, 1, 2), -124407765720), ((0, 2, 2, 0), 554950897200),
  ((0, 2, 2, 1), -117335365560), ((0, 2, 3, 0), -57756131160), ((0, 3, 0, 0), -751050745200), ((0, 3, 0, 1), -53125349200),
  ((0, 3, 0, 2), 124248487440), ((0, 3, 1, 0), -354823315840), ((0, 3, 1, 1), 78125757360), ((0, 3, 2, 0), 193396155120),
  ((0, 4, 0, 0), 285052487440), ((0, 4, 0, 1), -139134602880), ((0, 4, 1, 0), -161695260720), ((0, 5, 0, 0), 249623216640),
  ((1, 0, 0, 1), 361287460800), ((1, 0, 0, 2), -730281444480), ((1, 0, 0, 3), -545585262880), ((1, 0, 0, 4), 448284753840),
  ((1, 0, 1, 0), 319247510400), ((1, 0, 1, 1), 1842767579520), ((1, 0, 1, 2), 552489931728), ((1, 0, 1, 3), -908164172160),
  ((1, 0, 2, 0), -963789442560), ((1, 0, 2, 1), -316123621632), ((1, 0, 2, 2), 1156290861600), ((1, 0, 3, 0), -246656838400),
  ((1, 0, 3, 1), -754793143440), ((1, 0, 4, 0), 304466379840), ((1, 1, 0, 0), -1893677486400), ((1, 1, 0, 1), -2077499531520),
  ((1, 1, 0, 2), -320778326232), ((1, 1, 0, 3), -105864533040), ((1, 1, 1, 0), 2540964303360), ((1, 1, 1, 1), 798774026400),
  ((1, 1, 1, 2), 227750438160), ((1, 1, 2, 0), 183582365904), ((1, 1, 2, 1), 138934393920), ((1, 1, 3, 0), -621509337120),
  ((1, 2, 0, 0), -1208273759280), ((1, 2, 0, 1), -253479858156), ((1, 2, 0, 2), -360374946120), ((1, 2, 1, 0), -135216429768),
  ((1, 2, 1, 1), 205853956560), ((1, 2, 2, 0), 562024239840), ((1, 3, 0, 0), -409696423920), ((1, 3, 0, 1), 176522349360),
  ((1, 3, 1, 0), -375076170000), ((1, 4, 0, 0), -387062343360), ((2, 0, 0, 0), 1459193400000), ((2, 0, 0, 1), -553440232800),
  ((2, 0, 0, 2), 1127719127520), ((2, 0, 0, 3), 459960207840), ((2, 0, 0, 4), -208200143760), ((2, 0, 1, 0), -1383023073600),
  ((2, 0, 1, 1), -1893499114248), ((2, 0, 1, 2), -442940673672), ((2, 0, 1, 3), 603644039040), ((2, 0, 2, 0), 1112060023200),
  ((2, 0, 2, 1), 238164844680), ((2, 0, 2, 2), -845943911280), ((2, 0, 3, 0), 337904048160), ((2, 0, 3, 1), 632828199360),
  ((2, 0, 4, 0), -263593668240), ((2, 1, 0, 0), 4549610847600), ((2, 1, 0, 1), 684390611268), ((2, 1, 0, 2), 756753957792),
  ((2, 1, 0, 3), -19112311680), ((2, 1, 1, 0), -1122506478576), ((2, 1, 1, 1), -783617385600), ((2, 1, 1, 2), 127336992552),
  ((2, 1, 2, 0), 329355720288), ((2, 1, 2, 1), -336842426088), ((2, 1, 3, 0), 554600499600), ((2, 2, 0, 0), 1456453262160),
  ((2, 2, 0, 1), -476714802312), ((2, 2, 0, 2), -49452012720), ((2, 2, 1, 0), 221913350064), ((2, 2, 1, 1), 67394253276),
  ((2, 2, 2, 0), -602110485720), ((2, 3, 0, 0), 595819106400), ((2, 3, 0, 1), -32194323000), ((2, 3, 1, 0), 334103925120),
  ((2, 4, 0, 0), -79148839560), ((3, 0, 0, 0), -3055074498000), ((3, 0, 0, 1), -171873865800), ((3, 0, 0, 2), -1294038946200),
  ((3, 0, 0, 3), -208143628560), ((3, 0, 1, 0), 616367161200), ((3, 0, 1, 1), 1910619253200), ((3, 0, 1, 2), 353534171760),
  ((3, 0, 2, 0), -2075297422800), ((3, 0, 2, 1), -241096539600), ((3, 0, 3, 0), -160167941640), ((3, 1, 0, 0), -1770002812200),
  ((3, 1, 0, 1), 28492663500), ((3, 1, 0, 2), -118279042560), ((3, 1, 1, 0), 837622066680), ((3, 1, 1, 1), 494305149240),
  ((3, 1, 2, 0), 65416247820), ((3, 2, 0, 0), -20856796800), ((3, 2, 0, 1), -69329621340), ((3, 2, 1, 0), -270759489840),
  ((3, 3, 0, 0), 262080135660), ((4, 0, 0, 0), 1611970416000), ((4, 0, 0, 1), 180160990800), ((4, 0, 0, 2), 522428347560),
  ((4, 0, 1, 0), 884916900000), ((4, 0, 1, 1), -1157387318325), ((4, 0, 2, 0), 1497879565140), ((4, 1, 0, 0), -891353106000),
  ((4, 1, 0, 1), 92047117050), ((4, 1, 1, 0), -851020819740), ((4, 2, 0, 0), 81970961940), ((5, 0, 0, 0), 135577260000),
  ((5, 0, 0, 1), 98735830200), ((5, 0, 1, 0), -388288328400), ((5, 1, 0, 0), 69966369900), ((6, 0, 0, 0), 100117825500)
]
private def W_half1_list : List (Exp4 × ℤ) := [
  ((0, 0, 0, 4), -164566848880), ((0, 0, 0, 5), -47186522880), ((0, 0, 0, 6), 156434358360), ((0, 0, 1, 3), 202488555360),
  ((0, 0, 1, 4), -103209120), ((0, 0, 1, 5), -325360183680), ((0, 0, 2, 2), -187890353280), ((0, 0, 2, 3), 16971638880),
  ((0, 0, 2, 4), 567371367360), ((0, 0, 3, 1), 40253691520), ((0, 0, 3, 2), -71991581760), ((0, 0, 3, 3), -511522818240),
  ((0, 0, 4, 0), -35190662080), ((0, 0, 4, 1), 23400444480), ((0, 0, 4, 2), 452682951840), ((0, 0, 5, 0), -13764297120),
  ((0, 0, 5, 1), -212268087360), ((0, 0, 6, 0), 95054302560), ((0, 1, 0, 3), 97093008880), ((0, 1, 0, 4), -11861193120),
  ((0, 1, 0, 5), -103891536000), ((0, 1, 1, 2), -66549978432), ((0, 1, 1, 3), 70746164160), ((0, 1, 1, 4), -74839836960),
  ((0, 1, 2, 1), 129370953600), ((0, 1, 2, 2), 21110654880), ((0, 1, 2, 3), 100745275680), ((0, 1, 3, 0), 54081986560),
  ((0, 1, 3, 1), 60706922640), ((0, 1, 3, 2), -395517074400), ((0, 1, 4, 0), 36545238240), ((0, 1, 4, 1), 248539233600),
  ((0, 1, 5, 0), -177592605120), ((0, 2, 0, 2), 24630984000), ((0, 2, 0, 3), -26033962920), ((0, 2, 0, 4), 417479426280),
  ((0, 2, 1, 1), -189689171112), ((0, 2, 1, 2), -124407765720), ((0, 2, 1, 3), -323783923680), ((0, 2, 2, 0), -112373241120),
  ((0, 2, 2, 1), -117335365560), ((0, 2, 2, 2), 732375546840), ((0, 2, 3, 0), -57756131160), ((0, 2, 3, 1), -374003642880),
  ((0, 2, 4, 0), 365038868880), ((0, 3, 0, 1), 130433325400), ((0, 3, 0, 2), 124248487440), ((0, 3, 0, 3), -281064011760),
  ((0, 3, 1, 0), 96260342080), ((0, 3, 1, 1), 78125757360), ((0, 3, 1, 2), -36413370000), ((0, 3, 2, 0), 193396155120),
  ((0, 3, 2, 1), -82166520240), ((0, 3, 3, 0), -267851473680), ((0, 4, 0, 0), -162771756280), ((0, 4, 0, 1), -139134602880),
  ((0, 4, 0, 2), 305348010660), ((0, 4, 1, 0), -161695260720), ((0, 4, 1, 1), 24118868340), ((0, 4, 2, 0), 358252534710),
  ((0, 5, 0, 0), 249623216640), ((0, 5, 0, 1), -174973347360), ((0, 5, 1, 0), -160420775760), ((0, 6, 0, 0), 214716578790),
  ((1, 0, 0, 3), -213446631440), ((1, 0, 0, 4), 448284753840), ((1, 0, 0, 5), 174410046720), ((1, 0, 1, 2), 207189399312),
  ((1, 0, 1, 3), -908164172160), ((1, 0, 1, 4), -318767793120), ((1, 0, 2, 1), -77305552128), ((1, 0, 2, 2), 1156290861600),
  ((1, 0, 2, 3), 347908286880), ((1, 0, 3, 0), 24973580800), ((1, 0, 3, 1), -754793143440), ((1, 0, 3, 2), -162240996960),
  ((1, 0, 4, 0), 304466379840), ((1, 0, 4, 1), 27830839680), ((1, 0, 5, 0), 26514694080), ((1, 1, 0, 2), -457228425528),
  ((1, 1, 0, 3), -105864533040), ((1, 1, 0, 4), -117813230640), ((1, 1, 1, 1), 234535210560), ((1, 1, 1, 2), 227750438160),
  ((1, 1, 1, 3), -65146515840), ((1, 1, 2, 0), -201041843184), ((1, 1, 2, 1), 138934393920), ((1, 1, 2, 2), -3086843760),
  ((1, 1, 3, 0), -621509337120), ((1, 1, 3, 1), -150616992960), ((1, 1, 4, 0), -173650891680), ((1, 2, 0, 1), -51394224924),
  ((1, 2, 0, 2), -360374946120), ((1, 2, 0, 3), 31735433520), ((1, 2, 1, 0), 414442101528), ((1, 2, 1, 1), 205853956560),
  ((1, 2, 1, 2), -1244890080), ((1, 2, 2, 0), 562024239840), ((1, 2, 2, 1), 173496617280), ((1, 2, 3, 0), 227401357680),
  ((1, 3, 0, 0), -274274211960), ((1, 3, 0, 1), 176522349360), ((1, 3, 0, 2), 327729502800), ((1, 3, 1, 0), -375076170000),
  ((1, 3, 1, 1), -464588192880), ((1, 3, 2, 0), -239276774520), ((1, 4, 0, 0), -387062343360), ((1, 4, 0, 1), 78251246640),
  ((1, 4, 1, 0), 174262762800), ((1, 5, 0, 0), -317988970740), ((2, 0, 0, 2), 277749187920), ((2, 0, 0, 3), 316416103920),
  ((2, 0, 0, 4), 101207712480), ((2, 0, 1, 1), 119899209528), ((2, 0, 1, 2), -489351717288), ((2, 0, 1, 3), 495136078080),
  ((2, 0, 2, 0), -31712662800), ((2, 0, 2, 1), 185518647720), ((2, 0, 2, 2), -475473778200), ((2, 0, 3, 0), 130522024080),
  ((2, 0, 3, 1), 580972398720), ((2, 0, 4, 0), 19652663520), ((2, 1, 0, 1), -419332598748), ((2, 1, 0, 2), 798371124768),
  ((2, 1, 0, 3), -143056623360), ((2, 1, 1, 0), -30026942064), ((2, 1, 1, 1), -537071754240), ((2, 1, 1, 2), -49464350712),
  ((2, 1, 2, 0), 429944451552), ((2, 1, 2, 1), -523717660872), ((2, 1, 3, 0), 475924999200), ((2, 2, 0, 0), 610116210360),
  ((2, 2, 0, 1), -352554343848), ((2, 2, 0, 2), 213923968200), ((2, 2, 1, 0), 52121721456), ((2, 2, 1, 1), 409589257644),
  ((2, 2, 2, 0), -547298214300), ((2, 3, 0, 0), 666081553200), ((2, 3, 0, 1), -402572646000), ((2, 3, 1, 0), 509447850240),
  ((2, 4, 0, 0), 710094320880), ((3, 0, 0, 2), -453150189240), ((3, 0, 0, 3), -208143628560), ((3, 0, 1, 1), -102318392400),
  ((3, 0, 1, 2), 353534171760), ((3, 0, 2, 0), -156709084560), ((3, 0, 2, 1), -241096539600), ((3, 0, 3, 0), -160167941640),
  ((3, 1, 0, 1), 483230380500), ((3, 1, 0, 2), -118279042560), ((3, 1, 1, 0), 168188295240), ((3, 1, 1, 1), 494305149240),
  ((3, 1, 2, 0), 65416247820), ((3, 2, 0, 0), -537504159360), ((3, 2, 0, 1), -69329621340), ((3, 2, 1, 0), -270759489840),
  ((3, 3, 0, 0), 262080135660), ((4, 0, 0, 2), -18127826220), ((4, 0, 1, 1), 10852227225), ((4, 0, 2, 0), 71311782570),
  ((4, 1, 0, 1), -20557627650), ((4, 1, 1, 0), -39233606580), ((4, 2, 0, 0), -129870519030)
]
private def W_total_list : List (Exp4 × ℤ) := [
  ((0, 0, 0, 2), 411345990720), ((0, 0, 0, 3), 435414288960), ((0, 0, 0, 4), 65991453360), ((0, 0, 0, 5), -94373045760),
  ((0, 0, 0, 6), 156434358360), ((0, 0, 1, 1), -596910948480), ((0, 0, 1, 2), -498090539520), ((0, 0, 1, 3), -257902333920),
  ((0, 0, 1, 4), -206418240), ((0, 0, 1, 5), -325360183680), ((0, 0, 2, 0), 453174704640), ((0, 0, 2, 1), 357787543680),
  ((0, 0, 2, 2), 369913763520), ((0, 0, 2, 3), 33943277760), ((0, 0, 2, 4), 567371367360), ((0, 0, 3, 0), 86972659200),
  ((0, 0, 3, 1), -289494925440), ((0, 0, 3, 2), -143983163520), ((0, 0, 3, 3), -511522818240), ((0, 0, 4, 0), 123748013760),
  ((0, 0, 4, 1), 46800888960), ((0, 0, 4, 2), 452682951840), ((0, 0, 5, 0), -27528594240), ((0, 0, 5, 1), -212268087360),
  ((0, 0, 6, 0), 95054302560), ((0, 1, 0, 1), 192875417280), ((0, 1, 0, 2), -381935877120), ((0, 1, 0, 3), 15843026640),
  ((0, 1, 0, 4), -23722386240), ((0, 1, 0, 5), -103891536000), ((0, 1, 1, 0), -814014915840), ((0, 1, 1, 1), 2414200320),
  ((0, 1, 1, 2), -336745261440), ((0, 1, 1, 3), 141492328320), ((0, 1, 1, 4), -74839836960), ((0, 1, 2, 0), -695735913600),
  ((0, 1, 2, 1), 363196512000), ((0, 1, 2, 2), 42221309760), ((0, 1, 2, 3), 100745275680), ((0, 1, 3, 0), -190302040320),
  ((0, 1, 3, 1), 121413845280), ((0, 1, 3, 2), -395517074400), ((0, 1, 4, 0), 73090476480), ((0, 1, 4, 1), 248539233600),
  ((0, 1, 5, 0), -177592605120), ((0, 2, 0, 0), 857043472320), ((0, 2, 0, 1), 628876110240), ((0, 2, 0, 2), 531240444000),
  ((0, 2, 0, 3), -52067925840), ((0, 2, 0, 4), 417479426280), ((0, 2, 1, 0), 622042344000), ((0, 2, 1, 1), -766361237040),
  ((0, 2, 1, 2), -248815531440), ((0, 2, 1, 3), -323783923680), ((0, 2, 2, 0), 442577656080), ((0, 2, 2, 1), -234670731120),
  ((0, 2, 2, 2), 732375546840), ((0, 2, 3, 0), -115512262320), ((0, 2, 3, 1), -374003642880), ((0, 2, 4, 0), 365038868880),
  ((0, 3, 0, 0), -751050745200), ((0, 3, 0, 1), 77307976200), ((0, 3, 0, 2), 248496974880), ((0, 3, 0, 3), -281064011760),
  ((0, 3, 1, 0), -258562973760), ((0, 3, 1, 1), 156251514720), ((0, 3, 1, 2), -36413370000), ((0, 3, 2, 0), 386792310240),
  ((0, 3, 2, 1), -82166520240), ((0, 3, 3, 0), -267851473680), ((0, 4, 0, 0), 122280731160), ((0, 4, 0, 1), -278269205760),
  ((0, 4, 0, 2), 305348010660), ((0, 4, 1, 0), -323390521440), ((0, 4, 1, 1), 24118868340), ((0, 4, 2, 0), 358252534710),
  ((0, 5, 0, 0), 499246433280), ((0, 5, 0, 1), -174973347360), ((0, 5, 1, 0), -160420775760), ((0, 6, 0, 0), 214716578790),
  ((1, 0, 0, 1), 361287460800), ((1, 0, 0, 2), -730281444480), ((1, 0, 0, 3), -759031894320), ((1, 0, 0, 4), 896569507680),
  ((1, 0, 0, 5), 174410046720), ((1, 0, 1, 0), 319247510400), ((1, 0, 1, 1), 1842767579520), ((1, 0, 1, 2), 759679331040),
  ((1, 0, 1, 3), -1816328344320), ((1, 0, 1, 4), -318767793120), ((1, 0, 2, 0), -963789442560), ((1, 0, 2, 1), -393429173760),
  ((1, 0, 2, 2), 2312581723200), ((1, 0, 2, 3), 347908286880), ((1, 0, 3, 0), -221683257600), ((1, 0, 3, 1), -1509586286880),
  ((1, 0, 3, 2), -162240996960), ((1, 0, 4, 0), 608932759680), ((1, 0, 4, 1), 27830839680), ((1, 0, 5, 0), 26514694080),
  ((1, 1, 0, 0), -1893677486400), ((1, 1, 0, 1), -2077499531520), ((1, 1, 0, 2), -778006751760), ((1, 1, 0, 3), -211729066080),
  ((1, 1, 0, 4), -117813230640), ((1, 1, 1, 0), 2540964303360), ((1, 1, 1, 1), 1033309236960), ((1, 1, 1, 2), 455500876320),
  ((1, 1, 1, 3), -65146515840), ((1, 1, 2, 0), -17459477280), ((1, 1, 2, 1), 277868787840), ((1, 1, 2, 2), -3086843760),
  ((1, 1, 3, 0), -1243018674240), ((1, 1, 3, 1), -150616992960), ((1, 1, 4, 0), -173650891680), ((1, 2, 0, 0), -1208273759280),
  ((1, 2, 0, 1), -304874083080), ((1, 2, 0, 2), -720749892240), ((1, 2, 0, 3), 31735433520), ((1, 2, 1, 0), 279225671760),
  ((1, 2, 1, 1), 411707913120), ((1, 2, 1, 2), -1244890080), ((1, 2, 2, 0), 1124048479680), ((1, 2, 2, 1), 173496617280),
  ((1, 2, 3, 0), 227401357680), ((1, 3, 0, 0), -683970635880), ((1, 3, 0, 1), 353044698720), ((1, 3, 0, 2), 327729502800),
  ((1, 3, 1, 0), -750152340000), ((1, 3, 1, 1), -464588192880), ((1, 3, 2, 0), -239276774520), ((1, 4, 0, 0), -774124686720),
  ((1, 4, 0, 1), 78251246640), ((1, 4, 1, 0), 174262762800), ((1, 5, 0, 0), -317988970740), ((2, 0, 0, 0), 1459193400000),
  ((2, 0, 0, 1), -553440232800), ((2, 0, 0, 2), 1405468315440), ((2, 0, 0, 3), 776376311760), ((2, 0, 0, 4), -106992431280),
  ((2, 0, 1, 0), -1383023073600), ((2, 0, 1, 1), -1773599904720), ((2, 0, 1, 2), -932292390960), ((2, 0, 1, 3), 1098780117120),
  ((2, 0, 2, 0), 1080347360400), ((2, 0, 2, 1), 423683492400), ((2, 0, 2, 2), -1321417689480), ((2, 0, 3, 0), 468426072240),
  ((2, 0, 3, 1), 1213800598080), ((2, 0, 4, 0), -243941004720), ((2, 1, 0, 0), 4549610847600), ((2, 1, 0, 1), 265058012520),
  ((2, 1, 0, 2), 1555125082560), ((2, 1, 0, 3), -162168935040), ((2, 1, 1, 0), -1152533420640), ((2, 1, 1, 1), -1320689139840),
  ((2, 1, 1, 2), 77872641840), ((2, 1, 2, 0), 759300171840), ((2, 1, 2, 1), -860560086960), ((2, 1, 3, 0), 1030525498800),
  ((2, 2, 0, 0), 2066569472520), ((2, 2, 0, 1), -829269146160), ((2, 2, 0, 2), 164471955480), ((2, 2, 1, 0), 274035071520),
  ((2, 2, 1, 1), 476983510920), ((2, 2, 2, 0), -1149408700020), ((2, 3, 0, 0), 1261900659600), ((2, 3, 0, 1), -434766969000),
  ((2, 3, 1, 0), 843551775360), ((2, 4, 0, 0), 630945481320), ((3, 0, 0, 0), -3055074498000), ((3, 0, 0, 1), -171873865800),
  ((3, 0, 0, 2), -1747189135440), ((3, 0, 0, 3), -416287257120), ((3, 0, 1, 0), 616367161200), ((3, 0, 1, 1), 1808300860800),
  ((3, 0, 1, 2), 707068343520), ((3, 0, 2, 0), -2232006507360), ((3, 0, 2, 1), -482193079200), ((3, 0, 3, 0), -320335883280),
  ((3, 1, 0, 0), -1770002812200), ((3, 1, 0, 1), 511723044000), ((3, 1, 0, 2), -236558085120), ((3, 1, 1, 0), 1005810361920),
  ((3, 1, 1, 1), 988610298480), ((3, 1, 2, 0), 130832495640), ((3, 2, 0, 0), -558360956160), ((3, 2, 0, 1), -138659242680),
  ((3, 2, 1, 0), -541518979680), ((3, 3, 0, 0), 524160271320), ((4, 0, 0, 0), 1611970416000), ((4, 0, 0, 1), 180160990800),
  ((4, 0, 0, 2), 504300521340), ((4, 0, 1, 0), 884916900000), ((4, 0, 1, 1), -1146535091100), ((4, 0, 2, 0), 1569191347710),
  ((4, 1, 0, 0), -891353106000), ((4, 1, 0, 1), 71489489400), ((4, 1, 1, 0), -890254426320), ((4, 2, 0, 0), -47899557090),
  ((5, 0, 0, 0), 135577260000), ((5, 0, 0, 1), 98735830200), ((5, 0, 1, 0), -388288328400), ((5, 1, 0, 0), 69966369900),
  ((6, 0, 0, 0), 100117825500)
]
set_option maxHeartbeats 800000 in
set_option maxRecDepth 2500 in
private lemma hwHalf0 : (((zeroTree.insertList wChunkList_0).insertList wChunkList_1).insertList wChunkList_2).toList = W_half0_list := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2500 in
private lemma hwHalf1 : (((zeroTree.insertList wChunkList_3).insertList wChunkList_4).insertList wChunkList_5).toList = W_half1_list := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2500 in
private lemma hwTotal : ((zeroTree.insertList W_half0_list).insertList W_half1_list).toList = W_total_list := by decide

private def e4Chunk_0 : List (Exp4 × ℤ) := [((0, 0, 0, 0), 8), ((0, 0, 0, 1), 4)]
private def seChunkList_0 : List (Exp4 × ℤ) := [
  ((0, 0, 0, 2), -100235520000), ((0, 0, 0, 3), -65116800000), ((0, 0, 0, 4), -80357760000), ((0, 0, 0, 5), -36429120000),
  ((0, 0, 1, 1), 155877120000), ((0, 0, 1, 2), 145192320000), ((0, 0, 1, 3), 114347520000), ((0, 0, 1, 4), 40360320000),
  ((0, 0, 2, 0), -124225920000), ((0, 0, 2, 1), -95497920000), ((0, 0, 2, 2), -134830080000), ((0, 0, 2, 3), -59068800000),
  ((0, 0, 3, 0), 6289920000), ((0, 0, 3, 1), 58060800000), ((0, 0, 3, 2), 27457920000), ((0, 0, 4, 0), -42416640000),
  ((0, 0, 4, 1), -21208320000), ((0, 1, 0, 1), 322560000), ((0, 1, 0, 2), 10967040000), ((0, 1, 0, 3), 46287360000),
  ((0, 1, 0, 4), 20442240000), ((0, 1, 1, 0), 103219200000), ((0, 1, 1, 1), 25159680000), ((0, 1, 1, 2), -6935040000),
  ((0, 1, 1, 3), 3144960000), ((0, 1, 2, 0), -17660160000), ((0, 1, 2, 1), -11652480000), ((0, 1, 2, 2), -1411200000),
  ((0, 1, 3, 0), 41610240000), ((0, 1, 3, 1), 20805120000), ((0, 2, 0, 0), -117008640000), ((0, 2, 0, 1), -44553600000),
  ((0, 2, 0, 2), -58867200000), ((0, 2, 0, 3), -32921280000), ((0, 2, 1, 0), 3628800000), ((0, 2, 1, 1), 3669120000),
  ((0, 2, 1, 2), 927360000), ((0, 2, 2, 0), -78341760000), ((0, 2, 2, 1), -39170880000), ((0, 3, 0, 0), -46448640000),
  ((0, 3, 0, 1), 34433280000), ((0, 3, 0, 2), 28828800000), ((0, 3, 1, 0), 30240000000), ((0, 3, 1, 1), 15120000000),
  ((0, 4, 0, 0), -79107840000), ((0, 4, 0, 1), -39553920000), ((1, 0, 0, 1), 78785280000), ((1, 0, 0, 2), 34473600000),
  ((1, 0, 0, 3), -20119680000), ((1, 0, 0, 4), -8830080000), ((1, 0, 1, 0), -20321280000), ((1, 0, 1, 1), -42336000000),
  ((1, 0, 1, 2), -16248960000), ((1, 0, 1, 3), -80640000), ((1, 0, 2, 0), 116928000000), ((1, 0, 2, 1), 65399040000),
  ((1, 0, 2, 2), 3467520000), ((1, 0, 3, 0), -2016000000), ((1, 0, 3, 1), -1008000000), ((1, 1, 0, 0), 104509440000),
  ((1, 1, 0, 1), 104106240000), ((1, 1, 0, 2), -48343680000), ((1, 1, 0, 3), -37134720000), ((1, 1, 1, 0), -151280640000),
  ((1, 1, 1, 1), -66366720000), ((1, 1, 1, 2), 4636800000), ((1, 1, 2, 0), -17176320000), ((1, 1, 2, 1), -8588160000),
  ((1, 2, 0, 0), 227808000000), ((1, 2, 0, 1), 184383360000), ((1, 2, 0, 2), 35239680000), ((1, 2, 1, 0), -24272640000),
  ((1, 2, 1, 1), -12136320000), ((1, 3, 0, 0), -57899520000), ((1, 3, 0, 1), -28949760000), ((2, 0, 0, 0), -305585280000),
  ((2, 0, 0, 1), -256576320000), ((2, 0, 0, 2), 42416640000), ((2, 0, 0, 3), 47154240000), ((2, 0, 1, 0), -63060480000),
  ((2, 0, 1, 1), -55077120000), ((2, 0, 1, 2), -11773440000), ((2, 0, 2, 0), -39029760000), ((2, 0, 2, 1), -19514880000),
  ((2, 1, 0, 0), -261434880000), ((2, 1, 0, 1), -260386560000), ((2, 1, 0, 2), -64834560000), ((2, 1, 1, 0), 103622400000),
  ((2, 1, 1, 1), 51811200000), ((2, 2, 0, 0), -94066560000), ((2, 2, 0, 1), -47033280000), ((3, 0, 0, 0), 355299840000),
  ((3, 0, 0, 1), 242242560000), ((3, 0, 0, 2), 32296320000), ((3, 0, 1, 0), -2499840000), ((3, 0, 1, 1), -1249920000),
  ((3, 1, 0, 0), 244661760000), ((3, 1, 0, 1), 122330880000), ((4, 0, 0, 0), -235670400000), ((4, 0, 0, 1), -117835200000)
]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2500 in
private lemma hseChunk_0 : (zeroTree.insertQuadFormMul (-5040000) S_mat mons2 e4Chunk_0).toList = seChunkList_0 := by decide

private def e4Chunk_1 : List (Exp4 × ℤ) := [((0, 0, 0, 2), -20), ((0, 0, 1, 1), 20)]
private def seChunkList_1 : List (Exp4 × ℤ) := [
  ((0, 0, 0, 4), 250588800000), ((0, 0, 0, 5), 37497600000), ((0, 0, 0, 6), 182145600000), ((0, 0, 1, 3), -640281600000),
  ((0, 0, 1, 4), -205632000000), ((0, 0, 1, 5), -383947200000), ((0, 0, 2, 2), 700257600000), ((0, 0, 2, 3), 251596800000),
  ((0, 0, 2, 4), 497145600000), ((0, 0, 3, 1), -310564800000), ((0, 0, 3, 2), -99187200000), ((0, 0, 3, 3), -432633600000),
  ((0, 0, 4, 1), 15724800000), ((0, 0, 4, 2), 243331200000), ((0, 0, 5, 1), -106041600000), ((0, 1, 0, 3), -806400000),
  ((0, 1, 0, 4), -27014400000), ((0, 1, 0, 5), -102211200000), ((0, 1, 1, 2), -257241600000), ((0, 1, 1, 3), 93139200000),
  ((0, 1, 1, 4), 86486400000), ((0, 1, 2, 1), 258048000000), ((0, 1, 2, 2), -21974400000), ((0, 1, 2, 3), 22780800000),
  ((0, 1, 3, 1), -44150400000), ((0, 1, 3, 2), -111081600000), ((0, 1, 4, 1), 104025600000), ((0, 2, 0, 2), 292521600000),
  ((0, 2, 0, 3), -34876800000), ((0, 2, 0, 4), 164606400000), ((0, 2, 1, 1), -292521600000), ((0, 2, 1, 2), 25804800000),
  ((0, 2, 1, 3), -169243200000), ((0, 2, 2, 1), 9072000000), ((0, 2, 2, 2), 200491200000), ((0, 2, 3, 1), -195854400000),
  ((0, 3, 0, 2), 116121600000), ((0, 3, 0, 3), -144144000000), ((0, 3, 1, 1), -116121600000), ((0, 3, 1, 2), 68544000000),
  ((0, 3, 2, 1), 75600000000), ((0, 4, 0, 2), 197769600000), ((0, 4, 1, 1), -197769600000), ((1, 0, 0, 3), -196963200000),
  ((1, 0, 0, 4), 12297600000), ((1, 0, 0, 5), 44150400000), ((1, 0, 1, 2), 247766400000), ((1, 0, 1, 3), 68140800000),
  ((1, 0, 1, 4), -43747200000), ((1, 0, 2, 1), -50803200000), ((1, 0, 2, 2), -372758400000), ((1, 0, 2, 3), -17740800000),
  ((1, 0, 3, 1), 292320000000), ((1, 0, 3, 2), 22377600000), ((1, 0, 4, 1), -5040000000), ((1, 1, 0, 2), -261273600000),
  ((1, 1, 0, 3), -129628800000), ((1, 1, 0, 4), 185673600000), ((1, 1, 1, 1), 261273600000), ((1, 1, 1, 2), 507830400000),
  ((1, 1, 1, 3), -208857600000), ((1, 1, 2, 1), -378201600000), ((1, 1, 2, 2), 66124800000), ((1, 1, 3, 1), -42940800000),
  ((1, 2, 0, 2), -569520000000), ((1, 2, 0, 3), -176198400000), ((1, 2, 1, 1), 569520000000), ((1, 2, 1, 2), 236880000000),
  ((1, 2, 2, 1), -60681600000), ((1, 3, 0, 2), 144748800000), ((1, 3, 1, 1), -144748800000), ((2, 0, 0, 2), 763963200000),
  ((2, 0, 0, 3), 259459200000), ((2, 0, 0, 4), -235771200000), ((2, 0, 1, 1), -763963200000), ((2, 0, 1, 2), -101808000000),
  ((2, 0, 1, 3), 294638400000), ((2, 0, 2, 1), -157651200000), ((2, 0, 2, 2), 38707200000), ((2, 0, 3, 1), -97574400000),
  ((2, 1, 0, 2), 653587200000), ((2, 1, 0, 3), 324172800000), ((2, 1, 1, 1), -653587200000), ((2, 1, 1, 2), -583228800000),
  ((2, 1, 2, 1), 259056000000), ((2, 2, 0, 2), 235166400000), ((2, 2, 1, 1), -235166400000), ((3, 0, 0, 2), -888249600000),
  ((3, 0, 0, 3), -161481600000), ((3, 0, 1, 1), 888249600000), ((3, 0, 1, 2), 167731200000), ((3, 0, 2, 1), -6249600000),
  ((3, 1, 0, 2), -611654400000), ((3, 1, 1, 1), 611654400000), ((4, 0, 0, 2), 589176000000), ((4, 0, 1, 1), -589176000000)
]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2500 in
private lemma hseChunk_1 : (zeroTree.insertQuadFormMul (-5040000) S_mat mons2 e4Chunk_1).toList = seChunkList_1 := by decide

private def e4Chunk_2 : List (Exp4 × ℤ) := [((0, 0, 2, 0), -20), ((0, 1, 1, 0), 20)]
private def seChunkList_2 : List (Exp4 × ℤ) := [
  ((0, 0, 2, 2), 250588800000), ((0, 0, 2, 3), 37497600000), ((0, 0, 2, 4), 182145600000), ((0, 0, 3, 1), -389692800000),
  ((0, 0, 3, 2), -168134400000), ((0, 0, 3, 3), -201801600000), ((0, 0, 4, 0), 310564800000), ((0, 0, 4, 1), 83462400000),
  ((0, 0, 4, 2), 295344000000), ((0, 0, 5, 0), -15724800000), ((0, 0, 5, 1), -137289600000), ((0, 0, 6, 0), 106041600000),
  ((0, 1, 1, 2), -250588800000), ((0, 1, 1, 3), -37497600000), ((0, 1, 1, 4), -182145600000), ((0, 1, 2, 1), 388886400000),
  ((0, 1, 2, 2), 141120000000), ((0, 1, 2, 3), 99590400000), ((0, 1, 3, 0), -568612800000), ((0, 1, 3, 1), -17337600000),
  ((0, 1, 3, 2), -311068800000), ((0, 1, 4, 0), 59875200000), ((0, 1, 4, 1), 144345600000), ((0, 1, 5, 0), -210067200000),
  ((0, 2, 1, 1), 806400000), ((0, 2, 1, 2), 27014400000), ((0, 2, 1, 3), 102211200000), ((0, 2, 2, 0), 550569600000),
  ((0, 2, 2, 1), -101001600000), ((0, 2, 2, 2), 180331200000), ((0, 2, 3, 0), -53222400000), ((0, 2, 3, 1), -11692800000),
  ((0, 2, 4, 0), 299880000000), ((0, 3, 1, 0), -292521600000), ((0, 3, 1, 1), 34876800000), ((0, 3, 1, 2), -164606400000),
  ((0, 3, 2, 0), 125193600000), ((0, 3, 2, 1), -139507200000), ((0, 3, 3, 0), -271454400000), ((0, 4, 1, 0), -116121600000),
  ((0, 4, 1, 1), 144144000000), ((0, 4, 2, 0), 273369600000), ((0, 5, 1, 0), -197769600000), ((1, 0, 2, 1), -196963200000),
  ((1, 0, 2, 2), 12297600000), ((1, 0, 2, 3), 44150400000), ((1, 0, 3, 0), 50803200000), ((1, 0, 3, 1), 80438400000),
  ((1, 0, 3, 2), 403200000), ((1, 0, 4, 0), -292320000000), ((1, 0, 4, 1), -17337600000), ((1, 0, 5, 0), 5040000000),
  ((1, 1, 1, 1), 196963200000), ((1, 1, 1, 2), -12297600000), ((1, 1, 1, 3), -44150400000), ((1, 1, 2, 0), -312076800000),
  ((1, 1, 2, 1), -210067200000), ((1, 1, 2, 2), 185270400000), ((1, 1, 3, 0), 670521600000), ((1, 1, 3, 1), -5846400000),
  ((1, 1, 4, 0), 37900800000), ((1, 2, 1, 0), 261273600000), ((1, 2, 1, 1), 129628800000), ((1, 2, 1, 2), -185673600000),
  ((1, 2, 2, 0), -947721600000), ((1, 2, 2, 1), -153014400000), ((1, 2, 3, 0), 17740800000), ((1, 3, 1, 0), 569520000000),
  ((1, 3, 1, 1), 176198400000), ((1, 3, 2, 0), 84067200000), ((1, 4, 1, 0), -144748800000), ((2, 0, 2, 0), 763963200000),
  ((2, 0, 2, 1), 259459200000), ((2, 0, 2, 2), -235771200000), ((2, 0, 3, 0), 157651200000), ((2, 0, 3, 1), 58867200000),
  ((2, 0, 4, 0), 97574400000), ((2, 1, 1, 0), -763963200000), ((2, 1, 1, 1), -259459200000), ((2, 1, 1, 2), 235771200000),
  ((2, 1, 2, 0), 495936000000), ((2, 1, 2, 1), 265305600000), ((2, 1, 3, 0), -356630400000), ((2, 2, 1, 0), -653587200000),
  ((2, 2, 1, 1), -324172800000), ((2, 2, 2, 0), 494222400000), ((2, 3, 1, 0), -235166400000), ((3, 0, 2, 0), -888249600000),
  ((3, 0, 2, 1), -161481600000), ((3, 0, 3, 0), 6249600000), ((3, 1, 1, 0), 888249600000), ((3, 1, 1, 1), 161481600000),
  ((3, 1, 2, 0), -617904000000), ((3, 2, 1, 0), 611654400000), ((4, 0, 2, 0), 589176000000), ((4, 1, 1, 0), -589176000000)
]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2500 in
private lemma hseChunk_2 : (zeroTree.insertQuadFormMul (-5040000) S_mat mons2 e4Chunk_2).toList = seChunkList_2 := by decide

private def e4Chunk_3 : List (Exp4 × ℤ) := [((0, 2, 0, 0), -35), ((1, 0, 0, 0), -36)]
private def seChunkList_3 : List (Exp4 × ℤ) := [
  ((0, 2, 0, 2), 438530400000), ((0, 2, 0, 3), 65620800000), ((0, 2, 0, 4), 318754800000), ((0, 2, 1, 1), -681962400000),
  ((0, 2, 1, 2), -294235200000), ((0, 2, 1, 3), -353152800000), ((0, 2, 2, 0), 543488400000), ((0, 2, 2, 1), 146059200000),
  ((0, 2, 2, 2), 516852000000), ((0, 2, 3, 0), -27518400000), ((0, 2, 3, 1), -240256800000), ((0, 2, 4, 0), 185572800000),
  ((0, 3, 0, 1), -1411200000), ((0, 3, 0, 2), -47275200000), ((0, 3, 0, 3), -178869600000), ((0, 3, 1, 0), -451584000000),
  ((0, 3, 1, 1), 115718400000), ((0, 3, 1, 2), -27518400000), ((0, 3, 2, 0), 77263200000), ((0, 3, 2, 1), 12348000000),
  ((0, 3, 3, 0), -182044800000), ((0, 4, 0, 0), 511912800000), ((0, 4, 0, 1), -61034400000), ((0, 4, 0, 2), 288061200000),
  ((0, 4, 1, 0), -15876000000), ((0, 4, 1, 1), -8114400000), ((0, 4, 2, 0), 342745200000), ((0, 5, 0, 0), 203212800000),
  ((0, 5, 0, 1), -252252000000), ((0, 5, 1, 0), -132300000000), ((0, 6, 0, 0), 346096800000), ((1, 0, 0, 2), 451059840000),
  ((1, 0, 0, 3), 67495680000), ((1, 0, 0, 4), 327862080000), ((1, 0, 1, 1), -701447040000), ((1, 0, 1, 2), -302641920000),
  ((1, 0, 1, 3), -363242880000), ((1, 0, 2, 0), 559016640000), ((1, 0, 2, 1), 150232320000), ((1, 0, 2, 2), 531619200000),
  ((1, 0, 3, 0), -28304640000), ((1, 0, 3, 1), -247121280000), ((1, 0, 4, 0), 190874880000), ((1, 1, 0, 1), -1451520000),
  ((1, 1, 0, 2), -48625920000), ((1, 1, 0, 3), -183980160000), ((1, 1, 1, 0), -464486400000), ((1, 1, 1, 1), 119024640000),
  ((1, 1, 1, 2), -28304640000), ((1, 1, 2, 0), 79470720000), ((1, 1, 2, 1), 12700800000), ((1, 1, 3, 0), -187246080000),
  ((1, 2, 0, 0), 526538880000), ((1, 2, 0, 1), -407463840000), ((1, 2, 0, 2), 317812320000), ((1, 2, 0, 3), 77263200000),
  ((1, 2, 1, 0), 72576000000), ((1, 2, 1, 1), 132420960000), ((1, 2, 1, 2), 705600000), ((1, 2, 2, 0), -159022080000),
  ((1, 2, 2, 1), -30340800000), ((1, 2, 3, 0), 8820000000), ((1, 3, 0, 0), -248209920000), ((1, 3, 0, 1), -486309600000),
  ((1, 3, 0, 2), 324928800000), ((1, 3, 1, 0), 525772800000), ((1, 3, 1, 1), -40572000000), ((1, 3, 2, 0), 75146400000),
  ((1, 4, 0, 0), -640674720000), ((1, 4, 0, 1), -308347200000), ((1, 4, 1, 0), 106192800000), ((1, 5, 0, 0), 253310400000),
  ((2, 0, 0, 1), -354533760000), ((2, 0, 0, 2), 22135680000), ((2, 0, 0, 3), 79470720000), ((2, 0, 1, 0), 91445760000),
  ((2, 0, 1, 1), 144789120000), ((2, 0, 1, 2), 725760000), ((2, 0, 2, 0), -526176000000), ((2, 0, 2, 1), -31207680000),
  ((2, 0, 3, 0), 9072000000), ((2, 1, 0, 0), -470292480000), ((2, 1, 0, 1), -233331840000), ((2, 1, 0, 2), 334212480000),
  ((2, 1, 1, 0), 680762880000), ((2, 1, 1, 1), -41731200000), ((2, 1, 2, 0), 77293440000), ((2, 2, 0, 0), 311799600000),
  ((2, 2, 0, 1), 136896480000), ((2, 2, 0, 2), -412599600000), ((2, 2, 1, 0), 385116480000), ((2, 2, 1, 1), 103017600000),
  ((2, 2, 2, 0), 170755200000), ((2, 3, 0, 0), 1404325440000), ((2, 3, 0, 1), 567302400000), ((2, 3, 1, 0), -453348000000),
  ((2, 4, 0, 0), 411541200000), ((3, 0, 0, 0), 1375133760000), ((3, 0, 0, 1), 467026560000), ((3, 0, 0, 2), -424388160000),
  ((3, 0, 1, 0), 283772160000), ((3, 0, 1, 1), 105960960000), ((3, 0, 2, 0), 175633920000), ((3, 1, 0, 0), 1176456960000),
  ((3, 1, 0, 1), 583511040000), ((3, 1, 1, 0), -466300800000), ((3, 2, 0, 0), -1131137280000), ((3, 2, 0, 1), -282592800000),
  ((3, 2, 1, 0), 10936800000), ((3, 3, 0, 0), -1070395200000), ((4, 0, 0, 0), -1598849280000), ((4, 0, 0, 1), -290666880000),
  ((4, 0, 1, 0), 11249280000), ((4, 1, 0, 0), -1100977920000), ((4, 2, 0, 0), 1031058000000), ((5, 0, 0, 0), 1060516800000)
]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2500 in
private lemma hseChunk_3 : (zeroTree.insertQuadFormMul (-5040000) S_mat mons2 e4Chunk_3).toList = seChunkList_3 := by decide

private def e4Chunk_4 : List (Exp4 × ℤ) := [((1, 1, 0, 0), 50), ((2, 0, 0, 0), -75)]
private def seChunkList_4 : List (Exp4 × ℤ) := [
  ((1, 1, 0, 2), -626472000000), ((1, 1, 0, 3), -93744000000), ((1, 1, 0, 4), -455364000000), ((1, 1, 1, 1), 974232000000),
  ((1, 1, 1, 2), 420336000000), ((1, 1, 1, 3), 504504000000), ((1, 1, 2, 0), -776412000000), ((1, 1, 2, 1), -208656000000),
  ((1, 1, 2, 2), -738360000000), ((1, 1, 3, 0), 39312000000), ((1, 1, 3, 1), 343224000000), ((1, 1, 4, 0), -265104000000),
  ((1, 2, 0, 1), 2016000000), ((1, 2, 0, 2), 67536000000), ((1, 2, 0, 3), 255528000000), ((1, 2, 1, 0), 645120000000),
  ((1, 2, 1, 1), -165312000000), ((1, 2, 1, 2), 39312000000), ((1, 2, 2, 0), -110376000000), ((1, 2, 2, 1), -17640000000),
  ((1, 2, 3, 0), 260064000000), ((1, 3, 0, 0), -731304000000), ((1, 3, 0, 1), 87192000000), ((1, 3, 0, 2), -411516000000),
  ((1, 3, 1, 0), 22680000000), ((1, 3, 1, 1), 11592000000), ((1, 3, 2, 0), -489636000000), ((1, 4, 0, 0), -290304000000),
  ((1, 4, 0, 1), 360360000000), ((1, 4, 1, 0), 189000000000), ((1, 5, 0, 0), -494424000000), ((2, 0, 0, 2), 939708000000),
  ((2, 0, 0, 3), 140616000000), ((2, 0, 0, 4), 683046000000), ((2, 0, 1, 1), -1461348000000), ((2, 0, 1, 2), -630504000000),
  ((2, 0, 1, 3), -756756000000), ((2, 0, 2, 0), 1164618000000), ((2, 0, 2, 1), 312984000000), ((2, 0, 2, 2), 1107540000000),
  ((2, 0, 3, 0), -58968000000), ((2, 0, 3, 1), -514836000000), ((2, 0, 4, 0), 397656000000), ((2, 1, 0, 1), 489384000000),
  ((2, 1, 0, 2), -132048000000), ((2, 1, 0, 3), -493668000000), ((2, 1, 1, 0), -1094688000000), ((2, 1, 1, 1), 46872000000),
  ((2, 1, 1, 2), -59976000000), ((2, 1, 2, 0), 896364000000), ((2, 1, 2, 1), 69804000000), ((2, 1, 3, 0), -402696000000),
  ((2, 2, 0, 0), 1750140000000), ((2, 2, 0, 1), 193284000000), ((2, 2, 0, 2), 153090000000), ((2, 2, 1, 0), -979524000000),
  ((2, 2, 1, 1), 40572000000), ((2, 2, 2, 0), 627102000000), ((2, 3, 0, 0), 1859256000000), ((2, 3, 0, 1), -100044000000),
  ((2, 3, 1, 0), -435204000000), ((2, 4, 0, 0), 379764000000), ((3, 0, 0, 1), -738612000000), ((3, 0, 0, 2), 46116000000),
  ((3, 0, 0, 3), 165564000000), ((3, 0, 1, 0), 190512000000), ((3, 0, 1, 1), 301644000000), ((3, 0, 1, 2), 1512000000),
  ((3, 0, 2, 0), -1096200000000), ((3, 0, 2, 1), -65016000000), ((3, 0, 3, 0), 18900000000), ((3, 1, 0, 0), -2889684000000),
  ((3, 1, 0, 1), -1134756000000), ((3, 1, 0, 2), 1285704000000), ((3, 1, 1, 0), 1024128000000), ((3, 1, 1, 1), -234108000000),
  ((3, 1, 2, 0), -82908000000), ((3, 2, 0, 0), -3769668000000), ((3, 2, 0, 1), -1471176000000), ((3, 2, 1, 0), 875196000000),
  ((3, 3, 0, 0), -45108000000), ((4, 0, 0, 0), 2864862000000), ((4, 0, 0, 1), 972972000000), ((4, 0, 0, 2), -884142000000),
  ((4, 0, 1, 0), 591192000000), ((4, 0, 1, 1), 220752000000), ((4, 0, 2, 0), 365904000000), ((4, 1, 0, 0), 4671576000000),
  ((4, 1, 0, 1), 1619352000000), ((4, 1, 1, 0), -987084000000), ((4, 2, 0, 0), 2411010000000), ((5, 0, 0, 0), -3330936000000),
  ((5, 0, 0, 1), -605556000000), ((5, 0, 1, 0), 23436000000), ((5, 1, 0, 0), -3766644000000), ((6, 0, 0, 0), 2209410000000)
]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2500 in
private lemma hseChunk_4 : (zeroTree.insertQuadFormMul (-5040000) S_mat mons2 e4Chunk_4).toList = seChunkList_4 := by decide

private lemma he4_append : E4_int_poly = e4Chunk_0 ++ e4Chunk_1 ++ e4Chunk_2 ++ e4Chunk_3 ++ e4Chunk_4 := by decide

private def SE_half0_list : List (Exp4 × ℤ) := [
  ((0, 0, 0, 2), -100235520000), ((0, 0, 0, 3), -65116800000), ((0, 0, 0, 4), 170231040000), ((0, 0, 0, 5), 1068480000),
  ((0, 0, 0, 6), 182145600000), ((0, 0, 1, 1), 155877120000), ((0, 0, 1, 2), 145192320000), ((0, 0, 1, 3), -525934080000),
  ((0, 0, 1, 4), -165271680000), ((0, 0, 1, 5), -383947200000), ((0, 0, 2, 0), -124225920000), ((0, 0, 2, 1), -95497920000),
  ((0, 0, 2, 2), 816016320000), ((0, 0, 2, 3), 230025600000), ((0, 0, 2, 4), 679291200000), ((0, 0, 3, 0), 6289920000),
  ((0, 0, 3, 1), -642196800000), ((0, 0, 3, 2), -239863680000), ((0, 0, 3, 3), -634435200000), ((0, 0, 4, 0), 268148160000),
  ((0, 0, 4, 1), 77978880000), ((0, 0, 4, 2), 538675200000), ((0, 0, 5, 0), -15724800000), ((0, 0, 5, 1), -243331200000),
  ((0, 0, 6, 0), 106041600000), ((0, 1, 0, 1), 322560000), ((0, 1, 0, 2), 10967040000), ((0, 1, 0, 3), 45480960000),
  ((0, 1, 0, 4), -6572160000), ((0, 1, 0, 5), -102211200000), ((0, 1, 1, 0), 103219200000), ((0, 1, 1, 1), 25159680000),
  ((0, 1, 1, 2), -514765440000), ((0, 1, 1, 3), 58786560000), ((0, 1, 1, 4), -95659200000), ((0, 1, 2, 0), -17660160000),
  ((0, 1, 2, 1), 635281920000), ((0, 1, 2, 2), 117734400000), ((0, 1, 2, 3), 122371200000), ((0, 1, 3, 0), -527002560000),
  ((0, 1, 3, 1), -40682880000), ((0, 1, 3, 2), -422150400000), ((0, 1, 4, 0), 59875200000), ((0, 1, 4, 1), 248371200000),
  ((0, 1, 5, 0), -210067200000), ((0, 2, 0, 0), -117008640000), ((0, 2, 0, 1), -44553600000), ((0, 2, 0, 2), 233654400000),
  ((0, 2, 0, 3), -67798080000), ((0, 2, 0, 4), 164606400000), ((0, 2, 1, 0), 3628800000), ((0, 2, 1, 1), -288046080000),
  ((0, 2, 1, 2), 53746560000), ((0, 2, 1, 3), -67032000000), ((0, 2, 2, 0), 472227840000), ((0, 2, 2, 1), -131100480000),
  ((0, 2, 2, 2), 380822400000), ((0, 2, 3, 0), -53222400000), ((0, 2, 3, 1), -207547200000), ((0, 2, 4, 0), 299880000000),
  ((0, 3, 0, 0), -46448640000), ((0, 3, 0, 1), 34433280000), ((0, 3, 0, 2), 144950400000), ((0, 3, 0, 3), -144144000000),
  ((0, 3, 1, 0), -262281600000), ((0, 3, 1, 1), -66124800000), ((0, 3, 1, 2), -96062400000), ((0, 3, 2, 0), 125193600000),
  ((0, 3, 2, 1), -63907200000), ((0, 3, 3, 0), -271454400000), ((0, 4, 0, 0), -79107840000), ((0, 4, 0, 1), -39553920000),
  ((0, 4, 0, 2), 197769600000), ((0, 4, 1, 0), -116121600000), ((0, 4, 1, 1), -53625600000), ((0, 4, 2, 0), 273369600000),
  ((0, 5, 1, 0), -197769600000), ((1, 0, 0, 1), 78785280000), ((1, 0, 0, 2), 34473600000), ((1, 0, 0, 3), -217082880000),
  ((1, 0, 0, 4), 3467520000), ((1, 0, 0, 5), 44150400000), ((1, 0, 1, 0), -20321280000), ((1, 0, 1, 1), -42336000000),
  ((1, 0, 1, 2), 231517440000), ((1, 0, 1, 3), 68060160000), ((1, 0, 1, 4), -43747200000), ((1, 0, 2, 0), 116928000000),
  ((1, 0, 2, 1), -182367360000), ((1, 0, 2, 2), -356993280000), ((1, 0, 2, 3), 26409600000), ((1, 0, 3, 0), 48787200000),
  ((1, 0, 3, 1), 371750400000), ((1, 0, 3, 2), 22780800000), ((1, 0, 4, 0), -292320000000), ((1, 0, 4, 1), -22377600000),
  ((1, 0, 5, 0), 5040000000), ((1, 1, 0, 0), 104509440000), ((1, 1, 0, 1), 104106240000), ((1, 1, 0, 2), -309617280000),
  ((1, 1, 0, 3), -166763520000), ((1, 1, 0, 4), 185673600000), ((1, 1, 1, 0), -151280640000), ((1, 1, 1, 1), 391870080000),
  ((1, 1, 1, 2), 500169600000), ((1, 1, 1, 3), -253008000000), ((1, 1, 2, 0), -329253120000), ((1, 1, 2, 1), -596856960000),
  ((1, 1, 2, 2), 251395200000), ((1, 1, 3, 0), 670521600000), ((1, 1, 3, 1), -48787200000), ((1, 1, 4, 0), 37900800000),
  ((1, 2, 0, 0), 227808000000), ((1, 2, 0, 1), 184383360000), ((1, 2, 0, 2), -534280320000), ((1, 2, 0, 3), -176198400000),
  ((1, 2, 1, 0), 237000960000), ((1, 2, 1, 1), 687012480000), ((1, 2, 1, 2), 51206400000), ((1, 2, 2, 0), -947721600000),
  ((1, 2, 2, 1), -213696000000), ((1, 2, 3, 0), 17740800000), ((1, 3, 0, 0), -57899520000), ((1, 3, 0, 1), -28949760000),
  ((1, 3, 0, 2), 144748800000), ((1, 3, 1, 0), 569520000000), ((1, 3, 1, 1), 31449600000), ((1, 3, 2, 0), 84067200000),
  ((1, 4, 1, 0), -144748800000), ((2, 0, 0, 0), -305585280000), ((2, 0, 0, 1), -256576320000), ((2, 0, 0, 2), 806379840000),
  ((2, 0, 0, 3), 306613440000), ((2, 0, 0, 4), -235771200000), ((2, 0, 1, 0), -63060480000), ((2, 0, 1, 1), -819040320000),
  ((2, 0, 1, 2), -113581440000), ((2, 0, 1, 3), 294638400000), ((2, 0, 2, 0), 724933440000), ((2, 0, 2, 1), 82293120000),
  ((2, 0, 2, 2), -197064000000), ((2, 0, 3, 0), 157651200000), ((2, 0, 3, 1), -38707200000), ((2, 0, 4, 0), 97574400000),
  ((2, 1, 0, 0), -261434880000), ((2, 1, 0, 1), -260386560000), ((2, 1, 0, 2), 588752640000), ((2, 1, 0, 3), 324172800000),
  ((2, 1, 1, 0), -660340800000), ((2, 1, 1, 1), -861235200000), ((2, 1, 1, 2), -347457600000), ((2, 1, 2, 0), 495936000000),
  ((2, 1, 2, 1), 524361600000), ((2, 1, 3, 0), -356630400000), ((2, 2, 0, 0), -94066560000), ((2, 2, 0, 1), -47033280000),
  ((2, 2, 0, 2), 235166400000), ((2, 2, 1, 0), -653587200000), ((2, 2, 1, 1), -559339200000), ((2, 2, 2, 0), 494222400000),
  ((2, 3, 1, 0), -235166400000), ((3, 0, 0, 0), 355299840000), ((3, 0, 0, 1), 242242560000), ((3, 0, 0, 2), -855953280000),
  ((3, 0, 0, 3), -161481600000), ((3, 0, 1, 0), -2499840000), ((3, 0, 1, 1), 886999680000), ((3, 0, 1, 2), 167731200000),
  ((3, 0, 2, 0), -888249600000), ((3, 0, 2, 1), -167731200000), ((3, 0, 3, 0), 6249600000), ((3, 1, 0, 0), 244661760000),
  ((3, 1, 0, 1), 122330880000), ((3, 1, 0, 2), -611654400000), ((3, 1, 1, 0), 888249600000), ((3, 1, 1, 1), 773136000000),
  ((3, 1, 2, 0), -617904000000), ((3, 2, 1, 0), 611654400000), ((4, 0, 0, 0), -235670400000), ((4, 0, 0, 1), -117835200000),
  ((4, 0, 0, 2), 589176000000), ((4, 0, 1, 1), -589176000000), ((4, 0, 2, 0), 589176000000), ((4, 1, 1, 0), -589176000000)
]
private def SE_half1_list : List (Exp4 × ℤ) := [
  ((0, 0, 0, 2), 511581510720), ((0, 0, 0, 3), 500531088960), ((0, 0, 0, 4), -104239586640), ((0, 0, 0, 5), -95441525760),
  ((0, 0, 0, 6), -25711241640), ((0, 0, 1, 1), -752788068480), ((0, 0, 1, 2), -643282859520), ((0, 0, 1, 3), 268031746080),
  ((0, 0, 1, 4), 165065261760), ((0, 0, 1, 5), 58587016320), ((0, 0, 2, 0), 577400624640), ((0, 0, 2, 1), 453285463680),
  ((0, 0, 2, 2), -446102556480), ((0, 0, 2, 3), -196082322240), ((0, 0, 2, 4), -111919832640), ((0, 0, 3, 0), 80682739200),
  ((0, 0, 3, 1), 352701874560), ((0, 0, 3, 2), 95880516480), ((0, 0, 3, 3), 122912381760), ((0, 0, 4, 0), -144400146240),
  ((0, 0, 4, 1), -31177991040), ((0, 0, 4, 2), -85992248160), ((0, 0, 5, 0), -11803794240), ((0, 0, 5, 1), 31063112640),
  ((0, 0, 6, 0), -10987297440), ((0, 1, 0, 1), 192552857280), ((0, 1, 0, 2), -392902917120), ((0, 1, 0, 3), -29637933360),
  ((0, 1, 0, 4), -17150226240), ((0, 1, 0, 5), -1680336000), ((0, 1, 1, 0), -917234115840), ((0, 1, 1, 1), -22745479680),
  ((0, 1, 1, 2), 178020178560), ((0, 1, 1, 3), 82705768320), ((0, 1, 1, 4), 20819363040), ((0, 1, 2, 0), -678075753600),
  ((0, 1, 2, 1), -272085408000), ((0, 1, 2, 2), -75513090240), ((0, 1, 2, 3), -21625924320), ((0, 1, 3, 0), 336700519680),
  ((0, 1, 3, 1), 162096725280), ((0, 1, 3, 2), 26633325600), ((0, 1, 4, 0), 13215276480), ((0, 1, 4, 1), 168033600),
  ((0, 1, 5, 0), 32474594880), ((0, 2, 0, 0), 974052112320), ((0, 2, 0, 1), 673429710240), ((0, 2, 0, 2), 297586044000),
  ((0, 2, 0, 3), 15730154160), ((0, 2, 0, 4), 252873026280), ((0, 2, 1, 0), 618413544000), ((0, 2, 1, 1), -478315157040),
  ((0, 2, 1, 2), -302562091440), ((0, 2, 1, 3), -256751923680), ((0, 2, 2, 0), -29650183920), ((0, 2, 2, 1), -103570251120),
  ((0, 2, 2, 2), 351553146840), ((0, 2, 3, 0), -62289862320), ((0, 2, 3, 1), -166456442880), ((0, 2, 4, 0), 65158868880),
  ((0, 3, 0, 0), -704602105200), ((0, 3, 0, 1), 42874696200), ((0, 3, 0, 2), 103546574880), ((0, 3, 0, 3), -136920011760),
  ((0, 3, 1, 0), 3718626240), ((0, 3, 1, 1), 222376314720), ((0, 3, 1, 2), 59649030000), ((0, 3, 2, 0), 261598710240),
  ((0, 3, 2, 1), -18259320240), ((0, 3, 3, 0), 3602926320), ((0, 4, 0, 0), 201388571160), ((0, 4, 0, 1), -238715285760),
  ((0, 4, 0, 2), 107578410660), ((0, 4, 1, 0), -207268921440), ((0, 4, 1, 1), 77744468340), ((0, 4, 2, 0), 84882934710),
  ((0, 5, 0, 0), 499246433280), ((0, 5, 0, 1), -174973347360), ((0, 5, 1, 0), 37348824240), ((0, 6, 0, 0), 214716578790),
  ((1, 0, 0, 1), 282502180800), ((1, 0, 0, 2), -764755044480), ((1, 0, 0, 3), -541949014320), ((1, 0, 0, 4), 893101987680),
  ((1, 0, 0, 5), 130259646720), ((1, 0, 1, 0), 339568790400), ((1, 0, 1, 1), 1885103579520), ((1, 0, 1, 2), 528161891040),
  ((1, 0, 1, 3), -1884388504320), ((1, 0, 1, 4), -275020593120), ((1, 0, 2, 0), -1080717442560), ((1, 0, 2, 1), -211061813760),
  ((1, 0, 2, 2), 2669575003200), ((1, 0, 2, 3), 321498686880), ((1, 0, 3, 0), -270470457600), ((1, 0, 3, 1), -1881336686880),
  ((1, 0, 3, 2), -185021796960), ((1, 0, 4, 0), 901252759680), ((1, 0, 4, 1), 50208439680), ((1, 0, 5, 0), 21474694080),
  ((1, 1, 0, 0), -1998186926400), ((1, 1, 0, 1), -2181605771520), ((1, 1, 0, 2), -468389471760), ((1, 1, 0, 3), -44965546080),
  ((1, 1, 0, 4), -303486830640), ((1, 1, 1, 0), 2692244943360), ((1, 1, 1, 1), 641439156960), ((1, 1, 1, 2), -44668723680),
  ((1, 1, 1, 3), 187861484160), ((1, 1, 2, 0), 311793642720), ((1, 1, 2, 1), 874725747840), ((1, 1, 2, 2), -254482043760),
  ((1, 1, 3, 0), -1913540274240), ((1, 1, 3, 1), -101829792960), ((1, 1, 4, 0), -211551691680), ((1, 2, 0, 0), -1436081759280),
  ((1, 2, 0, 1), -489257443080), ((1, 2, 0, 2), -186469572240), ((1, 2, 0, 3), 207933833520), ((1, 2, 1, 0), 42224711760),
  ((1, 2, 1, 1), -275304566880), ((1, 2, 1, 2), -52451290080), ((1, 2, 2, 0), 2071770079680), ((1, 2, 2, 1), 387192617280),
  ((1, 2, 3, 0), 209660557680), ((1, 3, 0, 0), -626071115880), ((1, 3, 0, 1), 381994458720), ((1, 3, 0, 2), 182980702800),
  ((1, 3, 1, 0), -1319672340000), ((1, 3, 1, 1), -496037792880), ((1, 3, 2, 0), -323343974520), ((1, 4, 0, 0), -774124686720),
  ((1, 4, 0, 1), 78251246640), ((1, 4, 1, 0), 319011562800), ((1, 5, 0, 0), -317988970740), ((2, 0, 0, 0), 1764778680000),
  ((2, 0, 0, 1), -296863912800), ((2, 0, 0, 2), 599088475440), ((2, 0, 0, 3), 469762871760), ((2, 0, 0, 4), 128778768720),
  ((2, 0, 1, 0), -1319962593600), ((2, 0, 1, 1), -954559584720), ((2, 0, 1, 2), -818710950960), ((2, 0, 1, 3), 804141717120),
  ((2, 0, 2, 0), 355413920400), ((2, 0, 2, 1), 341390372400), ((2, 0, 2, 2), -1124353689480), ((2, 0, 3, 0), 310774872240),
  ((2, 0, 3, 1), 1252507798080), ((2, 0, 4, 0), -341515404720), ((2, 1, 0, 0), 4811045727600), ((2, 1, 0, 1), 525444572520),
  ((2, 1, 0, 2), 966372442560), ((2, 1, 0, 3), -486341735040), ((2, 1, 1, 0), -492192620640), ((2, 1, 1, 1), -459453939840),
  ((2, 1, 1, 2), 425330241840), ((2, 1, 2, 0), 263364171840), ((2, 1, 2, 1), -1384921686960), ((2, 1, 3, 0), 1387155898800),
  ((2, 2, 0, 0), 2160636032520), ((2, 2, 0, 1), -782235866160), ((2, 2, 0, 2), -70694444520), ((2, 2, 1, 0), 927622271520),
  ((2, 2, 1, 1), 1036322710920), ((2, 2, 2, 0), -1643631100020), ((2, 3, 0, 0), 1261900659600), ((2, 3, 0, 1), -434766969000),
  ((2, 3, 1, 0), 1078718175360), ((2, 4, 0, 0), 630945481320), ((3, 0, 0, 0), -3410374338000), ((3, 0, 0, 1), -414116425800),
  ((3, 0, 0, 2), -891235855440), ((3, 0, 0, 3), -254805657120), ((3, 0, 1, 0), 618867001200), ((3, 0, 1, 1), 921301180800),
  ((3, 0, 1, 2), 539337143520), ((3, 0, 2, 0), -1343756907360), ((3, 0, 2, 1), -314461879200), ((3, 0, 3, 0), -326585483280),
  ((3, 1, 0, 0), -2014664572200), ((3, 1, 0, 1), 389392164000), ((3, 1, 0, 2), 375096314880), ((3, 1, 1, 0), 117560761920),
  ((3, 1, 1, 1), 215474298480), ((3, 1, 2, 0), 748736495640), ((3, 2, 0, 0), -558360956160), ((3, 2, 0, 1), -138659242680),
  ((3, 2, 1, 0), -1153173379680), ((3, 3, 0, 0), 524160271320), ((4, 0, 0, 0), 1847640816000), ((4, 0, 0, 1), 297996190800),
  ((4, 0, 0, 2), -84875478660), ((4, 0, 1, 0), 884916900000), ((4, 0, 1, 1), -557359091100), ((4, 0, 2, 0), 980015347710),
  ((4, 1, 0, 0), -891353106000), ((4, 1, 0, 1), 71489489400), ((4, 1, 1, 0), -301078426320), ((4, 2, 0, 0), -47899557090),
  ((5, 0, 0, 0), 135577260000), ((5, 0, 0, 1), 98735830200), ((5, 0, 1, 0), -388288328400), ((5, 1, 0, 0), 69966369900),
  ((6, 0, 0, 0), 100117825500)
]
set_option maxHeartbeats 800000 in
set_option maxRecDepth 2500 in
private lemma hseHalf0 : (((zeroTree.insertList seChunkList_0).insertList seChunkList_1).insertList seChunkList_2).toList = SE_half0_list := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2500 in
private lemma hseHalf1 : (((zeroTree.insertList seChunkList_3).insertList seChunkList_4).insertList rhs_int_poly).toList = SE_half1_list := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2500 in
private lemma hSOS_combine : ((zeroTree.insertList SE_half0_list).insertList SE_half1_list).toList = W_total_list := by decide

/-! ### 6. Per-Edge Polynomial Envelope Identities & Global Degree-6 SOS Positivstellensatz -/

private def term_sin_0 : List (Exp4 × ℤ) := [
  ((0, 0, 0, 2), 3600), ((0, 0, 0, 3), 97200), ((0, 0, 0, 4), 656100), ((0, 0, 1, 2), -93600),
  ((0, 0, 1, 3), -1263600), ((0, 0, 2, 1), 93600), ((0, 0, 2, 2), 1872000), ((0, 0, 3, 1), -1216800),
  ((0, 0, 4, 0), 608400), ((0, 1, 0, 1), -36000), ((0, 1, 0, 2), -504000), ((0, 1, 0, 3), -243000),
  ((0, 1, 1, 1), 374400), ((0, 1, 1, 2), -1029600), ((0, 1, 2, 0), -468000), ((0, 1, 2, 1), 982800),
  ((0, 1, 3, 0), -1216800), ((0, 2, 0, 0), 90000), ((0, 2, 0, 1), 253800), ((0, 2, 0, 2), 2233800),
  ((0, 2, 1, 0), 468000), ((0, 2, 1, 1), -1895400), ((0, 2, 2, 0), 2737800), ((0, 3, 0, 0), -819000),
  ((0, 3, 0, 1), -409500), ((0, 3, 1, 0), -2129400), ((0, 4, 0, 0), 1863225), ((1, 0, 0, 1), -149040000),
  ((1, 0, 0, 2), -2012000400), ((1, 0, 0, 3), 534600), ((1, 0, 1, 1), 1937520000), ((1, 0, 1, 2), -514800),
  ((1, 0, 2, 0), -1937520000), ((1, 0, 2, 1), 514800), ((1, 1, 0, 0), 745200000), ((1, 1, 0, 1), 372330000),
  ((1, 1, 0, 2), -1071000), ((1, 1, 1, 0), 1937520000), ((1, 1, 1, 1), 421200), ((1, 1, 2, 0), -936000),
  ((1, 2, 0, 0), -3390300000), ((1, 2, 0, 1), 1080900), ((1, 2, 1, 0), 936000), ((1, 3, 0, 0), -1638000),
  ((2, 0, 0, 0), -2982180000), ((2, 0, 0, 1), -726021000), ((2, 0, 0, 2), 1267045800), ((2, 0, 0, 3), 54010800),
  ((2, 0, 0, 4), 364572900), ((2, 0, 1, 1), -1218087000), ((2, 0, 1, 2), -52010400), ((2, 0, 1, 3), -702140400),
  ((2, 0, 2, 0), 1218087000), ((2, 0, 2, 1), 52010400), ((2, 0, 2, 2), 1040208000), ((2, 0, 3, 1), -676135200),
  ((2, 0, 4, 0), 338067600), ((2, 1, 0, 0), 1021905000), ((2, 1, 0, 1), -254647500), ((2, 1, 0, 2), -280056000),
  ((2, 1, 0, 3), -135027000), ((2, 1, 1, 0), -1218087000), ((2, 1, 1, 1), 208041600), ((2, 1, 1, 2), -572114400),
  ((2, 1, 2, 0), -260052000), ((2, 1, 2, 1), 546109200), ((2, 1, 3, 0), -676135200), ((2, 2, 0, 0), 2182022250),
  ((2, 2, 0, 1), 141028200), ((2, 2, 0, 2), 1241248200), ((2, 2, 1, 0), 260052000), ((2, 2, 1, 1), -1053210600),
  ((2, 2, 2, 0), 1521304200), ((2, 3, 0, 0), -455091000), ((2, 3, 0, 1), -227545500), ((2, 3, 1, 0), -1183236600),
  ((2, 4, 0, 0), 1035332025), ((3, 0, 0, 0), 8027820000), ((3, 0, 0, 1), 620224500), ((3, 0, 0, 2), 1437884400),
  ((3, 0, 0, 3), 297059400), ((3, 0, 1, 1), -1363440000), ((3, 0, 1, 2), -286057200), ((3, 0, 2, 0), 1363440000),
  ((3, 0, 2, 1), 286057200), ((3, 1, 0, 0), -1461390000), ((3, 1, 0, 1), -412230000), ((3, 1, 0, 2), -595119000),
  ((3, 1, 1, 0), -1363440000), ((3, 1, 1, 1), 234046800), ((3, 1, 2, 0), -520104000), ((3, 2, 0, 0), 2586060000),
  ((3, 2, 0, 1), 600620100), ((3, 2, 1, 0), 520104000), ((3, 3, 0, 0), -910182000), ((4, 0, 0, 0), -2573729375),
  ((4, 0, 0, 1), 411807000), ((4, 0, 0, 2), -2167433400), ((4, 0, 1, 1), 2145429000), ((4, 0, 2, 0), -2145429000),
  ((4, 1, 0, 0), -223635000), ((4, 1, 0, 1), 192538500), ((4, 1, 1, 0), 2145429000), ((4, 2, 0, 0), -3554460750),
  ((5, 0, 0, 0), -4326300000), ((5, 0, 0, 1), -907681500), ((5, 1, 0, 0), 1650330000), ((6, 0, 0, 0), 3416305625)
]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
set_option linter.unusedVariables false in
private lemma bound_term_sin_0 (z1 z2 z3 z4 : ℝ) :
    let g1 := g4_1 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g2 := g4_2 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g3 := g4_3 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g4 := g4_4 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let gsum := g1 + g2 + g3 + g4
    (-g1 - (1 / 2 : ℝ) * gsum) * (Real.sin ((9 / 10 : ℝ) + z1) - Real.sin (9 / 10 : ℝ)) ≤ evalPolyList z1 z2 z3 z4 term_sin_0 / (1200000000 : ℝ) := by
  intro g1 g2 g3 g4 gsum
  have h1 := sin_diff_poly_bound (-g1 - (1 / 2 : ℝ) * gsum) (9 / 10 : ℝ) z1 (7833 / 10000 : ℝ) (777 / 1250 : ℝ) hs_d0 hc_d0
  have heq : (-g1 - (1 / 2 : ℝ) * gsum) * ((777 / 1250 : ℝ) * z1 - (7833 / 10000 : ℝ) / 2 * z1 ^ 2 - (777 / 1250 : ℝ) / 6 * z1 ^ 3) +
      (3 / 40000 : ℝ) * (-g1 - (1 / 2 : ℝ) * gsum) ^ 2 + (1 / 20000 : ℝ) * z1 ^ 2 + (1 / 30000 : ℝ) * z1 ^ 4 +
      ((1 / 24 : ℝ) + 1 / 120000) * (-g1 - (1 / 2 : ℝ) * gsum) ^ 2 * z1 ^ 2 + (1 / 96 : ℝ) * z1 ^ 6 =
      evalPolyList z1 z2 z3 z4 term_sin_0 / (1200000000 : ℝ) := by
    simp only [term_sin_0, evalPolyList, mon4]
    dsimp only [g1, g2, g3, g4, gsum]
    simp only [g4_1, g4_2, g4_3, g4_4, N4, L4, uStar1, uStar2, uStar3, uStar4]
    ring
  linarith only [h1, heq]

private def term_cos_0 : List (Exp4 × ℤ) := [
  ((0, 0, 0, 2), 576), ((0, 0, 0, 3), -5184), ((0, 0, 0, 4), 11664), ((0, 0, 1, 2), 5760),
  ((0, 0, 1, 3), -25920), ((0, 0, 2, 1), -5760), ((0, 0, 2, 2), 40320), ((0, 0, 3, 1), -28800),
  ((0, 0, 4, 0), 14400), ((0, 1, 0, 1), 5760), ((0, 1, 0, 2), -23040), ((0, 1, 0, 3), -12960),
  ((0, 1, 1, 1), 34560), ((0, 1, 1, 2), -11520), ((0, 1, 2, 0), -28800), ((0, 1, 2, 1), 14400),
  ((0, 1, 3, 0), -28800), ((0, 2, 0, 0), 14400), ((0, 2, 0, 1), 4320), ((0, 2, 0, 2), 48960),
  ((0, 2, 1, 0), 28800), ((0, 2, 1, 1), -36000), ((0, 2, 2, 0), 64800), ((0, 3, 0, 0), -50400),
  ((0, 3, 0, 1), -25200), ((0, 3, 1, 0), -50400), ((0, 4, 0, 0), 44100), ((1, 0, 0, 1), 75185280),
  ((1, 0, 0, 2), -338344704), ((1, 0, 0, 3), 49248), ((1, 0, 1, 1), 375926400), ((1, 0, 1, 2), -54720),
  ((1, 0, 2, 0), -375926400), ((1, 0, 2, 1), 54720), ((1, 1, 0, 0), 375926400), ((1, 1, 0, 1), 187896960),
  ((1, 1, 0, 2), 24480), ((1, 1, 1, 0), 375926400), ((1, 1, 1, 1), -112320), ((1, 1, 2, 0), 57600),
  ((1, 2, 0, 0), -657928800), ((1, 2, 0, 1), 66960), ((1, 2, 1, 0), -57600), ((1, 3, 0, 0), 100800),
  ((2, 0, 0, 0), -751850400), ((2, 0, 0, 1), -684393120), ((2, 0, 0, 2), -134029632), ((2, 0, 0, 3), -2880576),
  ((2, 0, 0, 4), 6481296), ((2, 0, 1, 1), 149335200), ((2, 0, 1, 2), 3200640), ((2, 0, 1, 3), -14402880),
  ((2, 0, 2, 0), -149335200), ((2, 0, 2, 1), -3200640), ((2, 0, 2, 2), 22404480), ((2, 0, 3, 1), -16003200),
  ((2, 0, 4, 0), 8001600), ((2, 1, 0, 0), -602517600), ((2, 1, 0, 1), 77977680), ((2, 1, 0, 2), -12802560),
  ((2, 1, 0, 3), -7201440), ((2, 1, 1, 0), 149335200), ((2, 1, 1, 1), 19203840), ((2, 1, 1, 2), -6401280),
  ((2, 1, 2, 0), -16003200), ((2, 1, 2, 1), 8001600), ((2, 1, 3, 0), -16003200), ((2, 2, 0, 0), -253277400),
  ((2, 2, 0, 1), 2400480), ((2, 2, 0, 2), 27205440), ((2, 2, 1, 0), 16003200), ((2, 2, 1, 1), -20004000),
  ((2, 2, 2, 0), 36007200), ((2, 3, 0, 0), -28005600), ((2, 3, 0, 1), -14002800), ((2, 3, 1, 0), -28005600),
  ((2, 4, 0, 0), 24504900), ((3, 0, 0, 0), 1675245600), ((3, 0, 0, 1), -302670960), ((3, 0, 0, 2), 79122144),
  ((3, 0, 0, 3), 27365472), ((3, 0, 1, 1), -94670400), ((3, 0, 1, 2), -30406080), ((3, 0, 2, 0), 94670400),
  ((3, 0, 2, 1), 30406080), ((3, 1, 0, 0), -393340800), ((3, 1, 0, 1), -84142560), ((3, 1, 0, 2), 13602720),
  ((3, 1, 1, 0), -94670400), ((3, 1, 1, 1), -62412480), ((3, 1, 2, 0), 32006400), ((3, 2, 0, 0), 133666800),
  ((3, 2, 0, 1), 37207440), ((3, 2, 1, 0), -32006400), ((3, 3, 0, 0), 56011200), ((4, 0, 0, 0), 940987300),
  ((4, 0, 0, 1), 196677120), ((4, 0, 0, 2), -46729344), ((4, 0, 1, 1), 84016800), ((4, 0, 2, 0), -84016800),
  ((4, 1, 0, 0), 273357600), ((4, 1, 0, 1), 102820560), ((4, 1, 1, 0), 84016800), ((4, 2, 0, 0), -115023000),
  ((5, 0, 0, 0), -497019600), ((5, 0, 0, 1), -159631920), ((5, 1, 0, 0), -168033600), ((6, 0, 0, 0), 233044100)
]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
set_option linter.unusedVariables false in
private lemma bound_term_cos_0 (z1 z2 z3 z4 : ℝ) :
    let g1 := g4_1 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g2 := g4_2 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g3 := g4_3 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g4 := g4_4 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let gsum := g1 + g2 + g3 + g4
    ((2 / 5 : ℝ) * g1 - (1 / 5 : ℝ) * gsum) * (Real.cos ((9 / 10 : ℝ) + z1) - Real.cos (9 / 10 : ℝ)) ≤ evalPolyList z1 z2 z3 z4 term_cos_0 / (1200000000 : ℝ) := by
  intro g1 g2 g3 g4 gsum
  have h1 := cos_diff_poly_bound ((2 / 5 : ℝ) * g1 - (1 / 5 : ℝ) * gsum) (9 / 10 : ℝ) z1 (7833 / 10000 : ℝ) (777 / 1250 : ℝ) hs_d0 hc_d0
  have heq : ((2 / 5 : ℝ) * g1 - (1 / 5 : ℝ) * gsum) * (-(7833 / 10000 : ℝ) * z1 - (777 / 1250 : ℝ) / 2 * z1 ^ 2 + (7833 / 10000 : ℝ) / 6 * z1 ^ 3) +
      (3 / 40000 : ℝ) * ((2 / 5 : ℝ) * g1 - (1 / 5 : ℝ) * gsum) ^ 2 + (1 / 20000 : ℝ) * z1 ^ 2 + (1 / 30000 : ℝ) * z1 ^ 4 +
      ((1 / 24 : ℝ) + 1 / 120000) * ((2 / 5 : ℝ) * g1 - (1 / 5 : ℝ) * gsum) ^ 2 * z1 ^ 2 + (1 / 96 : ℝ) * z1 ^ 6 =
      evalPolyList z1 z2 z3 z4 term_cos_0 / (1200000000 : ℝ) := by
    simp only [term_cos_0, evalPolyList, mon4]
    dsimp only [g1, g2, g3, g4, gsum]
    simp only [g4_1, g4_2, g4_3, g4_4, N4, L4, uStar1, uStar2, uStar3, uStar4]
    ring
  linarith only [h1, heq]

private def term_sin_1 : List (Exp4 × ℤ) := [
  ((0, 0, 0, 4), 291600), ((0, 0, 1, 2), 129600), ((0, 0, 1, 3), -518400), ((0, 0, 2, 0), 14400),
  ((0, 0, 2, 1), -115200), ((0, 0, 2, 2), 813600), ((0, 0, 3, 0), 129600), ((0, 0, 3, 1), -518400),
  ((0, 0, 4, 0), 291600), ((0, 1, 0, 2), 1894838400), ((0, 1, 0, 3), -388800), ((0, 1, 1, 0), 421075200),
  ((0, 1, 1, 1), -1684387200), ((0, 1, 1, 2), -237600), ((0, 1, 2, 0), 1894708800), ((0, 1, 2, 1), 129600),
  ((0, 1, 3, 0), -583200), ((0, 2, 0, 0), -2526909600), ((0, 2, 0, 1), -1263225600), ((0, 2, 0, 2), 518902200),
  ((0, 2, 0, 4), 162032400), ((0, 2, 1, 0), -1779555600), ((0, 2, 1, 1), -460742400), ((0, 2, 1, 2), 72014400),
  ((0, 2, 1, 3), -288057600), ((0, 2, 2, 0), 527065800), ((0, 2, 2, 1), -64012800), ((0, 2, 2, 2), 452090400),
  ((0, 2, 3, 0), 72014400), ((0, 2, 3, 1), -288057600), ((0, 2, 4, 0), 162032400), ((0, 3, 0, 0), 2625631200),
  ((0, 3, 0, 1), -345848400), ((0, 3, 0, 2), -748022400), ((0, 3, 0, 3), -216043200), ((0, 3, 1, 0), -684999800),
  ((0, 3, 1, 1), 616899200), ((0, 3, 1, 2), -132026400), ((0, 3, 2, 0), -820036800), ((0, 3, 2, 1), 72014400),
  ((0, 3, 3, 0), -324064800), ((0, 4, 0, 0), 1616304625), ((0, 4, 0, 1), 498681600), ((0, 4, 0, 2), 639127800),
  ((0, 4, 1, 0), 874047600), ((0, 4, 1, 1), -288057600), ((0, 4, 2, 0), 729145800), ((0, 5, 0, 0), -1309039200),
  ((0, 5, 0, 1), -378075600), ((0, 5, 1, 0), -567113400), ((0, 6, 0, 0), 508724225), ((1, 0, 0, 2), -1894320000),
  ((1, 0, 0, 3), 648000), ((1, 0, 1, 0), -420960000), ((1, 0, 1, 1), 1683984000), ((1, 0, 1, 2), -1159200),
  ((1, 0, 2, 0), -1894449600), ((1, 0, 2, 1), 1166400), ((1, 0, 3, 0), -583200), ((1, 1, 0, 0), 6738120000),
  ((1, 1, 0, 1), 3368256000), ((1, 1, 0, 2), -1033894800), ((1, 1, 0, 4), -324064800), ((1, 1, 1, 0), -230176800),
  ((1, 1, 1, 1), 918374400), ((1, 1, 1, 2), -144028800), ((1, 1, 1, 3), 576115200), ((1, 1, 2, 0), -1048882800),
  ((1, 1, 2, 1), 128025600), ((1, 1, 2, 2), -904180800), ((1, 1, 3, 0), -144028800), ((1, 1, 3, 1), 576115200),
  ((1, 1, 4, 0), -324064800), ((1, 2, 0, 0), 5848106400), ((1, 2, 0, 1), 1265389200), ((1, 2, 0, 2), 2532124800),
  ((1, 2, 0, 3), 792158400), ((1, 2, 1, 0), 1077384600), ((1, 2, 1, 1), -2074742400), ((1, 2, 1, 2), -380076000),
  ((1, 2, 2, 0), 2604139200), ((1, 2, 2, 1), 504100800), ((1, 2, 3, 0), 324064800), ((1, 3, 0, 0), -3498719100),
  ((1, 3, 0, 1), -2519219200), ((1, 3, 0, 2), -384076800), ((1, 3, 1, 0), -1784102400), ((1, 3, 1, 1), -576115200),
  ((1, 4, 0, 0), 1813140000), ((1, 4, 0, 1), 630126000), ((1, 4, 1, 0), -567113400), ((1, 5, 0, 0), 917448450),
  ((2, 0, 0, 0), -4210980000), ((2, 0, 0, 1), -2104800000), ((2, 0, 0, 2), 514467000), ((2, 0, 0, 4), 162032400),
  ((2, 0, 1, 0), 2008566000), ((2, 0, 1, 1), -457632000), ((2, 0, 1, 2), 72014400), ((2, 0, 1, 3), -288057600),
  ((2, 0, 2, 0), 522400200), ((2, 0, 2, 1), -64012800), ((2, 0, 2, 2), 452090400), ((2, 0, 3, 0), 72014400),
  ((2, 0, 3, 1), -288057600), ((2, 0, 4, 0), 162032400), ((2, 1, 0, 0), -21464316000), ((2, 1, 0, 1), -1491030000),
  ((2, 1, 0, 2), -2820182400), ((2, 1, 0, 3), -936187200), ((2, 1, 1, 0), -107351400), ((2, 1, 1, 1), 2298787200),
  ((2, 1, 1, 2), 1156231200), ((2, 1, 2, 0), -2748168000), ((2, 1, 2, 1), -1224244800), ((2, 1, 3, 0), 324064800),
  ((2, 2, 0, 0), 421870950), ((2, 2, 0, 1), 4693593600), ((2, 2, 0, 2), -2974594800), ((2, 2, 1, 0), -540108000),
  ((2, 2, 1, 1), 3456691200), ((2, 2, 2, 0), -4050810000), ((2, 3, 0, 0), 8602257600), ((2, 3, 0, 1), 2484496800),
  ((2, 3, 1, 0), 3726745200), ((2, 4, 0, 0), -4845631425), ((3, 0, 0, 0), 12990060000), ((3, 0, 0, 1), 571230000),
  ((3, 0, 0, 2), 1036080000), ((3, 0, 0, 3), 360072000), ((3, 0, 1, 0), -283867000), ((3, 0, 1, 1), -840944000),
  ((3, 0, 1, 2), -644128800), ((3, 0, 2, 0), 964065600), ((3, 0, 2, 1), 648129600), ((3, 0, 3, 0), -324064800),
  ((3, 1, 0, 0), 3183114500), ((3, 1, 0, 1), -3824256000), ((3, 1, 0, 2), 4544908800), ((3, 1, 1, 0), 2936332800),
  ((3, 1, 1, 1), -4032806400), ((3, 1, 2, 0), 5185036800), ((3, 2, 0, 0), -23883278400), ((3, 2, 0, 1), -7597519200),
  ((3, 2, 1, 0), -1458291600), ((3, 3, 0, 0), -2234896900), ((4, 0, 0, 0), -1722279375), ((4, 0, 0, 1), 1151200000),
  ((4, 0, 0, 2), -1825365000), ((4, 0, 1, 0), -1486170000), ((4, 0, 1, 1), 1440288000), ((4, 0, 2, 0), -1863372600),
  ((4, 1, 0, 0), 21252420000), ((4, 1, 0, 1), 7111422000), ((4, 1, 1, 0), -3159631800), ((4, 2, 0, 0), 19135163775),
  ((5, 0, 0, 0), -6475500000), ((5, 0, 0, 1), -2250450000), ((5, 0, 1, 0), 2025405000), ((5, 1, 0, 0), -19822698750),
  ((6, 0, 0, 0), 6341890625)
]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
set_option linter.unusedVariables false in
private lemma bound_term_sin_1 (z1 z2 z3 z4 : ℝ) :
    let g1 := g4_1 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g2 := g4_2 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g3 := g4_3 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g4 := g4_4 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let gsum := g1 + g2 + g3 + g4
    (-g1 + g2) * (Real.sin ((1 / 2 : ℝ) + (z1 - z2)) - Real.sin (1 / 2 : ℝ)) ≤ evalPolyList z1 z2 z3 z4 term_sin_1 / (1200000000 : ℝ) := by
  intro g1 g2 g3 g4 gsum
  have h1 := sin_diff_poly_bound (-g1 + g2) (1 / 2 : ℝ) (z1 - z2) (2397 / 5000 : ℝ) (1097 / 1250 : ℝ) hs_d1 hc_d1
  have heq : (-g1 + g2) * ((1097 / 1250 : ℝ) * (z1 - z2) - (2397 / 5000 : ℝ) / 2 * (z1 - z2) ^ 2 - (1097 / 1250 : ℝ) / 6 * (z1 - z2) ^ 3) +
      (3 / 40000 : ℝ) * (-g1 + g2) ^ 2 + (1 / 20000 : ℝ) * (z1 - z2) ^ 2 + (1 / 30000 : ℝ) * (z1 - z2) ^ 4 +
      ((1 / 24 : ℝ) + 1 / 120000) * (-g1 + g2) ^ 2 * (z1 - z2) ^ 2 + (1 / 96 : ℝ) * (z1 - z2) ^ 6 =
      evalPolyList z1 z2 z3 z4 term_sin_1 / (1200000000 : ℝ) := by
    simp only [term_sin_1, evalPolyList, mon4]
    dsimp only [g1, g2, g3, g4, gsum]
    simp only [g4_1, g4_2, g4_3, g4_4, N4, L4, uStar1, uStar2, uStar3, uStar4]
    ring
  linarith only [h1, heq]

private def term_cos_1 : List (Exp4 × ℤ) := [
  ((0, 0, 0, 4), 46656), ((0, 0, 1, 2), -20736), ((0, 0, 1, 3), -103680), ((0, 0, 2, 0), 2304),
  ((0, 0, 2, 1), 23040), ((0, 0, 2, 2), 150912), ((0, 0, 3, 0), -20736), ((0, 0, 3, 1), -103680),
  ((0, 0, 4, 0), 46656), ((0, 1, 0, 2), 414222336), ((0, 1, 0, 3), 10368), ((0, 1, 1, 0), -92049408),
  ((0, 1, 1, 1), -460249344), ((0, 1, 1, 2), -104832), ((0, 1, 2, 0), 414243072), ((0, 1, 2, 1), 114048),
  ((0, 1, 3, 0), -93312), ((0, 2, 0, 0), 92107104), ((0, 2, 0, 1), 46024704), ((0, 2, 0, 2), -378959328),
  ((0, 2, 0, 4), 25925184), ((0, 2, 1, 0), -330009024), ((0, 2, 1, 1), 421056192), ((0, 2, 1, 2), -11522304),
  ((0, 2, 1, 3), -57611520), ((0, 2, 2, 0), -377632992), ((0, 2, 2, 1), 12802560), ((0, 2, 2, 2), 83856768),
  ((0, 2, 3, 0), -11522304), ((0, 2, 3, 1), -57611520), ((0, 2, 4, 0), 25925184), ((0, 3, 0, 0), 640639488),
  ((0, 3, 0, 1), -42106656), ((0, 3, 0, 2), -57511296), ((0, 3, 0, 3), 5761152), ((0, 3, 1, 0), 391740192),
  ((0, 3, 1, 1), 62621184), ((0, 3, 1, 2), -58251648), ((0, 3, 2, 0), -45988992), ((0, 3, 2, 1), 63372672),
  ((0, 3, 3, 0), -51850368), ((0, 4, 0, 0), -677343260), ((0, 4, 0, 1), -6390144), ((0, 4, 0, 2), 91058208),
  ((0, 4, 1, 0), 37347264), ((0, 4, 1, 1), -106581312), ((0, 4, 2, 0), 116663328), ((0, 5, 0, 0), -100644768),
  ((0, 5, 0, 1), 10082016), ((0, 5, 1, 0), -90738144), ((0, 6, 0, 0), 91895876), ((1, 0, 0, 2), -414097920),
  ((1, 0, 0, 3), 51840), ((1, 0, 1, 0), 92021760), ((1, 0, 1, 1), 460097280), ((1, 0, 1, 2), 35712),
  ((1, 0, 2, 0), -414118656), ((1, 0, 2, 1), -51840), ((1, 0, 3, 0), 93312), ((1, 1, 0, 0), 368082240),
  ((1, 1, 0, 1), 184112640), ((1, 1, 0, 2), 757925568), ((1, 1, 0, 4), -51850368), ((1, 1, 1, 0), 659893632),
  ((1, 1, 1, 1), -842174592), ((1, 1, 1, 2), 23044608), ((1, 1, 1, 3), 115223040), ((1, 1, 2, 0), 755265984),
  ((1, 1, 2, 1), -25605120), ((1, 1, 2, 2), -167713536), ((1, 1, 3, 0), 23044608), ((1, 1, 3, 1), 115223040),
  ((1, 1, 4, 0), -51850368), ((1, 2, 0, 0), -2427198336), ((1, 2, 0, 1), -126319968), ((1, 2, 0, 2), 241667712),
  ((1, 2, 0, 3), 17283456), ((1, 2, 1, 0), -1190583648), ((1, 2, 1, 1), -272360448), ((1, 2, 1, 2), 136347264),
  ((1, 2, 2, 0), 207100800), ((1, 2, 2, 1), -155551104), ((1, 2, 3, 0), 155551104), ((1, 3, 0, 0), 2632691312),
  ((1, 3, 0, 1), -5098752), ((1, 3, 0, 2), -360392064), ((1, 3, 1, 0), -218522880), ((1, 3, 1, 1), 391758336),
  ((1, 3, 2, 0), -466653312), ((1, 4, 0, 0), 624208032), ((1, 4, 0, 1), 10082016), ((1, 4, 1, 0), 453690720),
  ((1, 5, 0, 0), -551375256), ((2, 0, 0, 0), -460106400), ((2, 0, 0, 1), -230054400), ((2, 0, 0, 2), -379225440),
  ((2, 0, 0, 4), 25925184), ((2, 0, 1, 0), -329822400), ((2, 0, 1, 1), 421429440), ((2, 0, 1, 2), -11522304),
  ((2, 0, 1, 3), -57611520), ((2, 0, 2, 0), -377912928), ((2, 0, 2, 1), 12802560), ((2, 0, 2, 2), 83856768),
  ((2, 0, 3, 0), -11522304), ((2, 0, 3, 1), -57611520), ((2, 0, 4, 0), 25925184), ((2, 1, 0, 0), 1689811200),
  ((2, 1, 0, 1), 378928800), ((2, 1, 0, 2), -310801536), ((2, 1, 0, 3), -51850368), ((2, 1, 1, 0), 1206226656),
  ((2, 1, 1, 1), 356857344), ((2, 1, 1, 2), -97939584), ((2, 1, 2, 0), -276234624), ((2, 1, 2, 1), 120984192),
  ((2, 1, 3, 0), -155551104), ((2, 2, 0, 0), -2651045448), ((2, 2, 0, 1), 99726336), ((2, 2, 0, 2), 390798144),
  ((2, 2, 1, 0), 466051968), ((2, 2, 1, 1), -362952576), ((2, 2, 2, 0), 544428864), ((2, 3, 0, 0), -1317850560),
  ((2, 3, 0, 1), -158431680), ((2, 3, 1, 0), -751830336), ((2, 4, 0, 0), 1106223708), ((3, 0, 0, 0), 96374400),
  ((3, 0, 0, 1), -210688800), ((3, 0, 0, 2), 126645120), ((3, 0, 0, 3), 28805760), ((3, 0, 1, 0), -407383200),
  ((3, 0, 1, 1), -147118080), ((3, 0, 1, 2), 19843968), ((3, 0, 2, 0), 115122816), ((3, 0, 2, 1), -28805760),
  ((3, 0, 3, 0), 51850368), ((3, 1, 0, 0), 113390000), ((3, 1, 0, 1), -158595840), ((3, 1, 0, 2), -64652928),
  ((3, 1, 1, 0), -425924352), ((3, 1, 1, 1), -23044608), ((3, 1, 2, 0), -155551104), ((3, 2, 0, 0), 1007349696),
  ((3, 2, 0, 1), 210282048), ((3, 2, 1, 0), 440728128), ((3, 3, 0, 0), -749059792), ((4, 0, 0, 0), 582727300),
  ((4, 0, 0, 1), 70358400), ((4, 0, 0, 2), -56811360), ((4, 0, 1, 0), 141048000), ((4, 0, 1, 1), 100820160),
  ((4, 0, 2, 0), -38887776), ((4, 1, 0, 0), -54756000), ((4, 1, 0, 1), -36007200), ((4, 1, 1, 0), 12962592),
  ((4, 2, 0, 0), -21521796), ((5, 0, 0, 0), -158306400), ((5, 0, 0, 1), -36007200), ((5, 0, 1, 0), -64812960),
  ((5, 1, 0, 0), 70829160), ((6, 0, 0, 0), 53008100)
]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
set_option linter.unusedVariables false in
private lemma bound_term_cos_1 (z1 z2 z3 z4 : ℝ) :
    let g1 := g4_1 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g2 := g4_2 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g3 := g4_3 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g4 := g4_4 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let gsum := g1 + g2 + g3 + g4
    ((2 / 5 : ℝ) * g1 + (2 / 5 : ℝ) * g2) * (Real.cos ((1 / 2 : ℝ) + (z1 - z2)) - Real.cos (1 / 2 : ℝ)) ≤ evalPolyList z1 z2 z3 z4 term_cos_1 / (1200000000 : ℝ) := by
  intro g1 g2 g3 g4 gsum
  have h1 := cos_diff_poly_bound ((2 / 5 : ℝ) * g1 + (2 / 5 : ℝ) * g2) (1 / 2 : ℝ) (z1 - z2) (2397 / 5000 : ℝ) (1097 / 1250 : ℝ) hs_d1 hc_d1
  have heq : ((2 / 5 : ℝ) * g1 + (2 / 5 : ℝ) * g2) * (-(2397 / 5000 : ℝ) * (z1 - z2) - (1097 / 1250 : ℝ) / 2 * (z1 - z2) ^ 2 + (2397 / 5000 : ℝ) / 6 * (z1 - z2) ^ 3) +
      (3 / 40000 : ℝ) * ((2 / 5 : ℝ) * g1 + (2 / 5 : ℝ) * g2) ^ 2 + (1 / 20000 : ℝ) * (z1 - z2) ^ 2 + (1 / 30000 : ℝ) * (z1 - z2) ^ 4 +
      ((1 / 24 : ℝ) + 1 / 120000) * ((2 / 5 : ℝ) * g1 + (2 / 5 : ℝ) * g2) ^ 2 * (z1 - z2) ^ 2 + (1 / 96 : ℝ) * (z1 - z2) ^ 6 =
      evalPolyList z1 z2 z3 z4 term_cos_1 / (1200000000 : ℝ) := by
    simp only [term_cos_1, evalPolyList, mon4]
    dsimp only [g1, g2, g3, g4, gsum]
    simp only [g4_1, g4_2, g4_3, g4_4, N4, L4, uStar1, uStar2, uStar3, uStar4]
    ring
  linarith only [h1, heq]

private def term_sin_2 : List (Exp4 × ℤ) := [
  ((0, 0, 0, 2), 14400), ((0, 0, 0, 3), 14400), ((0, 0, 0, 4), 3600), ((0, 0, 1, 1), 458457600),
  ((0, 0, 1, 2), 229185600), ((0, 0, 1, 3), -21600), ((0, 0, 2, 0), -1375442400), ((0, 0, 2, 1), -616766400),
  ((0, 0, 2, 2), 43494000), ((0, 0, 2, 3), 8001600), ((0, 0, 2, 4), 2000400), ((0, 0, 3, 0), -212760000),
  ((0, 0, 3, 1), -230813600), ((0, 0, 3, 2), -86221600), ((0, 0, 3, 3), -12002400), ((0, 0, 4, 0), 301326400),
  ((0, 0, 4, 1), 186650400), ((0, 0, 4, 2), 18003600), ((0, 0, 6, 0), 12500000), ((0, 1, 0, 1), -458414400),
  ((0, 1, 0, 2), -229142400), ((0, 1, 0, 3), 32400), ((0, 1, 1, 0), 3438571200), ((0, 1, 1, 1), 1577311200),
  ((0, 1, 1, 2), -87020400), ((0, 1, 1, 3), -16003200), ((0, 1, 1, 4), -4000800), ((0, 1, 2, 0), 744660000),
  ((0, 1, 2, 1), 769635600), ((0, 1, 2, 2), 282669600), ((0, 1, 2, 3), 42008400), ((0, 1, 3, 0), -1391956000),
  ((0, 1, 3, 1), -875934000), ((0, 1, 3, 2), -90018000), ((0, 1, 5, 0), -75000000), ((0, 2, 0, 0), -2063096400),
  ((0, 2, 0, 1), -960512400), ((0, 2, 0, 2), 43534500), ((0, 2, 0, 3), 8001600), ((0, 2, 0, 4), 2000400),
  ((0, 2, 1, 0), -851040000), ((0, 2, 1, 1), -846830400), ((0, 2, 1, 2), -306674400), ((0, 2, 1, 3), -48009600),
  ((0, 2, 2, 0), 2385913200), ((0, 2, 2, 1), 1525903200), ((0, 2, 2, 2), 166533300), ((0, 2, 4, 0), 187500000),
  ((0, 3, 0, 0), 319140000), ((0, 3, 0, 1), 308008400), ((0, 3, 0, 2), 110226400), ((0, 3, 0, 3), 18003600),
  ((0, 3, 1, 0), -1801264000), ((0, 3, 1, 1), -1170606000), ((0, 3, 1, 2), -135027000), ((0, 3, 3, 0), -250000000),
  ((0, 4, 0, 0), 505980400), ((0, 4, 0, 1), 333986400), ((0, 4, 0, 2), 40508100), ((0, 4, 2, 0), 187500000),
  ((0, 5, 1, 0), -75000000), ((0, 6, 0, 0), 12500000), ((1, 0, 0, 1), -72000), ((1, 0, 0, 2), -201600),
  ((1, 0, 0, 3), -82800), ((1, 0, 1, 0), -1146144000), ((1, 0, 1, 1), -2635634400), ((1, 0, 1, 2), 442800),
  ((1, 0, 2, 0), 6011877600), ((1, 0, 2, 1), -448381200), ((1, 0, 2, 2), -112022400), ((1, 0, 2, 3), -46009200),
  ((1, 0, 3, 0), 1268504000), ((1, 0, 3, 1), 991548400), ((1, 0, 3, 2), 246049200), ((1, 0, 4, 0), -1679853600),
  ((1, 0, 4, 1), -324064800), ((1, 1, 0, 0), 1146036000), ((1, 1, 0, 1), 2635137600), ((1, 1, 0, 2), -664200),
  ((1, 1, 1, 0), -15117760800), ((1, 1, 1, 1), 897345600), ((1, 1, 1, 2), 224044800), ((1, 1, 1, 3), 92018400),
  ((1, 1, 2, 0), -4344234000), ((1, 1, 2, 1), -3250700400), ((1, 1, 2, 2), -861172200), ((1, 1, 3, 0), 7883406000),
  ((1, 1, 3, 1), 1620324000), ((1, 2, 0, 0), 9105591600), ((1, 2, 0, 1), -449110200), ((1, 2, 0, 2), -112022400),
  ((1, 2, 0, 3), -46009200), ((1, 2, 1, 0), 4882956000), ((1, 2, 1, 1), 3526755600), ((1, 2, 1, 2), 984196800),
  ((1, 2, 2, 0), -13733128800), ((1, 2, 2, 1), -2997599400), ((1, 3, 0, 0), -1807226000), ((1, 3, 0, 1), -1267603600),
  ((1, 3, 0, 2), -369073800), ((1, 3, 1, 0), 10535454000), ((1, 3, 1, 1), 2430486000), ((1, 4, 0, 0), -3005877600),
  ((1, 4, 0, 1), -729145800), ((2, 0, 0, 0), 90000), ((2, 0, 0, 1), 738000), ((2, 0, 0, 2), 638100),
  ((2, 0, 1, 0), 5156676000), ((2, 0, 1, 1), -2721600), ((2, 0, 2, 0), 850484400), ((2, 0, 2, 1), 410082000),
  ((2, 0, 2, 2), 354570900), ((2, 0, 3, 0), -1939986000), ((2, 0, 3, 1), -1512302400), ((2, 0, 4, 0), 1458291600),
  ((2, 1, 0, 0), -5155704000), ((2, 1, 0, 1), 4082400), ((2, 1, 1, 0), -1703593200), ((2, 1, 1, 1), -820164000),
  ((2, 1, 1, 2), -709141800), ((2, 1, 2, 0), 6360066000), ((2, 1, 2, 1), 5293058400), ((2, 1, 3, 0), -7291458000),
  ((2, 2, 0, 0), 853764900), ((2, 2, 0, 1), 410082000), ((2, 2, 0, 2), 354570900), ((2, 2, 1, 0), -6900174000),
  ((2, 2, 1, 1), -6049209600), ((2, 2, 2, 0), 13489197300), ((2, 3, 0, 0), 2480094000), ((2, 3, 0, 1), 2268453600),
  ((2, 3, 1, 0), -10937187000), ((2, 4, 0, 0), 3281156100), ((3, 0, 0, 0), -810000), ((3, 0, 0, 1), -1863000),
  ((3, 0, 1, 0), 4374000), ((3, 0, 2, 0), -450090000), ((3, 0, 2, 1), -1035207000), ((3, 0, 3, 0), 2430486000),
  ((3, 1, 0, 0), -6561000), ((3, 1, 1, 0), 900180000), ((3, 1, 1, 1), 2070414000), ((3, 1, 2, 0), -8506701000),
  ((3, 2, 0, 0), -450090000), ((3, 2, 0, 1), -1035207000), ((3, 2, 1, 0), 9721944000), ((3, 3, 0, 0), -3645729000),
  ((4, 0, 0, 0), 1822500), ((4, 0, 2, 0), 1012702500), ((4, 1, 1, 0), -2025405000), ((4, 2, 0, 0), 1012702500)
]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
set_option linter.unusedVariables false in
private lemma bound_term_sin_2 (z1 z2 z3 z4 : ℝ) :
    let g1 := g4_1 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g2 := g4_2 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g3 := g4_3 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g4 := g4_4 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let gsum := g1 + g2 + g3 + g4
    (-g2 + g3) * (Real.sin ((3 / 10 : ℝ) + (z2 - z3)) - Real.sin (3 / 10 : ℝ)) ≤ evalPolyList z1 z2 z3 z4 term_sin_2 / (1200000000 : ℝ) := by
  intro g1 g2 g3 g4 gsum
  have h1 := sin_diff_poly_bound (-g2 + g3) (3 / 10 : ℝ) (z2 - z3) (591 / 2000 : ℝ) (9553 / 10000 : ℝ) hs_d2 hc_d2
  have heq : (-g2 + g3) * ((9553 / 10000 : ℝ) * (z2 - z3) - (591 / 2000 : ℝ) / 2 * (z2 - z3) ^ 2 - (9553 / 10000 : ℝ) / 6 * (z2 - z3) ^ 3) +
      (3 / 40000 : ℝ) * (-g2 + g3) ^ 2 + (1 / 20000 : ℝ) * (z2 - z3) ^ 2 + (1 / 30000 : ℝ) * (z2 - z3) ^ 4 +
      ((1 / 24 : ℝ) + 1 / 120000) * (-g2 + g3) ^ 2 * (z2 - z3) ^ 2 + (1 / 96 : ℝ) * (z2 - z3) ^ 6 =
      evalPolyList z1 z2 z3 z4 term_sin_2 / (1200000000 : ℝ) := by
    simp only [term_sin_2, evalPolyList, mon4]
    dsimp only [g1, g2, g3, g4, gsum]
    simp only [g4_1, g4_2, g4_3, g4_4, N4, L4, uStar1, uStar2, uStar3, uStar4]
    ring
  linarith only [h1, heq]

private def term_cos_2 : List (Exp4 × ℤ) := [
  ((0, 0, 0, 2), 2304), ((0, 0, 0, 3), 2304), ((0, 0, 0, 4), 576), ((0, 0, 1, 1), -56740608),
  ((0, 0, 1, 2), -28372608), ((0, 0, 1, 3), -1152), ((0, 0, 2, 0), 56798304), ((0, 0, 2, 1), 120079104),
  ((0, 0, 2, 2), 47135232), ((0, 0, 2, 3), 1280256), ((0, 0, 2, 4), 320064), ((0, 0, 3, 0), -91708800),
  ((0, 0, 3, 1), -38958912), ((0, 0, 3, 2), 2167488), ((0, 0, 3, 3), -640128), ((0, 0, 4, 0), -8135744),
  ((0, 0, 4, 1), -3447744), ((0, 0, 4, 2), 320064), ((0, 0, 6, 0), 12500000), ((0, 1, 0, 1), 56724480),
  ((0, 1, 0, 2), 28356480), ((0, 1, 0, 3), -2880), ((0, 1, 1, 0), 84995520), ((0, 1, 1, 1), -140854080),
  ((0, 1, 1, 2), -94266432), ((0, 1, 1, 3), -2560512), ((0, 1, 1, 4), -640128), ((0, 1, 2, 0), -45854400),
  ((0, 1, 2, 1), -52575456), ((0, 1, 2, 2), -15464256), ((0, 1, 2, 3), -320064), ((0, 1, 3, 0), 8408768),
  ((0, 1, 3, 1), 6204768), ((0, 1, 3, 2), 960192), ((0, 1, 5, 0), -75000000), ((0, 2, 0, 0), -141765600),
  ((0, 2, 0, 1), 20803200), ((0, 2, 0, 2), 47138256), ((0, 2, 0, 3), 1280256), ((0, 2, 0, 4), 320064),
  ((0, 2, 1, 0), 366835200), ((0, 2, 1, 1), 222027648), ((0, 2, 1, 2), 24426048), ((0, 2, 1, 3), 2560512),
  ((0, 2, 2, 0), 39271296), ((0, 2, 2, 1), 17755296), ((0, 2, 2, 2), -880176), ((0, 2, 4, 0), 187500000),
  ((0, 3, 0, 0), -229272000), ((0, 3, 0, 1), -130493280), ((0, 3, 0, 2), -11129280), ((0, 3, 0, 3), -1600320),
  ((0, 3, 1, 0), -71225920), ((0, 3, 1, 1), -40333920), ((0, 3, 1, 2), -2400480), ((0, 3, 3, 0), -250000000),
  ((0, 4, 0, 0), 31681600), ((0, 4, 0, 1), 19821600), ((0, 4, 0, 2), 2000400), ((0, 4, 2, 0), 187500000),
  ((0, 5, 1, 0), -75000000), ((0, 6, 0, 0), 12500000), ((1, 0, 0, 1), 11520), ((1, 0, 0, 2), -9216),
  ((1, 0, 0, 3), -7488), ((1, 0, 1, 0), -141851520), ((1, 0, 1, 1), 184421952), ((1, 0, 1, 2), 17856),
  ((1, 0, 2, 0), -26060736), ((1, 0, 2, 1), -291662688), ((1, 0, 2, 2), -5121024), ((1, 0, 2, 3), -4160832),
  ((1, 0, 3, 0), 429928320), ((1, 0, 3, 1), -14088672), ((1, 0, 3, 2), 9921984), ((1, 0, 4, 0), 31029696),
  ((1, 0, 4, 1), -5761152), ((1, 1, 0, 0), 141811200), ((1, 1, 0, 1), -184317120), ((1, 1, 0, 2), 44640),
  ((1, 1, 1, 0), -841615680), ((1, 1, 1, 1), 583252800), ((1, 1, 1, 2), 10242048), ((1, 1, 1, 3), 8321664),
  ((1, 1, 2, 0), 132224160), ((1, 1, 2, 1), 100517664), ((1, 1, 2, 2), 4960992), ((1, 1, 3, 0), -55842912),
  ((1, 1, 3, 1), -17283456), ((1, 2, 0, 0), 867422400), ((1, 2, 0, 1), -291717120), ((1, 2, 0, 2), -5121024),
  ((1, 2, 0, 3), -4160832), ((1, 2, 1, 0), -1554233280), ((1, 2, 1, 1), -158769312), ((1, 2, 1, 2), -39687936),
  ((1, 2, 2, 0), -159797664), ((1, 2, 2, 1), 15843168), ((1, 3, 0, 0), 992080800), ((1, 3, 0, 1), 72340320),
  ((1, 3, 0, 2), 24804960), ((1, 3, 1, 0), 363005280), ((1, 3, 1, 1), 43208640), ((1, 4, 0, 0), -178394400),
  ((1, 4, 0, 1), -36007200), ((2, 0, 0, 0), 14400), ((2, 0, 0, 1), -89280), ((2, 0, 0, 2), -1584),
  ((2, 0, 1, 0), 638383680), ((2, 0, 1, 1), -41472), ((2, 0, 2, 0), -1023675744), ((2, 0, 2, 1), -49609920),
  ((2, 0, 2, 2), -880176), ((2, 0, 3, 0), -48768480), ((2, 0, 3, 1), -23044608), ((2, 0, 4, 0), 25925184),
  ((2, 1, 0, 0), -638020800), ((2, 1, 0, 1), -103680), ((2, 1, 1, 0), 2047678080), ((2, 1, 1, 1), 99219840),
  ((2, 1, 1, 2), 1760352), ((2, 1, 2, 0), 347945760), ((2, 1, 2, 1), -11522304), ((2, 1, 3, 0), 77775552),
  ((2, 2, 0, 0), -1023430800), ((2, 2, 0, 1), -49609920), ((2, 2, 0, 2), -880176), ((2, 2, 1, 0), -549586080),
  ((2, 2, 1, 1), 92178432), ((2, 2, 2, 0), -71294256), ((2, 3, 0, 0), 250408800), ((2, 3, 0, 1), -57611520),
  ((2, 3, 1, 0), -194438880), ((2, 4, 0, 0), 162032400), ((3, 0, 0, 0), -129600), ((3, 0, 0, 1), 168480),
  ((3, 0, 1, 0), -233280), ((3, 0, 2, 0), -72014400), ((3, 0, 2, 1), 93618720), ((3, 0, 3, 0), -129625920),
  ((3, 1, 0, 0), -583200), ((3, 1, 1, 0), 144028800), ((3, 1, 1, 1), -187237440), ((3, 1, 2, 0), -64812960),
  ((3, 2, 0, 0), -72014400), ((3, 2, 0, 1), 93618720), ((3, 2, 1, 0), 518503680), ((3, 3, 0, 0), -324064800),
  ((4, 0, 0, 0), 291600), ((4, 0, 2, 0), 162032400), ((4, 1, 1, 0), -324064800), ((4, 2, 0, 0), 162032400)
]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
set_option linter.unusedVariables false in
private lemma bound_term_cos_2 (z1 z2 z3 z4 : ℝ) :
    let g1 := g4_1 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g2 := g4_2 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g3 := g4_3 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g4 := g4_4 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let gsum := g1 + g2 + g3 + g4
    ((2 / 5 : ℝ) * g2 + (2 / 5 : ℝ) * g3) * (Real.cos ((3 / 10 : ℝ) + (z2 - z3)) - Real.cos (3 / 10 : ℝ)) ≤ evalPolyList z1 z2 z3 z4 term_cos_2 / (1200000000 : ℝ) := by
  intro g1 g2 g3 g4 gsum
  have h1 := cos_diff_poly_bound ((2 / 5 : ℝ) * g2 + (2 / 5 : ℝ) * g3) (3 / 10 : ℝ) (z2 - z3) (591 / 2000 : ℝ) (9553 / 10000 : ℝ) hs_d2 hc_d2
  have heq : ((2 / 5 : ℝ) * g2 + (2 / 5 : ℝ) * g3) * (-(591 / 2000 : ℝ) * (z2 - z3) - (9553 / 10000 : ℝ) / 2 * (z2 - z3) ^ 2 + (591 / 2000 : ℝ) / 6 * (z2 - z3) ^ 3) +
      (3 / 40000 : ℝ) * ((2 / 5 : ℝ) * g2 + (2 / 5 : ℝ) * g3) ^ 2 + (1 / 20000 : ℝ) * (z2 - z3) ^ 2 + (1 / 30000 : ℝ) * (z2 - z3) ^ 4 +
      ((1 / 24 : ℝ) + 1 / 120000) * ((2 / 5 : ℝ) * g2 + (2 / 5 : ℝ) * g3) ^ 2 * (z2 - z3) ^ 2 + (1 / 96 : ℝ) * (z2 - z3) ^ 6 =
      evalPolyList z1 z2 z3 z4 term_cos_2 / (1200000000 : ℝ) := by
    simp only [term_cos_2, evalPolyList, mon4]
    dsimp only [g1, g2, g3, g4, gsum]
    simp only [g4_1, g4_2, g4_3, g4_4, N4, L4, uStar1, uStar2, uStar3, uStar4]
    ring
  linarith only [h1, heq]

private def term_sin_3 : List (Exp4 × ℤ) := [
  ((0, 0, 0, 2), -1375442400), ((0, 0, 0, 3), -671217600), ((0, 0, 0, 4), 230420800), ((0, 0, 0, 5), 124433600),
  ((0, 0, 0, 6), 20501600), ((0, 0, 1, 1), 2750884800), ((0, 0, 1, 2), 1555195200), ((0, 0, 1, 3), -992574400),
  ((0, 0, 1, 4), -497734400), ((0, 0, 1, 5), -107006400), ((0, 0, 2, 0), -1375442400), ((0, 0, 2, 1), -867508800),
  ((0, 0, 2, 2), 1630658400), ((0, 0, 2, 3), 684384800), ((0, 0, 2, 4), 227508000), ((0, 0, 3, 0), -16468800),
  ((0, 0, 3, 1), -1205291200), ((0, 0, 3, 2), -311084000), ((0, 0, 3, 3), -258001600), ((0, 0, 4, 0), 336790000),
  ((0, 0, 4, 1), -62216800), ((0, 0, 4, 2), 173497200), ((0, 0, 5, 0), 62216800), ((0, 0, 5, 1), -70999200),
  ((0, 0, 6, 0), 14500400), ((0, 1, 0, 1), -458457600), ((0, 1, 0, 2), -300120000), ((0, 1, 0, 3), 88988000),
  ((0, 1, 0, 4), 78220000), ((0, 1, 0, 5), 8001600), ((0, 1, 1, 0), 458457600), ((0, 1, 1, 1), 141811200),
  ((0, 1, 1, 2), -337840800), ((0, 1, 1, 3), -172443200), ((0, 1, 1, 4), -16003200), ((0, 1, 2, 0), 158294400),
  ((0, 1, 2, 1), 408739200), ((0, 1, 2, 2), 40008000), ((0, 1, 2, 3), -4000800), ((0, 1, 3, 0), -159900800),
  ((0, 1, 3, 1), 124433600), ((0, 1, 3, 2), 20004000), ((0, 1, 4, 0), -70218400), ((0, 1, 4, 1), -4000800),
  ((0, 1, 5, 0), -4000800), ((0, 2, 0, 0), 14400), ((0, 2, 0, 1), 401164800), ((0, 2, 0, 2), 70035000),
  ((0, 2, 0, 3), -100877800), ((0, 2, 0, 4), -12002400), ((0, 2, 1, 0), -401136000), ((0, 2, 1, 1), -140080800),
  ((0, 2, 1, 2), 318636600), ((0, 2, 1, 3), 42008400), ((0, 2, 2, 0), 70072800), ((0, 2, 2, 1), -334639800),
  ((0, 2, 2, 2), -39007800), ((0, 2, 3, 0), 116881000), ((0, 2, 4, 0), 9001800), ((0, 3, 0, 0), -25200),
  ((0, 3, 0, 1), -12600), ((0, 3, 0, 2), -14002800), ((0, 3, 0, 3), -7001400), ((0, 3, 1, 0), -12600),
  ((0, 3, 1, 1), 28005600), ((0, 3, 1, 2), 7001400), ((0, 3, 2, 0), -14002800), ((0, 3, 2, 1), 7001400),
  ((0, 3, 3, 0), -7001400), ((0, 4, 0, 0), 11025), ((0, 4, 0, 2), 6126225), ((0, 4, 1, 1), -12252450),
  ((0, 4, 2, 0), 6126225), ((1, 0, 0, 2), 6189177600), ((1, 0, 0, 3), 957031200), ((1, 0, 0, 4), -1679853600),
  ((1, 0, 0, 5), -216043200), ((1, 0, 1, 1), -12378355200), ((1, 0, 1, 2), -2871482400), ((1, 0, 1, 3), 6719414400),
  ((1, 0, 1, 4), 864172800), ((1, 0, 2, 0), 6189177600), ((1, 0, 2, 1), 2872065600), ((1, 0, 2, 2), -10079121600),
  ((1, 0, 2, 3), -1188237600), ((1, 0, 3, 0), -957614400), ((1, 0, 3, 1), 6719414400), ((1, 0, 3, 2), 540108000),
  ((1, 0, 4, 0), -1679853600), ((1, 0, 4, 1), 108021600), ((1, 0, 5, 0), -108021600), ((1, 1, 0, 1), 1489598400),
  ((1, 1, 0, 2), 230202000), ((1, 1, 0, 3), -620452400), ((1, 1, 0, 4), -160032000), ((1, 1, 1, 0), -1489598400),
  ((1, 1, 1, 1), -460886400), ((1, 1, 1, 2), 1861357200), ((1, 1, 1, 3), 372074400), ((1, 1, 2, 0), 230731200),
  ((1, 1, 2, 1), -1861357200), ((1, 1, 2, 2), -130026000), ((1, 1, 3, 0), 620452400), ((1, 1, 3, 1), -216043200),
  ((1, 1, 4, 0), 134026800), ((1, 2, 0, 0), -93600), ((1, 2, 0, 1), 293400), ((1, 2, 0, 2), -52010400),
  ((1, 2, 0, 3), 163032600), ((1, 2, 1, 0), -387000), ((1, 2, 1, 1), 104020800), ((1, 2, 1, 2), -541108200),
  ((1, 2, 2, 0), -52010400), ((1, 2, 2, 1), 593118600), ((1, 2, 3, 0), -215043000), ((1, 3, 0, 0), 81900),
  ((1, 3, 0, 2), 45509100), ((1, 3, 1, 1), -91018200), ((1, 3, 2, 0), 45509100), ((2, 0, 0, 1), 859608000),
  ((2, 0, 0, 2), 135545400), ((2, 0, 0, 3), -233313000), ((2, 0, 0, 4), 1428285600), ((2, 0, 1, 0), -859608000),
  ((2, 0, 1, 1), -271144800), ((2, 0, 1, 2), 699939000), ((2, 0, 1, 3), -5743148400), ((2, 0, 2, 0), 135626400),
  ((2, 0, 2, 1), -699939000), ((2, 0, 2, 2), 8674734600), ((2, 0, 3, 0), 233313000), ((2, 0, 3, 1), -5833166400),
  ((2, 0, 4, 0), 1473294600), ((2, 1, 0, 0), -54000), ((2, 1, 0, 1), 1236600), ((2, 1, 0, 2), -30006000),
  ((2, 1, 0, 3), 687137400), ((2, 1, 1, 0), -1290600), ((2, 1, 1, 1), 60012000), ((2, 1, 1, 2), -2091418200),
  ((2, 1, 2, 0), -30006000), ((2, 1, 2, 1), 2121424200), ((2, 1, 3, 0), -717143400), ((2, 2, 0, 0), 199350),
  ((2, 2, 0, 2), 110772150), ((2, 2, 1, 1), -221544300), ((2, 2, 2, 0), 110772150), ((3, 0, 0, 1), 729000),
  ((3, 0, 0, 3), 405081000), ((3, 0, 1, 0), -729000), ((3, 0, 1, 2), -1215243000), ((3, 0, 2, 1), 1215243000),
  ((3, 0, 3, 0), -405081000), ((3, 1, 0, 0), 175500), ((3, 1, 0, 2), 97519500), ((3, 1, 1, 1), -195039000),
  ((3, 1, 2, 0), 97519500), ((4, 0, 0, 0), 50625), ((4, 0, 0, 2), 28130625), ((4, 0, 1, 1), -56261250),
  ((4, 0, 2, 0), 28130625)
]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
set_option linter.unusedVariables false in
private lemma bound_term_sin_3 (z1 z2 z3 z4 : ℝ) :
    let g1 := g4_1 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g2 := g4_2 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g3 := g4_3 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g4 := g4_4 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let gsum := g1 + g2 + g3 + g4
    (-g3 + g4) * (Real.sin ((3 / 10 : ℝ) + (z3 - z4)) - Real.sin (3 / 10 : ℝ)) ≤ evalPolyList z1 z2 z3 z4 term_sin_3 / (1200000000 : ℝ) := by
  intro g1 g2 g3 g4 gsum
  have h1 := sin_diff_poly_bound (-g3 + g4) (3 / 10 : ℝ) (z3 - z4) (591 / 2000 : ℝ) (9553 / 10000 : ℝ) hs_d2 hc_d2
  have heq : (-g3 + g4) * ((9553 / 10000 : ℝ) * (z3 - z4) - (591 / 2000 : ℝ) / 2 * (z3 - z4) ^ 2 - (9553 / 10000 : ℝ) / 6 * (z3 - z4) ^ 3) +
      (3 / 40000 : ℝ) * (-g3 + g4) ^ 2 + (1 / 20000 : ℝ) * (z3 - z4) ^ 2 + (1 / 30000 : ℝ) * (z3 - z4) ^ 4 +
      ((1 / 24 : ℝ) + 1 / 120000) * (-g3 + g4) ^ 2 * (z3 - z4) ^ 2 + (1 / 96 : ℝ) * (z3 - z4) ^ 6 =
      evalPolyList z1 z2 z3 z4 term_sin_3 / (1200000000 : ℝ) := by
    simp only [term_sin_3, evalPolyList, mon4]
    dsimp only [g1, g2, g3, g4, gsum]
    simp only [g4_1, g4_2, g4_3, g4_4, N4, L4, uStar1, uStar2, uStar3, uStar4]
    ring
  linarith only [h1, heq]

private def term_cos_3 : List (Exp4 × ℤ) := [
  ((0, 0, 0, 2), 56798304), ((0, 0, 0, 3), -91708800), ((0, 0, 0, 4), -8135744), ((0, 0, 0, 6), 12500000),
  ((0, 0, 1, 1), -115392), ((0, 0, 1, 2), 148449408), ((0, 0, 1, 3), -72956800), ((0, 0, 1, 4), -6895488),
  ((0, 0, 1, 5), -75000000), ((0, 0, 2, 0), -56673696), ((0, 0, 2, 1), 6607104), ((0, 0, 2, 2), 226953792),
  ((0, 0, 2, 3), 29255232), ((0, 0, 2, 4), 188780256), ((0, 0, 3, 0), -63343104), ((0, 0, 3, 1), -202491904),
  ((0, 0, 3, 2), -43832256), ((0, 0, 3, 3), -253840768), ((0, 0, 4, 0), 56631232), ((0, 0, 4, 1), 27480768),
  ((0, 0, 4, 2), 191660832), ((0, 0, 5, 0), -6008256), ((0, 0, 5, 1), -76920384), ((0, 0, 6, 0), 12820064),
  ((0, 1, 0, 1), -56740608), ((0, 1, 0, 2), 63338496), ((0, 1, 0, 3), 52749888), ((0, 1, 0, 4), 3447744),
  ((0, 1, 1, 0), 56731392), ((0, 1, 1, 1), -126686208), ((0, 1, 1, 2), -163372992), ((0, 1, 1, 3), -18912000),
  ((0, 1, 1, 4), -1280256), ((0, 1, 2, 0), 63345408), ((0, 1, 2, 1), 168495168), ((0, 1, 2, 2), 34769280),
  ((0, 1, 2, 3), 4480896), ((0, 1, 3, 0), -57872064), ((0, 1, 3, 1), -26593536), ((0, 1, 3, 2), -5761152),
  ((0, 1, 4, 0), 7288512), ((0, 1, 4, 1), 3200640), ((0, 1, 5, 0), -640128), ((0, 2, 0, 0), 2304),
  ((0, 2, 0, 1), -49645728), ((0, 2, 0, 2), 81526032), ((0, 2, 0, 3), 7313808), ((0, 2, 0, 4), 320064),
  ((0, 2, 1, 0), 49637664), ((0, 2, 1, 1), -163056096), ((0, 2, 1, 2), -26422320), ((0, 2, 1, 3), -3520704),
  ((0, 2, 2, 0), 81528048), ((0, 2, 2, 1), 30903216), ((0, 2, 2, 2), 7521504), ((0, 2, 3, 0), -11794704),
  ((0, 2, 3, 1), -5761152), ((0, 2, 4, 0), 1440288), ((0, 3, 0, 0), 4032), ((0, 3, 0, 1), 2016),
  ((0, 3, 0, 2), 2240448), ((0, 3, 0, 3), 1120224), ((0, 3, 1, 0), -2016), ((0, 3, 1, 1), -4480896),
  ((0, 3, 1, 2), -3360672), ((0, 3, 2, 0), 2240448), ((0, 3, 2, 1), 3360672), ((0, 3, 3, 0), -1120224),
  ((0, 4, 0, 0), 1764), ((0, 4, 0, 2), 980196), ((0, 4, 1, 1), -1960392), ((0, 4, 2, 0), 980196),
  ((1, 0, 0, 2), -255332736), ((1, 0, 0, 3), 412689600), ((1, 0, 0, 4), 31029696), ((1, 0, 1, 1), -41472),
  ((1, 0, 1, 2), -412710336), ((1, 0, 1, 3), -85104000), ((1, 0, 1, 4), -11522304), ((1, 0, 2, 0), 255291264),
  ((1, 0, 2, 1), -412699968), ((1, 0, 2, 2), 23044608), ((1, 0, 2, 3), 17283456), ((1, 0, 3, 0), 412699968),
  ((1, 0, 3, 1), 85104000), ((1, 0, 3, 2), 5761152), ((1, 0, 4, 0), -54074304), ((1, 0, 4, 1), -17283456),
  ((1, 0, 5, 0), 5761152), ((1, 1, 0, 1), 326279232), ((1, 1, 0, 2), -527315232), ((1, 1, 0, 3), -28126752),
  ((1, 1, 0, 4), 5761152), ((1, 1, 1, 0), -326184768), ((1, 1, 1, 1), 1054677696), ((1, 1, 1, 2), 136870752),
  ((1, 1, 1, 3), 3200640), ((1, 1, 2, 0), -527349216), ((1, 1, 2, 1), -189361248), ((1, 1, 2, 2), -36807360),
  ((1, 1, 3, 0), 80617248), ((1, 1, 3, 1), 40968192), ((1, 1, 4, 0), -13122624), ((1, 2, 0, 0), -26496),
  ((1, 2, 0, 1), 4896), ((1, 2, 0, 2), -14722944), ((1, 2, 0, 3), 2720544), ((1, 2, 1, 0), 31392),
  ((1, 2, 1, 1), 29445888), ((1, 2, 1, 2), 12002400), ((1, 2, 2, 0), -14722944), ((1, 2, 2, 1), -32166432),
  ((1, 2, 3, 0), 17443488), ((1, 3, 0, 0), -23184), ((1, 3, 0, 2), -12882576), ((1, 3, 1, 1), 25765152),
  ((1, 3, 2, 0), -12882576), ((2, 0, 0, 1), -106388640), ((2, 0, 0, 2), 172000656), ((2, 0, 0, 3), 12929040),
  ((2, 0, 0, 4), 25925184), ((2, 0, 1, 0), 106371360), ((2, 0, 1, 1), -343823328), ((2, 0, 1, 2), -48389040),
  ((2, 0, 1, 3), -4800960), ((2, 0, 2, 0), 172004976), ((2, 0, 2, 1), 57990960), ((2, 0, 2, 2), -39847968),
  ((2, 0, 3, 0), -22530960), ((2, 0, 3, 1), -9601920), ((2, 0, 4, 0), 28325664), ((2, 1, 0, 0), 8640),
  ((2, 1, 0, 1), -114912), ((2, 1, 0, 2), 4800960), ((2, 1, 0, 3), -63852768), ((2, 1, 1, 0), -123552),
  ((2, 1, 1, 1), -9601920), ((2, 1, 1, 2), 59051808), ((2, 1, 2, 0), 4800960), ((2, 1, 2, 1), 73454688),
  ((2, 1, 3, 0), -68653728), ((2, 2, 0, 0), 83736), ((2, 2, 0, 2), 46529304), ((2, 2, 1, 1), -93058608),
  ((2, 2, 2, 0), 46529304), ((3, 0, 0, 1), 38880), ((3, 0, 0, 3), 21604320), ((3, 0, 1, 0), 38880),
  ((3, 0, 1, 2), -21604320), ((3, 0, 2, 1), -21604320), ((3, 0, 3, 0), 21604320), ((3, 1, 0, 0), -49680),
  ((3, 1, 0, 2), -27605520), ((3, 1, 1, 1), 55211040), ((3, 1, 2, 0), -27605520), ((4, 0, 0, 0), 8100),
  ((4, 0, 0, 2), 4500900), ((4, 0, 1, 1), -9001800), ((4, 0, 2, 0), 4500900)
]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
set_option linter.unusedVariables false in
private lemma bound_term_cos_3 (z1 z2 z3 z4 : ℝ) :
    let g1 := g4_1 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g2 := g4_2 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g3 := g4_3 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g4 := g4_4 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let gsum := g1 + g2 + g3 + g4
    ((2 / 5 : ℝ) * g3 + (2 / 5 : ℝ) * g4) * (Real.cos ((3 / 10 : ℝ) + (z3 - z4)) - Real.cos (3 / 10 : ℝ)) ≤ evalPolyList z1 z2 z3 z4 term_cos_3 / (1200000000 : ℝ) := by
  intro g1 g2 g3 g4 gsum
  have h1 := cos_diff_poly_bound ((2 / 5 : ℝ) * g3 + (2 / 5 : ℝ) * g4) (3 / 10 : ℝ) (z3 - z4) (591 / 2000 : ℝ) (9553 / 10000 : ℝ) hs_d2 hc_d2
  have heq : ((2 / 5 : ℝ) * g3 + (2 / 5 : ℝ) * g4) * (-(591 / 2000 : ℝ) * (z3 - z4) - (9553 / 10000 : ℝ) / 2 * (z3 - z4) ^ 2 + (591 / 2000 : ℝ) / 6 * (z3 - z4) ^ 3) +
      (3 / 40000 : ℝ) * ((2 / 5 : ℝ) * g3 + (2 / 5 : ℝ) * g4) ^ 2 + (1 / 20000 : ℝ) * (z3 - z4) ^ 2 + (1 / 30000 : ℝ) * (z3 - z4) ^ 4 +
      ((1 / 24 : ℝ) + 1 / 120000) * ((2 / 5 : ℝ) * g3 + (2 / 5 : ℝ) * g4) ^ 2 * (z3 - z4) ^ 2 + (1 / 96 : ℝ) * (z3 - z4) ^ 6 =
      evalPolyList z1 z2 z3 z4 term_cos_3 / (1200000000 : ℝ) := by
    simp only [term_cos_3, evalPolyList, mon4]
    dsimp only [g1, g2, g3, g4, gsum]
    simp only [g4_1, g4_2, g4_3, g4_4, N4, L4, uStar1, uStar2, uStar3, uStar4]
    ring
  linarith only [h1, heq]

private def term_sin_4 : List (Exp4 × ℤ) := [
  ((0, 0, 0, 2), -1175970000), ((0, 0, 0, 3), -1412754000), ((0, 0, 0, 4), 115036900), ((0, 0, 0, 5), 325644000),
  ((0, 0, 0, 6), 73012100), ((0, 0, 1, 1), 470376000), ((0, 0, 1, 2), 988360800), ((0, 0, 1, 3), -23198400),
  ((0, 0, 1, 4), -280840800), ((0, 0, 1, 5), -88017600), ((0, 0, 2, 0), 14400), ((0, 0, 2, 1), -705506400),
  ((0, 0, 2, 2), -63354000), ((0, 0, 2, 3), 209630400), ((0, 0, 2, 4), 98019600), ((0, 0, 3, 0), -43200),
  ((0, 0, 3, 1), -86400), ((0, 0, 3, 2), -24004800), ((0, 0, 3, 3), -48009600), ((0, 0, 4, 0), 32400),
  ((0, 0, 4, 2), 18003600), ((0, 1, 1, 1), 705564000), ((0, 1, 1, 2), 71413200), ((0, 1, 1, 3), -177624000),
  ((0, 1, 1, 4), -66013200), ((0, 1, 2, 0), 43200), ((0, 1, 2, 1), 86400), ((0, 1, 2, 2), 24004800),
  ((0, 1, 2, 3), 48009600), ((0, 1, 3, 0), -64800), ((0, 1, 3, 2), -36007200), ((0, 2, 0, 1), -1234737000),
  ((0, 2, 0, 2), -124973100), ((0, 2, 0, 3), 310842000), ((0, 2, 0, 4), 115523100), ((0, 2, 1, 0), -75600),
  ((0, 2, 1, 1), -151200), ((0, 2, 1, 2), -42008400), ((0, 2, 1, 3), -84016800), ((0, 2, 2, 0), 145800),
  ((0, 2, 2, 2), 81016200), ((0, 3, 1, 0), -113400), ((0, 3, 1, 2), -63012600), ((0, 4, 0, 0), 99225),
  ((0, 4, 0, 2), 55136025), ((1, 0, 0, 1), -1175940000), ((1, 0, 0, 2), 4584738000), ((1, 0, 0, 3), 772128000),
  ((1, 0, 0, 4), -1074138000), ((1, 0, 0, 5), -440088000), ((1, 0, 1, 0), -72000), ((1, 0, 1, 1), -2116548000),
  ((1, 0, 1, 2), -253671600), ((1, 0, 1, 3), 612888000), ((1, 0, 1, 4), 518103600), ((1, 0, 2, 0), -21600),
  ((1, 0, 2, 1), -691200), ((1, 0, 2, 2), -12002400), ((1, 0, 2, 3), -384076800), ((1, 0, 3, 0), 194400),
  ((1, 0, 3, 2), 108021600), ((1, 1, 0, 1), 1763910000), ((1, 1, 0, 2), 178533000), ((1, 1, 0, 3), -444060000),
  ((1, 1, 0, 4), -165033000), ((1, 1, 1, 1), 648000), ((1, 1, 1, 3), 360072000), ((1, 1, 2, 0), -356400),
  ((1, 1, 2, 2), -198039600), ((1, 2, 0, 0), 189000), ((1, 2, 0, 1), -756000), ((1, 2, 0, 2), 105021000),
  ((1, 2, 0, 3), -420084000), ((1, 2, 1, 0), 502200), ((1, 2, 1, 2), 279055800), ((1, 3, 0, 0), -283500),
  ((1, 3, 0, 2), -157531500), ((2, 0, 0, 0), 90000), ((2, 0, 0, 1), 2645145000), ((2, 0, 0, 2), 319249500),
  ((2, 0, 0, 3), -1066170000), ((2, 0, 0, 4), 552610500), ((2, 0, 1, 0), 486000), ((2, 0, 1, 1), -972000),
  ((2, 0, 1, 2), 270054000), ((2, 0, 1, 3), -540108000), ((2, 0, 2, 0), 48600), ((2, 0, 2, 2), 27005400),
  ((2, 1, 0, 0), -270000), ((2, 1, 0, 1), 1080000), ((2, 1, 0, 2), -150030000), ((2, 1, 0, 3), 600120000),
  ((2, 1, 1, 0), -243000), ((2, 1, 1, 2), -135027000), ((2, 2, 0, 0), -222750), ((2, 2, 0, 2), -123774750),
  ((3, 0, 0, 0), -405000), ((3, 0, 0, 1), 1620000), ((3, 0, 0, 2), -225045000), ((3, 0, 0, 3), 900180000),
  ((3, 0, 1, 0), -729000), ((3, 0, 1, 2), -405081000), ((3, 1, 0, 0), 607500), ((3, 1, 0, 2), 337567500),
  ((4, 0, 0, 0), 455625), ((4, 0, 0, 2), 253175625)
]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
set_option linter.unusedVariables false in
private lemma bound_term_sin_4 (z1 z2 z3 z4 : ℝ) :
    let g1 := g4_1 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g2 := g4_2 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g3 := g4_3 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g4 := g4_4 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let gsum := g1 + g2 + g3 + g4
    (-g4 - (1 / 2 : ℝ) * gsum) * (Real.sin ((-1 / 5 : ℝ) + z4) - Real.sin (-1 / 5 : ℝ)) ≤ evalPolyList z1 z2 z3 z4 term_sin_4 / (1200000000 : ℝ) := by
  intro g1 g2 g3 g4 gsum
  have h1 := sin_diff_poly_bound (-g4 - (1 / 2 : ℝ) * gsum) (-1 / 5 : ℝ) z4 (-1987 / 10000 : ℝ) (9801 / 10000 : ℝ) hs_d4 hc_d4
  have heq : (-g4 - (1 / 2 : ℝ) * gsum) * ((9801 / 10000 : ℝ) * z4 - (-1987 / 10000 : ℝ) / 2 * z4 ^ 2 - (9801 / 10000 : ℝ) / 6 * z4 ^ 3) +
      (3 / 40000 : ℝ) * (-g4 - (1 / 2 : ℝ) * gsum) ^ 2 + (1 / 20000 : ℝ) * z4 ^ 2 + (1 / 30000 : ℝ) * z4 ^ 4 +
      ((1 / 24 : ℝ) + 1 / 120000) * (-g4 - (1 / 2 : ℝ) * gsum) ^ 2 * z4 ^ 2 + (1 / 96 : ℝ) * z4 ^ 6 =
      evalPolyList z1 z2 z3 z4 term_sin_4 / (1200000000 : ℝ) := by
    simp only [term_sin_4, evalPolyList, mon4]
    dsimp only [g1, g2, g3, g4, gsum]
    simp only [g4_1, g4_2, g4_3, g4_4, N4, L4, uStar1, uStar2, uStar3, uStar4]
    ring
  linarith only [h1, heq]

private def term_cos_4 : List (Exp4 × ℤ) := [
  ((0, 0, 0, 2), 57290784), ((0, 0, 0, 3), -207909696), ((0, 0, 0, 4), 158046832), ((0, 0, 0, 5), 4405856),
  ((0, 0, 0, 6), 16420784), ((0, 0, 1, 1), -38157312), ((0, 0, 1, 2), 170412288), ((0, 0, 1, 3), -185677696),
  ((0, 0, 1, 4), -554368), ((0, 0, 1, 5), -8961792), ((0, 0, 2, 0), 2304), ((0, 0, 2, 1), -95402496),
  ((0, 0, 2, 2), 236533632), ((0, 0, 2, 3), 1173056), ((0, 0, 2, 4), 16323264), ((0, 0, 3, 0), 11520),
  ((0, 0, 3, 1), -23040), ((0, 0, 3, 2), 6401280), ((0, 0, 3, 3), -12802560), ((0, 0, 4, 0), 14400),
  ((0, 0, 4, 2), 8001600), ((0, 1, 1, 1), 95393280), ((0, 1, 1, 2), -235244160), ((0, 1, 1, 3), -6294080),
  ((0, 1, 1, 4), -11202240), ((0, 1, 2, 0), -11520), ((0, 1, 2, 1), 23040), ((0, 1, 2, 2), -6401280),
  ((0, 1, 2, 3), 12802560), ((0, 1, 3, 0), -28800), ((0, 1, 3, 2), -16003200), ((0, 2, 0, 1), -166938240),
  ((0, 2, 0, 2), 411677280), ((0, 2, 0, 3), 11014640), ((0, 2, 0, 4), 19603920), ((0, 2, 1, 0), 20160),
  ((0, 2, 1, 1), -40320), ((0, 2, 1, 2), 11202240), ((0, 2, 1, 3), -22404480), ((0, 2, 2, 0), 64800),
  ((0, 2, 2, 2), 36007200), ((0, 3, 1, 0), -50400), ((0, 3, 1, 2), -28005600), ((0, 4, 0, 0), 44100),
  ((0, 4, 0, 2), 24504900), ((1, 0, 0, 1), -95393280), ((1, 0, 0, 2), -70014336), ((1, 0, 0, 3), 759075392),
  ((1, 0, 0, 4), 31343296), ((1, 0, 0, 5), 35847168), ((1, 0, 1, 0), 11520), ((1, 0, 1, 1), 171721728),
  ((1, 0, 1, 2), -417111936), ((1, 0, 1, 3), -3647808), ((1, 0, 1, 4), -61132224), ((1, 0, 2, 0), 8064),
  ((1, 0, 2, 1), 133632), ((1, 0, 2, 2), 4480896), ((1, 0, 2, 3), 74254848), ((1, 0, 3, 0), -51840),
  ((1, 0, 3, 2), -28805760), ((1, 1, 0, 1), 238483200), ((1, 1, 0, 2), -588110400), ((1, 1, 0, 3), -15735200),
  ((1, 1, 0, 4), -28005600), ((1, 1, 1, 0), -57600), ((1, 1, 1, 1), -34560), ((1, 1, 1, 2), -32006400),
  ((1, 1, 1, 3), -19203840), ((1, 1, 2, 0), -20160), ((1, 1, 2, 2), -11202240), ((1, 2, 0, 0), 50400),
  ((1, 2, 0, 1), 161280), ((1, 2, 0, 2), 28005600), ((1, 2, 0, 3), 89617920), ((1, 2, 1, 0), -18720),
  ((1, 2, 1, 2), -10402080), ((1, 3, 0, 0), -126000), ((1, 3, 0, 2), -70014000), ((2, 0, 0, 0), 14400),
  ((2, 0, 0, 1), 71637120), ((2, 0, 0, 2), -168284064), ((2, 0, 0, 3), 46489680), ((2, 0, 0, 4), 73534704),
  ((2, 0, 1, 0), -60480), ((2, 0, 1, 1), -148608), ((2, 0, 1, 2), -33606720), ((2, 0, 1, 3), -82576512),
  ((2, 0, 2, 0), 25056), ((2, 0, 2, 2), 13922784), ((2, 1, 0, 0), -72000), ((2, 1, 0, 1), -230400),
  ((2, 1, 0, 2), -40008000), ((2, 1, 0, 3), -128025600), ((2, 1, 1, 0), 151200), ((2, 1, 1, 2), 84016800),
  ((2, 2, 0, 0), 52200), ((2, 2, 0, 2), 29005800), ((3, 0, 0, 0), -21600), ((3, 0, 0, 1), -69120),
  ((3, 0, 0, 2), -12002400), ((3, 0, 0, 3), -38407680), ((3, 0, 1, 0), 38880), ((3, 0, 1, 2), 21604320),
  ((3, 1, 0, 0), 54000), ((3, 1, 0, 2), 30006000), ((4, 0, 0, 0), 8100), ((4, 0, 0, 2), 4500900)
]
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
set_option linter.unusedVariables false in
private lemma bound_term_cos_4 (z1 z2 z3 z4 : ℝ) :
    let g1 := g4_1 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g2 := g4_2 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g3 := g4_3 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let g4 := g4_4 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
    let gsum := g1 + g2 + g3 + g4
    ((2 / 5 : ℝ) * g4 - (1 / 5 : ℝ) * gsum) * (Real.cos ((-1 / 5 : ℝ) + z4) - Real.cos (-1 / 5 : ℝ)) ≤ evalPolyList z1 z2 z3 z4 term_cos_4 / (1200000000 : ℝ) := by
  intro g1 g2 g3 g4 gsum
  have h1 := cos_diff_poly_bound ((2 / 5 : ℝ) * g4 - (1 / 5 : ℝ) * gsum) (-1 / 5 : ℝ) z4 (-1987 / 10000 : ℝ) (9801 / 10000 : ℝ) hs_d4 hc_d4
  have heq : ((2 / 5 : ℝ) * g4 - (1 / 5 : ℝ) * gsum) * (-(-1987 / 10000 : ℝ) * z4 - (9801 / 10000 : ℝ) / 2 * z4 ^ 2 + (-1987 / 10000 : ℝ) / 6 * z4 ^ 3) +
      (3 / 40000 : ℝ) * ((2 / 5 : ℝ) * g4 - (1 / 5 : ℝ) * gsum) ^ 2 + (1 / 20000 : ℝ) * z4 ^ 2 + (1 / 30000 : ℝ) * z4 ^ 4 +
      ((1 / 24 : ℝ) + 1 / 120000) * ((2 / 5 : ℝ) * g4 - (1 / 5 : ℝ) * gsum) ^ 2 * z4 ^ 2 + (1 / 96 : ℝ) * z4 ^ 6 =
      evalPolyList z1 z2 z3 z4 term_cos_4 / (1200000000 : ℝ) := by
    simp only [term_cos_4, evalPolyList, mon4]
    dsimp only [g1, g2, g3, g4, gsum]
    simp only [g4_1, g4_2, g4_3, g4_4, N4, L4, uStar1, uStar2, uStar3, uStar4]
    ring
  linarith only [h1, heq]

private def tPairList_0 : List (Exp4 × ℤ) := [
  ((0, 0, 0, 2), -876960), ((0, 0, 0, 3), -19323360), ((0, 0, 0, 4), -140230440), ((0, 0, 1, 2), 18446400),
  ((0, 0, 1, 3), 270799200), ((0, 0, 2, 1), -18446400), ((0, 0, 2, 2), -401587200), ((0, 0, 3, 1), 261576000),
  ((0, 0, 4, 0), -130788000), ((0, 1, 0, 1), 6350400), ((0, 1, 0, 2), 110678400), ((0, 1, 0, 3), 53751600),
  ((0, 1, 1, 1), -85881600), ((0, 1, 1, 2), 218635200), ((0, 1, 2, 0), 104328000), ((0, 1, 2, 1), -209412000),
  ((0, 1, 3, 0), 261576000), ((0, 2, 0, 0), -21924000), ((0, 2, 0, 1), -54205200), ((0, 2, 0, 2), -479379600),
  ((0, 2, 1, 0), -104328000), ((0, 2, 1, 1), 405594000), ((0, 2, 2, 0), -588546000), ((0, 3, 0, 0), 182574000),
  ((0, 3, 0, 1), 91287000), ((0, 3, 1, 0), 457758000), ((0, 4, 0, 0), -400538250), ((1, 0, 0, 1), 15509491200),
  ((1, 0, 0, 2), 493572471840), ((1, 0, 0, 3), -122608080), ((1, 0, 1, 1), -485823744000), ((1, 0, 1, 2), 119599200),
  ((1, 0, 2, 0), 485823744000), ((1, 0, 2, 1), -119599200), ((1, 1, 0, 0), -235436544000), ((1, 1, 0, 1), -117647661600),
  ((1, 1, 0, 2), 219769200), ((1, 1, 1, 0), -485823744000), ((1, 1, 1, 1), -64864800), ((1, 1, 2, 0), 184464000),
  ((1, 2, 0, 0), 850128048000), ((1, 2, 0, 1), -241050600), ((1, 2, 1, 0), -184464000), ((1, 3, 0, 0), 322812000),
  ((2, 0, 0, 0), 784146384000), ((2, 0, 0, 1), 296186965200), ((2, 0, 0, 2), -237933395280), ((2, 0, 0, 3), -10737347040),
  ((2, 0, 0, 4), -77921381160), ((2, 0, 1, 1), 224437878000), ((2, 0, 1, 2), 10250049600), ((2, 0, 1, 3), 150474088800),
  ((2, 0, 2, 0), -224437878000), ((2, 0, 2, 1), -10250049600), ((2, 0, 2, 2), -223148620800), ((2, 0, 3, 1), 145349064000),
  ((2, 0, 4, 0), -72674532000), ((2, 1, 0, 0), -88071354000), ((2, 1, 0, 1), 37100662200), ((2, 1, 0, 2), 61500297600),
  ((2, 1, 0, 3), 29867972400), ((2, 1, 1, 0), 224437878000), ((2, 1, 1, 1), -47721542400), ((2, 1, 1, 2), 121488292800),
  ((2, 1, 2, 0), 57971592000), ((2, 1, 2, 1), -116363268000), ((2, 1, 3, 0), 145349064000), ((2, 2, 0, 0), -405036418500),
  ((2, 2, 0, 1), -30120022800), ((2, 2, 0, 2), -266375264400), ((2, 2, 1, 0), -57971592000), ((2, 2, 1, 1), 225375066000),
  ((2, 2, 2, 0), -327035394000), ((2, 3, 0, 0), 101450286000), ((2, 3, 0, 1), 50725143000), ((2, 3, 1, 0), 254360862000),
  ((2, 4, 0, 0), -222565754250), ((3, 0, 0, 0), -2037643776000), ((3, 0, 0, 1), -66686243400), ((3, 0, 0, 2), -318571374240),
  ((3, 0, 0, 3), -68129223120), ((3, 0, 1, 1), 306203184000), ((3, 0, 1, 2), 66457288800), ((3, 0, 2, 0), -306203184000),
  ((3, 0, 2, 1), -66457288800), ((3, 1, 0, 0), 389493468000), ((3, 1, 0, 1), 104238237600), ((3, 1, 0, 2), 122118418800),
  ((3, 1, 1, 0), 306203184000), ((3, 1, 1, 1), -36043207200), ((3, 1, 2, 0), 102500496000), ((3, 2, 0, 0), -571142628000),
  ((3, 2, 0, 1), -133943783400), ((3, 2, 1, 0), -102500496000), ((3, 3, 0, 0), 179375868000), ((4, 0, 0, 0), 342875835750),
  ((4, 0, 0, 1), -127781665200), ((4, 0, 0, 2), 464974176240), ((4, 0, 1, 1), -468183618000), ((4, 0, 2, 0), 468183618000),
  ((4, 1, 0, 0), -10441746000), ((4, 1, 0, 1), -62025402600), ((4, 1, 1, 0), -468183618000), ((4, 2, 0, 0), 770591587500),
  ((5, 0, 0, 0), 1012897116000), ((5, 0, 0, 1), 224135818200), ((5, 1, 0, 0), -311282244000), ((6, 0, 0, 0), -766363442250)
]
set_option maxHeartbeats 800000 in
set_option maxRecDepth 2500 in
private lemma htPair_0 :
    ((zeroTree.insertList (term_sin_0.map (fun p => (p.1, -210 * p.2)))).insertList
      (term_cos_0.map (fun p => (p.1, -210 * p.2)))).toList = tPairList_0 := by decide

private def tPairList_1 : List (Exp4 × ℤ) := [
  ((0, 0, 0, 4), -71033760), ((0, 0, 1, 2), -22861440), ((0, 0, 1, 3), 130636800), ((0, 0, 2, 0), -3507840),
  ((0, 0, 2, 1), 19353600), ((0, 0, 2, 2), -202547520), ((0, 0, 3, 0), -22861440), ((0, 0, 3, 1), 130636800),
  ((0, 0, 4, 0), -71033760), ((0, 1, 0, 2), -484902754560), ((0, 1, 0, 3), 79470720), ((0, 1, 1, 0), -69095416320),
  ((0, 1, 1, 1), 450373674240), ((0, 1, 1, 2), 71910720), ((0, 1, 2, 0), -484879893120), ((0, 1, 2, 1), -51166080),
  ((0, 1, 3, 0), 142067520), ((0, 2, 0, 0), 511308524160), ((0, 2, 0, 1), 255612188160), ((0, 2, 0, 2), -29388003120),
  ((0, 2, 0, 4), -39471092640), ((0, 2, 1, 0), 443008571040), ((0, 2, 1, 1), 8334103680), ((0, 2, 1, 2), -12703340160),
  ((0, 2, 1, 3), 72590515200), ((0, 2, 2, 0), -31380889680), ((0, 2, 2, 1), 10754150400), ((0, 2, 2, 2), -112548905280),
  ((0, 2, 3, 0), -12703340160), ((0, 2, 3, 1), 72590515200), ((0, 2, 4, 0), -39471092640), ((0, 3, 0, 0), -685916844480),
  ((0, 3, 0, 1), 81470561760), ((0, 3, 0, 2), 169162076160), ((0, 3, 0, 3), 44159230080), ((0, 3, 1, 0), 61584517680),
  ((0, 3, 1, 1), -142699280640), ((0, 3, 1, 2), 39958390080), ((0, 3, 2, 0), 181865416320), ((0, 3, 2, 1), -28431285120),
  ((0, 3, 3, 0), 78942185280), ((0, 4, 0, 0), -197181886650), ((0, 4, 0, 1), -103381205760), ((0, 4, 0, 2), -153339061680),
  ((0, 4, 1, 0), -191392921440), ((0, 4, 1, 1), 82874171520), ((0, 4, 2, 0), -177619916880), ((0, 5, 0, 0), 296033633280),
  ((0, 5, 0, 1), 77278652640), ((0, 5, 1, 0), 138148824240), ((0, 6, 0, 0), -126130221210), ((1, 0, 0, 2), 484767763200),
  ((1, 0, 0, 3), -146966400), ((1, 0, 1, 0), 69077030400), ((1, 0, 1, 1), -450257068800), ((1, 0, 1, 2), 235932480),
  ((1, 0, 2, 0), 484799333760), ((1, 0, 2, 1), -234057600), ((1, 0, 3, 0), 102876480), ((1, 1, 0, 0), -1492302470400),
  ((1, 1, 0, 1), -745997414400), ((1, 1, 0, 2), 57953538720), ((1, 1, 0, 4), 78942185280), ((1, 1, 1, 0), -90240534720),
  ((1, 1, 1, 1), -16001959680), ((1, 1, 1, 2), 25406680320), ((1, 1, 1, 3), -145181030400), ((1, 1, 2, 0), 61659531360),
  ((1, 1, 2, 1), -21508300800), ((1, 1, 2, 2), 225097810560), ((1, 1, 3, 0), 25406680320), ((1, 1, 3, 1), -145181030400),
  ((1, 1, 4, 0), 78942185280), ((1, 2, 0, 0), -718390693440), ((1, 2, 0, 1), -239204538720), ((1, 2, 0, 2), -582496427520),
  ((1, 2, 0, 3), -169982789760), ((1, 2, 1, 0), 23771800080), ((1, 2, 1, 1), 492891598080), ((1, 2, 1, 2), 51183034560),
  ((1, 2, 2, 0), -590360400000), ((1, 2, 2, 1), -73195436160), ((1, 2, 3, 0), -100719339840), ((1, 3, 0, 0), 181865835480),
  ((1, 3, 0, 1), 530106769920), ((1, 3, 0, 2), 156338461440), ((1, 3, 1, 0), 420551308800), ((1, 3, 1, 1), 38714941440),
  ((1, 3, 2, 0), 97997195520), ((1, 4, 0, 0), -511843086720), ((1, 4, 0, 1), -134443683360), ((1, 4, 1, 0), 23818762800),
  ((1, 5, 0, 0), -76875370740), ((2, 0, 0, 0), 980928144000), ((2, 0, 0, 1), 490319424000), ((2, 0, 0, 2), -28400727600),
  ((2, 0, 0, 4), -39471092640), ((2, 0, 1, 0), -352536156000), ((2, 0, 1, 1), 7602537600), ((2, 0, 1, 2), -12703340160),
  ((2, 0, 1, 3), 72590515200), ((2, 0, 2, 0), -30342327120), ((2, 0, 2, 1), 10754150400), ((2, 0, 2, 2), -112548905280),
  ((2, 0, 3, 0), -12703340160), ((2, 0, 3, 1), 72590515200), ((2, 0, 4, 0), -39471092640), ((2, 1, 0, 0), 4152646008000),
  ((2, 1, 0, 1), 233541252000), ((2, 1, 0, 2), 657506626560), ((2, 1, 0, 3), 207487889280), ((2, 1, 1, 0), -230763803760),
  ((2, 1, 1, 1), -557685354240), ((2, 1, 1, 2), -222241239360), ((2, 1, 2, 0), 635124551040), ((2, 1, 2, 1), 231684727680),
  ((2, 1, 3, 0), -35387876160), ((2, 2, 0, 0), 468126644580), ((2, 2, 0, 1), -1006597186560), ((2, 2, 0, 2), 542597297760),
  ((2, 2, 1, 0), 15551766720), ((2, 2, 1, 1), -649685111040), ((2, 2, 2, 0), 736340038560), ((2, 3, 0, 0), -1529725478400),
  ((2, 3, 0, 1), -488473675200), ((2, 3, 1, 0), -624732121440), ((2, 4, 0, 0), 785275620570), ((3, 0, 0, 0), -2748151224000),
  ((3, 0, 0, 1), -75713652000), ((3, 0, 0, 2), -244172275200), ((3, 0, 0, 3), -81664329600), ((3, 0, 1, 0), 145162542000),
  ((3, 0, 1, 1), 207493036800), ((3, 0, 1, 2), 131099814720), ((3, 0, 2, 0), -226629567360), ((3, 0, 2, 1), -130058006400),
  ((3, 0, 3, 0), 57165030720), ((3, 1, 0, 0), -692265945000), ((3, 1, 0, 1), 836398886400), ((3, 1, 0, 2), -940853733120),
  ((3, 1, 1, 0), -527185774080), ((3, 1, 1, 1), 851728711680), ((3, 1, 2, 0), -1056191996160), ((3, 2, 0, 0), 4803945027840),
  ((3, 2, 0, 1), 1551319801920), ((3, 2, 1, 0), 213688329120), ((3, 3, 0, 0), 626630905320), ((4, 0, 0, 0), 239305935750),
  ((4, 0, 0, 1), -256527264000), ((4, 0, 0, 2), 395257035600), ((4, 0, 1, 0), 282475620000), ((4, 0, 1, 1), -323632713600),
  ((4, 0, 2, 0), 399474678960), ((4, 1, 0, 0), -4451509440000), ((4, 1, 0, 1), -1485837108000), ((4, 1, 1, 0), 660800533680),
  ((4, 2, 0, 0), -4013864815590), ((5, 0, 0, 0), 1393099344000), ((5, 0, 0, 1), 480156012000), ((5, 0, 1, 0), -411724328400),
  ((5, 1, 0, 0), 4147892613900), ((6, 0, 0, 0), -1342928732250)
]
set_option maxHeartbeats 800000 in
set_option maxRecDepth 2500 in
private lemma htPair_1 :
    ((zeroTree.insertList (term_sin_1.map (fun p => (p.1, -210 * p.2)))).insertList
      (term_cos_1.map (fun p => (p.1, -210 * p.2)))).toList = tPairList_1 := by decide

private def tPairList_2 : List (Exp4 × ℤ) := [
  ((0, 0, 0, 2), -3507840), ((0, 0, 0, 3), -3507840), ((0, 0, 0, 4), -876960), ((0, 0, 1, 1), -84360568320),
  ((0, 0, 1, 2), -42170728320), ((0, 0, 1, 3), 4777920), ((0, 0, 2, 0), 276915260160), ((0, 0, 2, 1), 104304332160),
  ((0, 0, 2, 2), -19032138720), ((0, 0, 2, 3), -1949189760), ((0, 0, 2, 4), -487297440), ((0, 0, 3, 0), 63938448000),
  ((0, 0, 3, 1), 56652227520), ((0, 0, 3, 2), 17651363520), ((0, 0, 3, 3), 2654930880), ((0, 0, 4, 0), -61570037760),
  ((0, 0, 4, 1), -38472557760), ((0, 0, 4, 2), -3847969440), ((0, 0, 6, 0), -5250000000), ((0, 1, 0, 1), 84354883200),
  ((0, 1, 0, 2), 42165043200), ((0, 1, 0, 3), -6199200), ((0, 1, 1, 0), -739949011200), ((0, 1, 1, 1), -301655995200),
  ((0, 1, 1, 2), 38070234720), ((0, 1, 1, 3), 3898379520), ((0, 1, 1, 4), 974594880), ((0, 1, 2, 0), -146749176000),
  ((0, 1, 2, 1), -150582630240), ((0, 1, 2, 2), -56113122240), ((0, 1, 2, 3), -8754550560), ((0, 1, 3, 0), 290544918720),
  ((0, 1, 3, 1), 182643138720), ((0, 1, 3, 2), 18702139680), ((0, 1, 5, 0), 31500000000), ((0, 2, 0, 0), 463021020000),
  ((0, 2, 0, 1), 197338932000), ((0, 2, 0, 2), -19041278760), ((0, 2, 0, 3), -1949189760), ((0, 2, 0, 4), -487297440),
  ((0, 2, 1, 0), 101683008000), ((0, 2, 1, 1), 131208577920), ((0, 2, 1, 2), 59272153920), ((0, 2, 1, 3), 9544308480),
  ((0, 2, 2, 0), -509288744160), ((0, 2, 2, 1), -324168284160), ((0, 2, 2, 2), -34787156040), ((0, 2, 4, 0), -78750000000),
  ((0, 3, 0, 0), -18872280000), ((0, 3, 0, 1), -37278175200), ((0, 3, 0, 2), -20810395200), ((0, 3, 0, 3), -3444688800),
  ((0, 3, 1, 0), 393222883200), ((0, 3, 1, 1), 254297383200), ((0, 3, 1, 2), 28859770800), ((0, 3, 3, 0), 105000000000),
  ((0, 4, 0, 0), -112909020000), ((0, 4, 0, 1), -74299680000), ((0, 4, 0, 2), -8926785000), ((0, 4, 2, 0), -78750000000),
  ((0, 5, 1, 0), 31500000000), ((0, 6, 0, 0), -5250000000), ((1, 0, 0, 1), 12700800), ((1, 0, 0, 2), 44271360),
  ((1, 0, 0, 3), 18960480), ((1, 0, 1, 0), 270479059200), ((1, 0, 1, 1), 514754614080), ((1, 0, 1, 2), -96737760),
  ((1, 0, 2, 0), -1257021541440), ((1, 0, 2, 1), 155409216480), ((1, 0, 2, 2), 24600119040), ((1, 0, 2, 3), 10535706720),
  ((1, 0, 3, 0), -356670787200), ((1, 0, 3, 1), -205266542880), ((1, 0, 3, 2), -53753948640), ((1, 0, 4, 0), 346253019840),
  ((1, 0, 4, 1), 69263449920), ((1, 1, 0, 0), -270447912000), ((1, 1, 0, 1), -514672300800), ((1, 1, 0, 2), 130107600),
  ((1, 1, 1, 0), 3351469060800), ((1, 1, 1, 1), -310925664000), ((1, 1, 1, 2), -49200238080), ((1, 1, 1, 3), -21071413440),
  ((1, 1, 2, 0), 884522066400), ((1, 1, 2, 1), 661538374560), ((1, 1, 2, 2), 179804353680), ((1, 1, 3, 0), -1643788248480),
  ((1, 1, 3, 1), -336638514240), ((1, 2, 0, 0), -2094332940000), ((1, 2, 0, 1), 155573737200), ((1, 2, 0, 2), 24600119040),
  ((1, 2, 0, 3), 10535706720), ((1, 2, 1, 0), -699031771200), ((1, 2, 1, 1), -707277120480), ((1, 2, 1, 2), -198346861440),
  ((1, 2, 2, 0), 2917514557440), ((1, 2, 2, 1), 626168808720), ((1, 3, 0, 0), 171180492000), ((1, 3, 0, 1), 251005288800),
  ((1, 3, 0, 2), 72296456400), ((1, 3, 1, 0), -2288676448800), ((1, 3, 1, 1), -519475874400), ((1, 4, 0, 0), 668697120000),
  ((1, 4, 0, 1), 160682130000), ((2, 0, 0, 0), -21924000), ((2, 0, 0, 1), -136231200), ((2, 0, 0, 2), -133668360),
  ((2, 0, 1, 0), -1216962532800), ((2, 0, 1, 1), 580245120), ((2, 0, 2, 0), 36370182240), ((2, 0, 2, 1), -75699136800),
  ((2, 0, 2, 2), -74275052040), ((2, 0, 3, 0), 417638440800), ((2, 0, 3, 1), 322422871680), ((2, 0, 4, 0), -311685524640),
  ((2, 1, 0, 0), 1216682208000), ((2, 1, 0, 1), -835531200), ((2, 1, 1, 0), -72257824800), ((2, 1, 1, 1), 151398273600),
  ((2, 1, 1, 2), 148550104080), ((2, 1, 2, 0), -1408682469600), ((2, 1, 2, 1), -1109122580160), ((2, 1, 3, 0), 1514873314080),
  ((2, 2, 0, 0), 35629839000), ((2, 2, 0, 1), -75699136800), ((2, 2, 0, 2), -74275052040), ((2, 2, 1, 0), 1564449616800),
  ((2, 2, 1, 1), 1250976545280), ((2, 2, 2, 0), -2817759639240), ((2, 3, 0, 0), -573405588000), ((2, 3, 0, 1), -464276836800),
  ((2, 3, 1, 0), 2337641434800), ((2, 4, 0, 0), -723069585000), ((3, 0, 0, 0), 197316000), ((3, 0, 0, 1), 355849200),
  ((3, 0, 1, 0), -869551200), ((3, 0, 2, 0), 109641924000), ((3, 0, 2, 1), 197733538800), ((3, 0, 3, 0), -483180616800),
  ((3, 1, 0, 0), 1500282000), ((3, 1, 1, 0), -219283848000), ((3, 1, 1, 1), -395467077600), ((3, 1, 2, 0), 1800017931600),
  ((3, 2, 0, 0), 109641924000), ((3, 2, 0, 1), 197733538800), ((3, 2, 1, 0), -2150494012800), ((3, 3, 0, 0), 833656698000),
  ((4, 0, 0, 0), -443961000), ((4, 0, 2, 0), -246694329000), ((4, 1, 1, 0), 493388658000), ((4, 2, 0, 0), -246694329000)
]
set_option maxHeartbeats 800000 in
set_option maxRecDepth 2500 in
private lemma htPair_2 :
    ((zeroTree.insertList (term_sin_2.map (fun p => (p.1, -210 * p.2)))).insertList
      (term_cos_2.map (fun p => (p.1, -210 * p.2)))).toList = tPairList_2 := by decide

private def tPairList_3 : List (Exp4 × ℤ) := [
  ((0, 0, 0, 2), 276915260160), ((0, 0, 0, 3), 160214544000), ((0, 0, 0, 4), -46679861760), ((0, 0, 0, 5), -26131056000),
  ((0, 0, 0, 6), -6930336000), ((0, 0, 1, 1), -577661575680), ((0, 0, 1, 2), -357765367680), ((0, 0, 1, 3), 223761552000),
  ((0, 0, 1, 4), 105972276480), ((0, 0, 1, 5), 38221344000), ((0, 0, 2, 0), 300744380160), ((0, 0, 2, 1), 180789356160),
  ((0, 0, 2, 2), -390098560320), ((0, 0, 2, 3), -149864406720), ((0, 0, 2, 4), -87420533760), ((0, 0, 3, 0), 16760499840),
  ((0, 0, 3, 1), 295634451840), ((0, 0, 3, 2), 74532413760), ((0, 0, 3, 3), 107486897280), ((0, 0, 4, 0), -82618458720),
  ((0, 0, 4, 1), 7294566720), ((0, 0, 4, 2), -76683186720), ((0, 0, 5, 0), -11803794240), ((0, 0, 5, 1), 31063112640),
  ((0, 0, 6, 0), -5737297440), ((0, 1, 0, 1), 108191623680), ((0, 1, 0, 2), 49724115840), ((0, 1, 0, 3), -29764956480),
  ((0, 1, 0, 4), -17150226240), ((0, 1, 0, 5), -1680336000), ((0, 1, 1, 0), -108189688320), ((0, 1, 1, 1), -3176248320),
  ((0, 1, 1, 2), 105254896320), ((0, 1, 1, 3), 40184592000), ((0, 1, 1, 4), 3629525760), ((0, 1, 2, 0), -46544359680),
  ((0, 1, 2, 1), -121219217280), ((0, 1, 2, 2), -15703228800), ((0, 1, 2, 3), -100820160), ((0, 1, 3, 0), 45732301440),
  ((0, 1, 3, 1), -20546413440), ((0, 1, 3, 2), -2990998080), ((0, 1, 4, 0), 13215276480), ((0, 1, 4, 1), 168033600),
  ((0, 1, 5, 0), 974594880), ((0, 2, 0, 0), -3507840), ((0, 2, 0, 1), -73819005120), ((0, 2, 0, 2), -31827816720),
  ((0, 2, 0, 3), 19648438320), ((0, 2, 0, 4), 2453290560), ((0, 2, 1, 0), 73814650560), ((0, 2, 1, 1), 63658748160),
  ((0, 2, 1, 2), -61364998800), ((0, 2, 1, 3), -8082416160), ((0, 2, 2, 0), -31836178080), ((0, 2, 2, 1), 63784682640),
  ((0, 2, 2, 2), 6612122160), ((0, 2, 3, 0), -22068122160), ((0, 2, 3, 1), 1209841920), ((0, 2, 4, 0), -2192838480),
  ((0, 3, 0, 0), 4445280), ((0, 3, 0, 1), 2222640), ((0, 3, 0, 2), 2470093920), ((0, 3, 0, 3), 1235046960),
  ((0, 3, 1, 0), 3069360), ((0, 3, 1, 1), -4940187840), ((0, 3, 1, 2), -764552880), ((0, 3, 2, 0), 2470093920),
  ((0, 3, 2, 1), -2176035120), ((0, 3, 3, 0), 1705541040), ((0, 4, 0, 0), -2685690), ((0, 4, 0, 2), -1492348410),
  ((0, 4, 1, 1), 2984696820), ((0, 4, 2, 0), -1492348410), ((1, 0, 0, 2), -1246107421440), ((1, 0, 0, 3), -287641368000),
  ((1, 0, 0, 4), 346253019840), ((1, 0, 0, 5), 45369072000), ((1, 0, 1, 1), 2599463301120), ((1, 0, 1, 2), 689680474560),
  ((1, 0, 1, 3), -1393205184000), ((1, 0, 1, 4), -179056604160), ((1, 0, 2, 0), -1353338461440), ((1, 0, 2, 1), -516466782720),
  ((1, 0, 2, 2), 2111776168320), ((1, 0, 2, 3), 245900370240), ((1, 0, 3, 0), 114432030720), ((1, 0, 3, 1), -1428948864000),
  ((1, 0, 3, 2), -114632521920), ((1, 0, 4, 0), 364124859840), ((1, 0, 4, 1), -19055010240), ((1, 0, 5, 0), 21474694080),
  ((1, 1, 0, 1), -381334302720), ((1, 1, 0, 2), 62393778720), ((1, 1, 0, 3), 136201621920), ((1, 1, 0, 4), 32396878080),
  ((1, 1, 1, 0), 381314465280), ((1, 1, 1, 1), -124696172160), ((1, 1, 1, 2), -419627869920), ((1, 1, 1, 3), -78807758400),
  ((1, 1, 2, 0), 62289783360), ((1, 1, 2, 1), 430650874080), ((1, 1, 2, 2), 35035005600), ((1, 1, 3, 0), -147224626080),
  ((1, 1, 3, 1), 36765751680), ((1, 1, 4, 0), -25389876960), ((1, 2, 0, 0), 25220160), ((1, 2, 0, 1), -62642160),
  ((1, 2, 0, 2), 14014002240), ((1, 2, 0, 3), -34808160240), ((1, 2, 1, 0), 74677680), ((1, 2, 1, 1), -28028004480),
  ((1, 2, 1, 2), 111112218000), ((1, 2, 2, 0), 14014002240), ((1, 2, 2, 1), -117799955280), ((1, 2, 3, 0), 41495897520),
  ((1, 3, 0, 0), -12330360), ((1, 3, 0, 2), -6851570040), ((1, 3, 1, 1), 13703140080), ((1, 3, 2, 0), -6851570040),
  ((2, 0, 0, 1), -158176065600), ((2, 0, 0, 2), -64584671760), ((2, 0, 0, 3), 46280631600), ((2, 0, 0, 4), -305384264640),
  ((2, 0, 1, 0), 158179694400), ((2, 0, 1, 1), 129143306880), ((2, 0, 1, 2), -136825491600), ((2, 0, 1, 3), 1207069365600),
  ((2, 0, 2, 0), -64602588960), ((2, 0, 2, 1), 134809088400), ((2, 0, 2, 2), -1813326192720), ((2, 0, 3, 0), -44264228400),
  ((2, 0, 3, 1), 1226981347200), ((2, 0, 4, 0), -315340255440), ((2, 1, 0, 0), 9525600), ((2, 1, 0, 1), -235554480),
  ((2, 1, 0, 2), 5293058400), ((2, 1, 0, 3), -130889772720), ((2, 1, 1, 0), 296971920), ((2, 1, 1, 1), -10586116800),
  ((2, 1, 1, 2), 426796942320), ((2, 1, 2, 0), 5293058400), ((2, 1, 2, 1), -460924566480), ((2, 1, 3, 0), 165017396880),
  ((2, 2, 0, 0), -59448060), ((2, 2, 0, 2), -33033305340), ((2, 2, 1, 1), 66066610680), ((2, 2, 2, 0), -33033305340),
  ((3, 0, 0, 1), -161254800), ((3, 0, 0, 3), -89603917200), ((3, 0, 1, 0), 144925200), ((3, 0, 1, 2), 259737937200),
  ((3, 0, 2, 1), -250664122800), ((3, 0, 3, 0), 80530102800), ((3, 1, 0, 0), -26422200), ((3, 1, 0, 2), -14681935800),
  ((3, 1, 1, 1), 29363871600), ((3, 1, 2, 0), -14681935800), ((4, 0, 0, 0), -12332250), ((4, 0, 0, 2), -6852620250),
  ((4, 0, 1, 1), 13705240500), ((4, 0, 2, 0), -6852620250)
]
set_option maxHeartbeats 800000 in
set_option maxRecDepth 2500 in
private lemma htPair_3 :
    ((zeroTree.insertList (term_sin_3.map (fun p => (p.1, -210 * p.2)))).insertList
      (term_cos_3.map (fun p => (p.1, -210 * p.2)))).toList = tPairList_3 := by decide

private def tPairList_4 : List (Exp4 × ℤ) := [
  ((0, 0, 0, 2), 234922635360), ((0, 0, 0, 3), 340339376160), ((0, 0, 0, 4), -57347583720), ((0, 0, 0, 5), -69310469760),
  ((0, 0, 0, 6), -18780905640), ((0, 0, 1, 1), -90765924480), ((0, 0, 1, 2), -243342348480), ((0, 0, 1, 3), 43863980160),
  ((0, 0, 1, 4), 59092985280), ((0, 0, 1, 5), 20365672320), ((0, 0, 2, 0), -3507840), ((0, 0, 2, 1), 168190868160),
  ((0, 0, 2, 2), -36367722720), ((0, 0, 2, 3), -44268725760), ((0, 0, 2, 4), -24012001440), ((0, 0, 3, 0), 6652800),
  ((0, 0, 3, 1), 22982400), ((0, 0, 3, 2), 3696739200), ((0, 0, 3, 3), 12770553600), ((0, 0, 4, 0), -9828000),
  ((0, 0, 4, 2), -5461092000), ((0, 1, 1, 1), -168201028800), ((0, 1, 1, 2), 34404501600), ((0, 1, 1, 3), 38622796800),
  ((0, 1, 1, 4), 16215242400), ((0, 1, 2, 0), -6652800), ((0, 1, 2, 1), -22982400), ((0, 1, 2, 2), -3696739200),
  ((0, 1, 2, 3), -12770553600), ((0, 1, 3, 0), 19656000), ((0, 1, 3, 2), 10922184000), ((0, 2, 0, 1), 294351800400),
  ((0, 2, 0, 2), -60207877800), ((0, 2, 0, 3), -67589894400), ((0, 2, 0, 4), -28376674200), ((0, 2, 1, 0), 11642400),
  ((0, 2, 1, 1), 40219200), ((0, 2, 1, 2), 6469293600), ((0, 2, 1, 3), 22348468800), ((0, 2, 2, 0), -44226000),
  ((0, 2, 2, 2), -24574914000), ((0, 3, 1, 0), 34398000), ((0, 3, 1, 2), 19113822000), ((0, 4, 0, 0), -30098250),
  ((0, 4, 0, 2), -16724594250), ((1, 0, 0, 1), 266979988800), ((1, 0, 0, 2), -948091969440), ((1, 0, 0, 3), -321552712320),
  ((1, 0, 0, 4), 218986887840), ((1, 0, 0, 5), 84890574720), ((1, 0, 1, 0), 12700800), ((1, 0, 1, 1), 408413517120),
  ((1, 0, 1, 2), 140864542560), ((1, 0, 1, 3), -127940440320), ((1, 0, 1, 4), -95963988960), ((1, 0, 2, 0), 2842560),
  ((1, 0, 2, 1), 117089280), ((1, 0, 2, 2), 1579515840), ((1, 0, 2, 3), 65062609920), ((1, 0, 3, 0), -29937600),
  ((1, 0, 3, 2), -16635326400), ((1, 1, 0, 1), -420502572000), ((1, 1, 0, 2), 86011254000), ((1, 1, 0, 3), 96556992000),
  ((1, 1, 0, 4), 40538106000), ((1, 1, 1, 0), 12096000), ((1, 1, 1, 1), -128822400), ((1, 1, 1, 2), 6721344000),
  ((1, 1, 1, 3), -71582313600), ((1, 1, 2, 0), 79077600), ((1, 1, 2, 2), 43940786400), ((1, 2, 0, 0), -50274000),
  ((1, 2, 0, 1), 124891200), ((1, 2, 0, 2), -27935586000), ((1, 2, 0, 3), 69397876800), ((1, 2, 1, 0), -101530800),
  ((1, 2, 1, 2), -56417281200), ((1, 3, 0, 0), 85995000), ((1, 3, 0, 2), 47784555000), ((2, 0, 0, 0), -21924000),
  ((2, 0, 0, 1), -570524245200), ((2, 0, 0, 2), -31702741560), ((2, 0, 0, 3), 214132867200), ((2, 0, 0, 4), -131490492840),
  ((2, 0, 1, 0), -89359200), ((2, 0, 1, 1), 235327680), ((2, 0, 1, 2), -49653928800), ((2, 0, 1, 3), 130763747520),
  ((2, 0, 2, 0), -15467760), ((2, 0, 2, 2), -8594918640), ((2, 1, 0, 0), 71820000), ((2, 1, 0, 1), -178416000),
  ((2, 1, 0, 2), 39907980000), ((2, 1, 0, 3), -99139824000), ((2, 1, 1, 0), 19278000), ((2, 1, 1, 2), 10712142000),
  ((2, 2, 0, 0), 35815500), ((2, 2, 0, 2), 19901479500), ((3, 0, 0, 0), 89586000), ((3, 0, 0, 1), -325684800),
  ((3, 0, 0, 2), 49779954000), ((3, 0, 0, 3), -180972187200), ((3, 0, 1, 0), 144925200), ((3, 0, 1, 2), 80530102800),
  ((3, 1, 0, 0), -138915000), ((3, 1, 0, 2), -77190435000), ((4, 0, 0, 0), -97382250), ((4, 0, 0, 2), -54112070250)
]
set_option maxHeartbeats 800000 in
set_option maxRecDepth 2500 in
private lemma htPair_4 :
    ((zeroTree.insertList (term_sin_4.map (fun p => (p.1, -210 * p.2)))).insertList
      (term_cos_4.map (fun p => (p.1, -210 * p.2)))).toList = tPairList_4 := by decide

private def tHalf0_list : List (Exp4 × ℤ) := [
  ((0, 0, 0, 2), -4384800), ((0, 0, 0, 3), -22831200), ((0, 0, 0, 4), -212141160), ((0, 0, 1, 1), -84360568320),
  ((0, 0, 1, 2), -42175143360), ((0, 0, 1, 3), 406213920), ((0, 0, 2, 0), 276911752320), ((0, 0, 2, 1), 104305239360),
  ((0, 0, 2, 2), -19636273440), ((0, 0, 2, 3), -1949189760), ((0, 0, 2, 4), -487297440), ((0, 0, 3, 0), 63915586560),
  ((0, 0, 3, 1), 57044440320), ((0, 0, 3, 2), 17651363520), ((0, 0, 3, 3), 2654930880), ((0, 0, 4, 0), -61771859520),
  ((0, 0, 4, 1), -38472557760), ((0, 0, 4, 2), -3847969440), ((0, 0, 6, 0), -5250000000), ((0, 1, 0, 1), 84361233600),
  ((0, 1, 0, 2), -442627032960), ((0, 1, 0, 3), 127023120), ((0, 1, 1, 0), -809044427520), ((0, 1, 1, 1), 148631797440),
  ((0, 1, 1, 2), 38360780640), ((0, 1, 1, 3), 3898379520), ((0, 1, 1, 4), 974594880), ((0, 1, 2, 0), -631524741120),
  ((0, 1, 2, 1), -150843208320), ((0, 1, 2, 2), -56113122240), ((0, 1, 2, 3), -8754550560), ((0, 1, 3, 0), 290948562240),
  ((0, 1, 3, 1), 182643138720), ((0, 1, 3, 2), 18702139680), ((0, 1, 5, 0), 31500000000), ((0, 2, 0, 0), 974307620160),
  ((0, 2, 0, 1), 452896914960), ((0, 2, 0, 2), -48908661480), ((0, 2, 0, 3), -1949189760), ((0, 2, 0, 4), -39958390080),
  ((0, 2, 1, 0), 544587251040), ((0, 2, 1, 1), 139948275600), ((0, 2, 1, 2), 46568813760), ((0, 2, 1, 3), 82134823680),
  ((0, 2, 2, 0), -541258179840), ((0, 2, 2, 1), -313414133760), ((0, 2, 2, 2), -147336061320), ((0, 2, 3, 0), -12703340160),
  ((0, 2, 3, 1), 72590515200), ((0, 2, 4, 0), -118221092640), ((0, 3, 0, 0), -704606550480), ((0, 3, 0, 1), 44283673560),
  ((0, 3, 0, 2), 148351680960), ((0, 3, 0, 3), 40714541280), ((0, 3, 1, 0), 455265158880), ((0, 3, 1, 1), 111598102560),
  ((0, 3, 1, 2), 68818160880), ((0, 3, 2, 0), 181865416320), ((0, 3, 2, 1), -28431285120), ((0, 3, 3, 0), 183942185280),
  ((0, 4, 0, 0), -310491444900), ((0, 4, 0, 1), -177680885760), ((0, 4, 0, 2), -162265846680), ((0, 4, 1, 0), -191392921440),
  ((0, 4, 1, 1), 82874171520), ((0, 4, 2, 0), -256369916880), ((0, 5, 0, 0), 296033633280), ((0, 5, 0, 1), 77278652640),
  ((0, 5, 1, 0), 169648824240), ((0, 6, 0, 0), -131380221210), ((1, 0, 0, 1), 15522192000), ((1, 0, 0, 2), 978384506400),
  ((1, 0, 0, 3), -250614000), ((1, 0, 1, 0), 339556089600), ((1, 0, 1, 1), -421326198720), ((1, 0, 1, 2), 258793920),
  ((1, 0, 2, 0), -286398463680), ((1, 0, 2, 1), 155055559680), ((1, 0, 2, 2), 24600119040), ((1, 0, 2, 3), 10535706720),
  ((1, 0, 3, 0), -356567910720), ((1, 0, 3, 1), -205266542880), ((1, 0, 3, 2), -53753948640), ((1, 0, 4, 0), 346253019840),
  ((1, 0, 4, 1), 69263449920), ((1, 1, 0, 0), -1998186926400), ((1, 1, 0, 1), -1378317376800), ((1, 1, 0, 2), 58303415520),
  ((1, 1, 0, 4), 78942185280), ((1, 1, 1, 0), 2775404782080), ((1, 1, 1, 1), -326992488480), ((1, 1, 1, 2), -23793557760),
  ((1, 1, 1, 3), -166252443840), ((1, 1, 2, 0), 946366061760), ((1, 1, 2, 1), 640030073760), ((1, 1, 2, 2), 404902164240),
  ((1, 1, 3, 0), -1618381568160), ((1, 1, 3, 1), -481819544640), ((1, 1, 4, 0), 78942185280), ((1, 2, 0, 0), -1962595585440),
  ((1, 2, 0, 1), -83871852120), ((1, 2, 0, 2), -557896308480), ((1, 2, 0, 3), -159447083040), ((1, 2, 1, 0), -675444435120),
  ((1, 2, 1, 1), -214385522400), ((1, 2, 1, 2), -147163826880), ((1, 2, 2, 0), 2327154157440), ((1, 2, 2, 1), 552973372560),
  ((1, 2, 3, 0), -100719339840), ((1, 3, 0, 0), 353369139480), ((1, 3, 0, 1), 781112058720), ((1, 3, 0, 2), 228634917840),
  ((1, 3, 1, 0), -1868125140000), ((1, 3, 1, 1), -480760932960), ((1, 3, 2, 0), 97997195520), ((1, 4, 0, 0), 156854033280),
  ((1, 4, 0, 1), 26238446640), ((1, 4, 1, 0), 23818762800), ((1, 5, 0, 0), -76875370740), ((2, 0, 0, 0), 1765052604000),
  ((2, 0, 0, 1), 786370158000), ((2, 0, 0, 2), -266467791240), ((2, 0, 0, 3), -10737347040), ((2, 0, 0, 4), -117392473800),
  ((2, 0, 1, 0), -1569498688800), ((2, 0, 1, 1), 232620660720), ((2, 0, 1, 2), -2453290560), ((2, 0, 1, 3), 223064604000),
  ((2, 0, 2, 0), -218410022880), ((2, 0, 2, 1), -75195036000), ((2, 0, 2, 2), -409972578120), ((2, 0, 3, 0), 404935100640),
  ((2, 0, 3, 1), 540362450880), ((2, 0, 4, 0), -423831149280), ((2, 1, 0, 0), 5281256862000), ((2, 1, 0, 1), 269806383000),
  ((2, 1, 0, 2), 719006924160), ((2, 1, 0, 3), 237355861680), ((2, 1, 1, 0), -78583750560), ((2, 1, 1, 1), -454008623040),
  ((2, 1, 1, 2), 47797157520), ((2, 1, 2, 0), -715586326560), ((2, 1, 2, 1), -993801120480), ((2, 1, 3, 0), 1624834501920),
  ((2, 2, 0, 0), 98720065080), ((2, 2, 0, 1), -1112416346160), ((2, 2, 0, 2), 201946981320), ((2, 2, 1, 0), 1522029791520),
  ((2, 2, 1, 1), 826666500240), ((2, 2, 2, 0), -2408454994680), ((2, 3, 0, 0), -2001680780400), ((2, 3, 0, 1), -902025369000),
  ((2, 3, 1, 0), 1967270175360), ((2, 4, 0, 0), -160359718680), ((3, 0, 0, 0), -4785597684000), ((3, 0, 0, 1), -142044046200),
  ((3, 0, 0, 2), -562743649440), ((3, 0, 0, 3), -149793552720), ((3, 0, 1, 0), 144292990800), ((3, 0, 1, 1), 513696220800),
  ((3, 0, 1, 2), 197557103520), ((3, 0, 2, 0), -423190827360), ((3, 0, 2, 1), 1218243600), ((3, 0, 3, 0), -426015586080),
  ((3, 1, 0, 0), -301272195000), ((3, 1, 0, 1), 940637124000), ((3, 1, 0, 2), -818735314320), ((3, 1, 1, 0), -440266438080),
  ((3, 1, 1, 1), 420218426880), ((3, 1, 2, 0), 846326431440), ((3, 2, 0, 0), 4342444323840), ((3, 2, 0, 1), 1615109557320),
  ((3, 2, 1, 0), -2039306179680), ((3, 3, 0, 0), 1639663471320), ((4, 0, 0, 0), 581737810500), ((4, 0, 0, 1), -384308929200),
  ((4, 0, 0, 2), 860231211840), ((4, 0, 1, 0), 282475620000), ((4, 0, 1, 1), -791816331600), ((4, 0, 2, 0), 620963967960),
  ((4, 1, 0, 0), -4461951186000), ((4, 1, 0, 1), -1547862510600), ((4, 1, 1, 0), 686005573680), ((4, 2, 0, 0), -3489967557090),
  ((5, 0, 0, 0), 2405996460000), ((5, 0, 0, 1), 704291830200), ((5, 0, 1, 0), -411724328400), ((5, 1, 0, 0), 3836610369900),
  ((6, 0, 0, 0), -2109292174500)
]
private def tHalf1_list : List (Exp4 × ℤ) := [
  ((0, 0, 0, 2), 511585895520), ((0, 0, 0, 3), 500553920160), ((0, 0, 0, 4), -104027445480), ((0, 0, 0, 5), -95441525760),
  ((0, 0, 0, 6), -25711241640), ((0, 0, 1, 1), -668427500160), ((0, 0, 1, 2), -601107716160), ((0, 0, 1, 3), 267625532160),
  ((0, 0, 1, 4), 165065261760), ((0, 0, 1, 5), 58587016320), ((0, 0, 2, 0), 300488872320), ((0, 0, 2, 1), 348980224320),
  ((0, 0, 2, 2), -426466283040), ((0, 0, 2, 3), -194133132480), ((0, 0, 2, 4), -111432535200), ((0, 0, 3, 0), 16767152640),
  ((0, 0, 3, 1), 295657434240), ((0, 0, 3, 2), 78229152960), ((0, 0, 3, 3), 120257450880), ((0, 0, 4, 0), -82628286720),
  ((0, 0, 4, 1), 7294566720), ((0, 0, 4, 2), -82144278720), ((0, 0, 5, 0), -11803794240), ((0, 0, 5, 1), 31063112640),
  ((0, 0, 6, 0), -5737297440), ((0, 1, 0, 1), 108191623680), ((0, 1, 0, 2), 49724115840), ((0, 1, 0, 3), -29764956480),
  ((0, 1, 0, 4), -17150226240), ((0, 1, 0, 5), -1680336000), ((0, 1, 1, 0), -108189688320), ((0, 1, 1, 1), -171377277120),
  ((0, 1, 1, 2), 139659397920), ((0, 1, 1, 3), 78807388800), ((0, 1, 1, 4), 19844768160), ((0, 1, 2, 0), -46551012480),
  ((0, 1, 2, 1), -121242199680), ((0, 1, 2, 2), -19399968000), ((0, 1, 2, 3), -12871373760), ((0, 1, 3, 0), 45751957440),
  ((0, 1, 3, 1), -20546413440), ((0, 1, 3, 2), 7931185920), ((0, 1, 4, 0), 13215276480), ((0, 1, 4, 1), 168033600),
  ((0, 1, 5, 0), 974594880), ((0, 2, 0, 0), -255507840), ((0, 2, 0, 1), 220532795280), ((0, 2, 0, 2), -92035694520),
  ((0, 2, 0, 3), -47941456080), ((0, 2, 0, 4), -25923383640), ((0, 2, 1, 0), 73826292960), ((0, 2, 1, 1), 63698967360),
  ((0, 2, 1, 2), -54895705200), ((0, 2, 1, 3), 14266052640), ((0, 2, 2, 0), -31880404080), ((0, 2, 2, 1), 63784682640),
  ((0, 2, 2, 2), -17962791840), ((0, 2, 3, 0), -22068122160), ((0, 2, 3, 1), 1209841920), ((0, 2, 4, 0), -2192838480),
  ((0, 3, 0, 0), 4445280), ((0, 3, 0, 1), 2222640), ((0, 3, 0, 2), 2470093920), ((0, 3, 0, 3), 1235046960),
  ((0, 3, 1, 0), 37467360), ((0, 3, 1, 1), -4940187840), ((0, 3, 1, 2), 18349269120), ((0, 3, 2, 0), 2470093920),
  ((0, 3, 2, 1), -2176035120), ((0, 3, 3, 0), 1705541040), ((0, 4, 0, 0), -32783940), ((0, 4, 0, 2), -18216942660),
  ((0, 4, 1, 1), 2984696820), ((0, 4, 2, 0), -1492348410), ((1, 0, 0, 1), 266979988800), ((1, 0, 0, 2), -2194199390880),
  ((1, 0, 0, 3), -609194080320), ((1, 0, 0, 4), 565239907680), ((1, 0, 0, 5), 130259646720), ((1, 0, 1, 0), 12700800),
  ((1, 0, 1, 1), 3007876818240), ((1, 0, 1, 2), 830545017120), ((1, 0, 1, 3), -1521145624320), ((1, 0, 1, 4), -275020593120),
  ((1, 0, 2, 0), -1353335618880), ((1, 0, 2, 1), -516349693440), ((1, 0, 2, 2), 2113355684160), ((1, 0, 2, 3), 310962980160),
  ((1, 0, 3, 0), 114402093120), ((1, 0, 3, 1), -1428948864000), ((1, 0, 3, 2), -131267848320), ((1, 0, 4, 0), 364124859840),
  ((1, 0, 4, 1), -19055010240), ((1, 0, 5, 0), 21474694080), ((1, 1, 0, 1), -801836874720), ((1, 1, 0, 2), 148405032720),
  ((1, 1, 0, 3), 232758613920), ((1, 1, 0, 4), 72934984080), ((1, 1, 1, 0), 381326561280), ((1, 1, 1, 1), -124824994560),
  ((1, 1, 1, 2), -412906525920), ((1, 1, 1, 3), -150390072000), ((1, 1, 2, 0), 62368860960), ((1, 1, 2, 1), 430650874080),
  ((1, 1, 2, 2), 78975792000), ((1, 1, 3, 0), -147224626080), ((1, 1, 3, 1), 36765751680), ((1, 1, 4, 0), -25389876960),
  ((1, 2, 0, 0), -25053840), ((1, 2, 0, 1), 62249040), ((1, 2, 0, 2), -13921583760), ((1, 2, 0, 3), 34589716560),
  ((1, 2, 1, 0), -26853120), ((1, 2, 1, 1), -28028004480), ((1, 2, 1, 2), 54694936800), ((1, 2, 2, 0), 14014002240),
  ((1, 2, 2, 1), -117799955280), ((1, 2, 3, 0), 41495897520), ((1, 3, 0, 0), 73664640), ((1, 3, 0, 2), 40932984960),
  ((1, 3, 1, 1), 13703140080), ((1, 3, 2, 0), -6851570040), ((2, 0, 0, 0), -273924000), ((2, 0, 0, 1), -728700310800),
  ((2, 0, 0, 2), -96287413320), ((2, 0, 0, 3), 260413498800), ((2, 0, 0, 4), -436874757480), ((2, 0, 1, 0), 158090335200),
  ((2, 0, 1, 1), 129378634560), ((2, 0, 1, 2), -186479420400), ((2, 0, 1, 3), 1337833113120), ((2, 0, 2, 0), -64618056720),
  ((2, 0, 2, 1), 134809088400), ((2, 0, 2, 2), -1821921111360), ((2, 0, 3, 0), -44264228400), ((2, 0, 3, 1), 1226981347200),
  ((2, 0, 4, 0), -315340255440), ((2, 1, 0, 0), 81345600), ((2, 1, 0, 1), -413970480), ((2, 1, 0, 2), 45201038400),
  ((2, 1, 0, 3), -230029596720), ((2, 1, 1, 0), 316249920), ((2, 1, 1, 1), -10586116800), ((2, 1, 1, 2), 437509084320),
  ((2, 1, 2, 0), 5293058400), ((2, 1, 2, 1), -460924566480), ((2, 1, 3, 0), 165017396880), ((2, 2, 0, 0), -23632560),
  ((2, 2, 0, 2), -13131825840), ((2, 2, 1, 1), 66066610680), ((2, 2, 2, 0), -33033305340), ((3, 0, 0, 0), 89586000),
  ((3, 0, 0, 1), -486939600), ((3, 0, 0, 2), 49779954000), ((3, 0, 0, 3), -270576104400), ((3, 0, 1, 0), 289850400),
  ((3, 0, 1, 2), 340268040000), ((3, 0, 2, 1), -250664122800), ((3, 0, 3, 0), 80530102800), ((3, 1, 0, 0), -165337200),
  ((3, 1, 0, 2), -91872370800), ((3, 1, 1, 1), 29363871600), ((3, 1, 2, 0), -14681935800), ((4, 0, 0, 0), -109714500),
  ((4, 0, 0, 2), -60964690500), ((4, 0, 1, 1), 13705240500), ((4, 0, 2, 0), -6852620250)
]
set_option maxHeartbeats 800000 in
set_option maxRecDepth 2500 in
private lemma htHalf0 :
    (((zeroTree.insertList tPairList_0).insertList tPairList_1).insertList tPairList_2).toList = tHalf0_list := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2500 in
private lemma htHalf1 :
    ((((((zeroTree.insertList tPairList_3).insertList tPairList_4).insert (2, 0, 0, 0) (-252000000)).insert
      (0, 2, 0, 0) (-252000000)).insert (0, 0, 2, 0) (-252000000)).insert
      (0, 0, 0, 2) (-252000000)).toList = tHalf1_list := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2500 in
private lemma htCombine :
    ((zeroTree.insertList tHalf0_list).insertList tHalf1_list).toList = rhs_int_poly := by decide

private lemma eval_map_scale (z1 z2 z3 z4 : ℝ) (sc : ℤ) (xs : List (Exp4 × ℤ)) :
    evalPolyList z1 z2 z3 z4 (xs.map (fun p => (p.1, sc * p.2))) =
      (sc : ℝ) * evalPolyList z1 z2 z3 z4 xs := by
  induction xs with
  | nil => simp [evalPolyList]
  | cons p xs ih =>
    rcases p with ⟨e, c⟩
    simp only [List.map_cons, evalPolyList, ih, Int.cast_mul]
    ring

/-- **Main Pure-Algebraic Degree-6 SOS Theorem (Benchmark 4 — 4D Lossy 5-Bus Ring)**:
For every state `u ∈ Ω_{c₄}`, `Φ₄(u) ≤ -(1/1000) ‖u - u*‖₂²`.
Proved with **ZERO interval trees**, **ZERO `sorry`s**, **ZERO `native_decide`**. -/
theorem phi4_le_neg_decay (u1 u2 u3 u4 : ℝ) (h : inOmega4 u1 u2 u3 u4) :
    Phi4 u1 u2 u3 u4 ≤ -(1 / 1000 : ℝ) *
      ((u1 - uStar1) ^ 2 + (u2 - uStar2) ^ 2 + (u3 - uStar3) ^ 2 + (u4 - uStar4) ^ 2) := by
  set z1 := u1 - uStar1
  set z2 := u2 - uStar2
  set z3 := u3 - uStar3
  set z4 := u4 - uStar4
  have hu1 : u1 = z1 + uStar1 := by ring
  have hu2 : u2 = z2 + uStar2 := by ring
  have hu3 : u3 = z3 + uStar3 := by ring
  have hu4 : u4 = z4 + uStar4 := by ring
  have hE : 0 ≤ E4 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4) := by
    rw [← hu1, ← hu2, ← hu3, ← hu4]; exact h
  -- Step 1: Regroup Phi4 into 5 edges × (sin_diff, cos_diff)
  have hPhi_eq : Phi4 u1 u2 u3 u4 =
      let g1 := g4_1 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
      let g2 := g4_2 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
      let g3 := g4_3 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
      let g4 := g4_4 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)
      let gsum := g1 + g2 + g3 + g4
      (-g1 - (1 / 2 : ℝ) * gsum) * (Real.sin ((9 / 10 : ℝ) + z1) - Real.sin (9 / 10 : ℝ)) +
      ((2 / 5 : ℝ) * g1 - (1 / 5 : ℝ) * gsum) * (Real.cos ((9 / 10 : ℝ) + z1) - Real.cos (9 / 10 : ℝ)) +
      (-g1 + g2) * (Real.sin ((1 / 2 : ℝ) + (z1 - z2)) - Real.sin (1 / 2 : ℝ)) +
      ((2 / 5 : ℝ) * g1 + (2 / 5 : ℝ) * g2) * (Real.cos ((1 / 2 : ℝ) + (z1 - z2)) - Real.cos (1 / 2 : ℝ)) +
      (-g2 + g3) * (Real.sin ((3 / 10 : ℝ) + (z2 - z3)) - Real.sin (3 / 10 : ℝ)) +
      ((2 / 5 : ℝ) * g2 + (2 / 5 : ℝ) * g3) * (Real.cos ((3 / 10 : ℝ) + (z2 - z3)) - Real.cos (3 / 10 : ℝ)) +
      (-g3 + g4) * (Real.sin ((3 / 10 : ℝ) + (z3 - z4)) - Real.sin (3 / 10 : ℝ)) +
      ((2 / 5 : ℝ) * g3 + (2 / 5 : ℝ) * g4) * (Real.cos ((3 / 10 : ℝ) + (z3 - z4)) - Real.cos (3 / 10 : ℝ)) +
      (-g4 - (1 / 2 : ℝ) * gsum) * (Real.sin ((-1 / 5 : ℝ) + z4) - Real.sin (-1 / 5 : ℝ)) +
      ((2 / 5 : ℝ) * g4 - (1 / 5 : ℝ) * gsum) * (Real.cos ((-1 / 5 : ℝ) + z4) - Real.cos (-1 / 5 : ℝ)) := by
    rw [hu1, hu2, hu3, hu4]
    unfold Phi4 f4_1 f4_2 f4_3 f4_4
    have ha0 : z1 + uStar1 = (9 / 10 : ℝ) + z1 := by unfold uStar1; ring
    have ha1 : z1 + uStar1 - (z2 + uStar2) = (1 / 2 : ℝ) + (z1 - z2) := by unfold uStar1 uStar2; ring
    have ha2 : z2 + uStar2 - (z3 + uStar3) = (3 / 10 : ℝ) + (z2 - z3) := by unfold uStar2 uStar3; ring
    have ha3 : z3 + uStar3 - (z4 + uStar4) = (3 / 10 : ℝ) + (z3 - z4) := by unfold uStar3 uStar4; ring
    have ha4 : z4 + uStar4 = (-1 / 5 : ℝ) + z4 := by unfold uStar4; ring
    rw [ha1, ha2, ha3, ha0, ha4]
    ring
  -- Step 2: Apply the 10 per-edge Taylor-3 + Young polynomial upper bounds
  have b0s := bound_term_sin_0 z1 z2 z3 z4
  have b0c := bound_term_cos_0 z1 z2 z3 z4
  have b1s := bound_term_sin_1 z1 z2 z3 z4
  have b1c := bound_term_cos_1 z1 z2 z3 z4
  have b2s := bound_term_sin_2 z1 z2 z3 z4
  have b2c := bound_term_cos_2 z1 z2 z3 z4
  have b3s := bound_term_sin_3 z1 z2 z3 z4
  have b3c := bound_term_cos_3 z1 z2 z3 z4
  have b4s := bound_term_sin_4 z1 z2 z3 z4
  have b4c := bound_term_cos_4 z1 z2 z3 z4
  have hPhi_ub : Phi4 u1 u2 u3 u4 ≤
      (evalPolyList z1 z2 z3 z4 term_sin_0 + evalPolyList z1 z2 z3 z4 term_cos_0 +
       evalPolyList z1 z2 z3 z4 term_sin_1 + evalPolyList z1 z2 z3 z4 term_cos_1 +
       evalPolyList z1 z2 z3 z4 term_sin_2 + evalPolyList z1 z2 z3 z4 term_cos_2 +
       evalPolyList z1 z2 z3 z4 term_sin_3 + evalPolyList z1 z2 z3 z4 term_cos_3 +
       evalPolyList z1 z2 z3 z4 term_sin_4 + evalPolyList z1 z2 z3 z4 term_cos_4) / (1200000000 : ℝ) := by
    dsimp only at hPhi_eq b0s b0c b1s b1c b2s b2c b3s b3c b4s b4c
    linarith only [hPhi_eq, b0s, b0c, b1s, b1c, b2s, b2c, b3s, b3c, b4s, b4c]
  -- Step 3: Exact kernel-checked chunked polynomial identity for -210 * sum(terms) - 252e6 * ||z||^2 = rhs_int_poly
  have hz0 : zeroTree.eval z1 z2 z3 z4 = 0 := PTree.eval_eq_zero_of_toList_nil hZeroTree z1 z2 z3 z4
  have hp0 := (PTree.eval_eq_evalPolyList _ z1 z2 z3 z4).trans (congrArg (evalPolyList z1 z2 z3 z4) htPair_0)
  simp only [PTree.eval_insertList, hz0, eval_map_scale] at hp0
  have hp1 := (PTree.eval_eq_evalPolyList _ z1 z2 z3 z4).trans (congrArg (evalPolyList z1 z2 z3 z4) htPair_1)
  simp only [PTree.eval_insertList, hz0, eval_map_scale] at hp1
  have hp2 := (PTree.eval_eq_evalPolyList _ z1 z2 z3 z4).trans (congrArg (evalPolyList z1 z2 z3 z4) htPair_2)
  simp only [PTree.eval_insertList, hz0, eval_map_scale] at hp2
  have hp3 := (PTree.eval_eq_evalPolyList _ z1 z2 z3 z4).trans (congrArg (evalPolyList z1 z2 z3 z4) htPair_3)
  simp only [PTree.eval_insertList, hz0, eval_map_scale] at hp3
  have hp4 := (PTree.eval_eq_evalPolyList _ z1 z2 z3 z4).trans (congrArg (evalPolyList z1 z2 z3 z4) htPair_4)
  simp only [PTree.eval_insertList, hz0, eval_map_scale] at hp4
  have hth0 := (PTree.eval_eq_evalPolyList _ z1 z2 z3 z4).trans (congrArg (evalPolyList z1 z2 z3 z4) htHalf0)
  simp only [PTree.eval_insertList, hz0] at hth0
  have hth1 := (PTree.eval_eq_evalPolyList _ z1 z2 z3 z4).trans (congrArg (evalPolyList z1 z2 z3 z4) htHalf1)
  simp only [PTree.eval_insert, PTree.eval_insertList, hz0, mon4] at hth1
  have htc := (PTree.eval_eq_evalPolyList _ z1 z2 z3 z4).trans (congrArg (evalPolyList z1 z2 z3 z4) htCombine)
  simp only [PTree.eval_insertList, hz0] at htc
  have hpow : z1 ^ 2 * z2 ^ 0 * z3 ^ 0 * z4 ^ 0 = z1 ^ 2 ∧
      z1 ^ 0 * z2 ^ 2 * z3 ^ 0 * z4 ^ 0 = z2 ^ 2 ∧
      z1 ^ 0 * z2 ^ 0 * z3 ^ 2 * z4 ^ 0 = z3 ^ 2 ∧
      z1 ^ 0 * z2 ^ 0 * z3 ^ 0 * z4 ^ 2 = z4 ^ 2 := ⟨by ring, by ring, by ring, by ring⟩
  rw [hpow.1, hpow.2.1, hpow.2.2.1, hpow.2.2.2] at hth1
  have hTerms : (-210 : ℝ) *
      (evalPolyList z1 z2 z3 z4 term_sin_0 + evalPolyList z1 z2 z3 z4 term_cos_0 +
       evalPolyList z1 z2 z3 z4 term_sin_1 + evalPolyList z1 z2 z3 z4 term_cos_1 +
       evalPolyList z1 z2 z3 z4 term_sin_2 + evalPolyList z1 z2 z3 z4 term_cos_2 +
       evalPolyList z1 z2 z3 z4 term_sin_3 + evalPolyList z1 z2 z3 z4 term_cos_3 +
       evalPolyList z1 z2 z3 z4 term_sin_4 + evalPolyList z1 z2 z3 z4 term_cos_4) -
      (252000000 : ℝ) * (z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2) =
      evalPolyList z1 z2 z3 z4 rhs_int_poly := by
    push_cast at hp0 hp1 hp2 hp3 hp4 hth0 hth1 htc
    linarith only [hp0, hp1, hp2, hp3, hp4, hth0, hth1, htc]
  -- Step 4: Exact kernel-checked chunked Degree-6 SOS identity: rhs_int_poly - scale_S * (m2^T S m2) * (50 * E4) = m3^T W m3
  have hw0 := (PTree.eval_eq_evalPolyList _ z1 z2 z3 z4).trans (congrArg (evalPolyList z1 z2 z3 z4) hwChunk_0); simp only [PTree.eval_insertQuadFormRows, hz0] at hw0
  have hw1 := (PTree.eval_eq_evalPolyList _ z1 z2 z3 z4).trans (congrArg (evalPolyList z1 z2 z3 z4) hwChunk_1); simp only [PTree.eval_insertQuadFormRows, hz0] at hw1
  have hw2 := (PTree.eval_eq_evalPolyList _ z1 z2 z3 z4).trans (congrArg (evalPolyList z1 z2 z3 z4) hwChunk_2); simp only [PTree.eval_insertQuadFormRows, hz0] at hw2
  have hw3 := (PTree.eval_eq_evalPolyList _ z1 z2 z3 z4).trans (congrArg (evalPolyList z1 z2 z3 z4) hwChunk_3); simp only [PTree.eval_insertQuadFormRows, hz0] at hw3
  have hw4 := (PTree.eval_eq_evalPolyList _ z1 z2 z3 z4).trans (congrArg (evalPolyList z1 z2 z3 z4) hwChunk_4); simp only [PTree.eval_insertQuadFormRows, hz0] at hw4
  have hw5 := (PTree.eval_eq_evalPolyList _ z1 z2 z3 z4).trans (congrArg (evalPolyList z1 z2 z3 z4) hwChunk_5); simp only [PTree.eval_insertQuadFormRows, hz0] at hw5
  have hwh0 := (PTree.eval_eq_evalPolyList _ z1 z2 z3 z4).trans (congrArg (evalPolyList z1 z2 z3 z4) hwHalf0); simp only [PTree.eval_insertList, hz0] at hwh0
  have hwh1 := (PTree.eval_eq_evalPolyList _ z1 z2 z3 z4).trans (congrArg (evalPolyList z1 z2 z3 z4) hwHalf1); simp only [PTree.eval_insertList, hz0] at hwh1
  have hwt := (PTree.eval_eq_evalPolyList _ z1 z2 z3 z4).trans (congrArg (evalPolyList z1 z2 z3 z4) hwTotal); simp only [PTree.eval_insertList, hz0] at hwt
  have hW_eq := quadForm_eq_rows_append 1 W_mat mons3 [wRows_0, wRows_1, wRows_2, wRows_3, wRows_4, wRows_5] hwRows_flatten z1 z2 z3 z4
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hW_eq
  have hW_poly : (1 : ℝ) * quadForm W_mat (fun i => mon4 (mons3 i) z1 z2 z3 z4) = evalPolyList z1 z2 z3 z4 W_total_list := by
    push_cast at hw0 hw1 hw2 hw3 hw4 hw5 hW_eq; linarith only [hW_eq, hw0, hw1, hw2, hw3, hw4, hw5, hwh0, hwh1, hwt]
  have hse0 := (PTree.eval_eq_evalPolyList _ z1 z2 z3 z4).trans (congrArg (evalPolyList z1 z2 z3 z4) hseChunk_0); simp only [PTree.eval_insertQuadFormMul, hz0] at hse0
  have hse1 := (PTree.eval_eq_evalPolyList _ z1 z2 z3 z4).trans (congrArg (evalPolyList z1 z2 z3 z4) hseChunk_1); simp only [PTree.eval_insertQuadFormMul, hz0] at hse1
  have hse2 := (PTree.eval_eq_evalPolyList _ z1 z2 z3 z4).trans (congrArg (evalPolyList z1 z2 z3 z4) hseChunk_2); simp only [PTree.eval_insertQuadFormMul, hz0] at hse2
  have hse3 := (PTree.eval_eq_evalPolyList _ z1 z2 z3 z4).trans (congrArg (evalPolyList z1 z2 z3 z4) hseChunk_3); simp only [PTree.eval_insertQuadFormMul, hz0] at hse3
  have hse4 := (PTree.eval_eq_evalPolyList _ z1 z2 z3 z4).trans (congrArg (evalPolyList z1 z2 z3 z4) hseChunk_4); simp only [PTree.eval_insertQuadFormMul, hz0] at hse4
  have hseh0 := (PTree.eval_eq_evalPolyList _ z1 z2 z3 z4).trans (congrArg (evalPolyList z1 z2 z3 z4) hseHalf0); simp only [PTree.eval_insertList, hz0] at hseh0
  have hseh1 := (PTree.eval_eq_evalPolyList _ z1 z2 z3 z4).trans (congrArg (evalPolyList z1 z2 z3 z4) hseHalf1); simp only [PTree.eval_insertList, hz0] at hseh1
  have hsosc := (PTree.eval_eq_evalPolyList _ z1 z2 z3 z4).trans (congrArg (evalPolyList z1 z2 z3 z4) hSOS_combine); simp only [PTree.eval_insertList, hz0] at hsosc
  have he4_split : evalPolyList z1 z2 z3 z4 E4_int_poly =
      evalPolyList z1 z2 z3 z4 e4Chunk_0 + evalPolyList z1 z2 z3 z4 e4Chunk_1 +
      evalPolyList z1 z2 z3 z4 e4Chunk_2 + evalPolyList z1 z2 z3 z4 e4Chunk_3 +
      evalPolyList z1 z2 z3 z4 e4Chunk_4 := by
    rw [he4_append]; simp only [evalPolyList_append, add_assoc]
  have hSE_total : evalPolyList z1 z2 z3 z4 rhs_int_poly -
      (5040000 : ℝ) * quadForm S_mat (fun i => mon4 (mons2 i) z1 z2 z3 z4) *
        ((50 : ℝ) * E4 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)) =
      evalPolyList z1 z2 z3 z4 W_total_list := by
    have he4v := eval_E4_int_poly z1 z2 z3 z4
    rw [← he4v, he4_split]
    push_cast at hse0 hse1 hse2 hse3 hse4 hseh0 hseh1 hsosc
    have hdist : (5040000 : ℝ) * quadForm S_mat (fun i => mon4 (mons2 i) z1 z2 z3 z4) *
        (evalPolyList z1 z2 z3 z4 e4Chunk_0 + evalPolyList z1 z2 z3 z4 e4Chunk_1 +
         evalPolyList z1 z2 z3 z4 e4Chunk_2 + evalPolyList z1 z2 z3 z4 e4Chunk_3 +
         evalPolyList z1 z2 z3 z4 e4Chunk_4) =
        (5040000 : ℝ) * quadForm S_mat (fun i => mon4 (mons2 i) z1 z2 z3 z4) * evalPolyList z1 z2 z3 z4 e4Chunk_0 +
        (5040000 : ℝ) * quadForm S_mat (fun i => mon4 (mons2 i) z1 z2 z3 z4) * evalPolyList z1 z2 z3 z4 e4Chunk_1 +
        (5040000 : ℝ) * quadForm S_mat (fun i => mon4 (mons2 i) z1 z2 z3 z4) * evalPolyList z1 z2 z3 z4 e4Chunk_2 +
        (5040000 : ℝ) * quadForm S_mat (fun i => mon4 (mons2 i) z1 z2 z3 z4) * evalPolyList z1 z2 z3 z4 e4Chunk_3 +
        (5040000 : ℝ) * quadForm S_mat (fun i => mon4 (mons2 i) z1 z2 z3 z4) * evalPolyList z1 z2 z3 z4 e4Chunk_4 := by ring
    linarith only [hdist, hse0, hse1, hse2, hse3, hse4, hseh0, hseh1, hsosc]
  have hSOS_id : evalPolyList z1 z2 z3 z4 rhs_int_poly -
      (5040000 : ℝ) * quadForm S_mat (fun i => mon4 (mons2 i) z1 z2 z3 z4) *
        ((50 : ℝ) * E4 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4)) =
      (1 : ℝ) * quadForm W_mat (fun i => mon4 (mons3 i) z1 z2 z3 z4) := by
    linarith only [hSE_total, hW_poly]
  -- Step 5: Nonnegativity of both Gram matrices S_mat (14×14) and W_mat (34×34) via Cholesky+DD
  have hS_nn : 0 ≤ quadForm S_mat (fun i => mon4 (mons2 i) z1 z2 z3 z4) :=
    quadForm_nonneg_of_cholesky_dd S_mat L_S_mat 1000 2000 (by norm_num) (by norm_num) hS_psd_check _
  have hW_nn : 0 ≤ quadForm W_mat (fun i => mon4 (mons3 i) z1 z2 z3 z4) :=
    quadForm_nonneg_of_cholesky_dd W_mat L_W_mat 252000000000 2000 (by norm_num) (by norm_num) hW_psd_check _
  -- Step 6: Conclude Phi4(u) <= -(1/1000) ||z||^2
  have hSE_nn : 0 ≤ quadForm S_mat (fun i => mon4 (mons2 i) z1 z2 z3 z4) *
      E4 (z1 + uStar1) (z2 + uStar2) (z3 + uStar3) (z4 + uStar4) := mul_nonneg hS_nn hE
  have hRhs_nn : 0 ≤ evalPolyList z1 z2 z3 z4 rhs_int_poly := by
    push_cast at hSOS_id
    linarith only [hSOS_id, hW_nn, hSE_nn]
  have hSum_le : (210 : ℝ) *
      (evalPolyList z1 z2 z3 z4 term_sin_0 + evalPolyList z1 z2 z3 z4 term_cos_0 +
       evalPolyList z1 z2 z3 z4 term_sin_1 + evalPolyList z1 z2 z3 z4 term_cos_1 +
       evalPolyList z1 z2 z3 z4 term_sin_2 + evalPolyList z1 z2 z3 z4 term_cos_2 +
       evalPolyList z1 z2 z3 z4 term_sin_3 + evalPolyList z1 z2 z3 z4 term_cos_3 +
       evalPolyList z1 z2 z3 z4 term_sin_4 + evalPolyList z1 z2 z3 z4 term_cos_4) +
      (252000000 : ℝ) * (z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2) ≤ 0 := by
    linarith only [hTerms, hRhs_nn]
  change Phi4 u1 u2 u3 u4 ≤ -(1 / 1000 : ℝ) * (z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2)
  have hPhi_scaled : (252000000000 : ℝ) * Phi4 u1 u2 u3 u4 ≤ (210 : ℝ) *
      (evalPolyList z1 z2 z3 z4 term_sin_0 + evalPolyList z1 z2 z3 z4 term_cos_0 +
       evalPolyList z1 z2 z3 z4 term_sin_1 + evalPolyList z1 z2 z3 z4 term_cos_1 +
       evalPolyList z1 z2 z3 z4 term_sin_2 + evalPolyList z1 z2 z3 z4 term_cos_2 +
       evalPolyList z1 z2 z3 z4 term_sin_3 + evalPolyList z1 z2 z3 z4 term_cos_3 +
       evalPolyList z1 z2 z3 z4 term_sin_4 + evalPolyList z1 z2 z3 z4 term_cos_4) := by
    linarith only [hPhi_ub]
  have hfin : (252000000000 : ℝ) * Phi4 u1 u2 u3 u4 + (252000000 : ℝ) * (z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2) ≤ 0 := by
    linarith only [hPhi_scaled, hSum_le]
  have hdiv : (252000000000 : ℝ) * (Phi4 u1 u2 u3 u4 + (1 / 1000 : ℝ) * (z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2)) ≤ 0 := by
    have heq : (252000000000 : ℝ) * (Phi4 u1 u2 u3 u4 + (1 / 1000 : ℝ) * (z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2)) =
        (252000000000 : ℝ) * Phi4 u1 u2 u3 u4 + (252000000 : ℝ) * (z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2) := by ring
    rw [heq]; exact hfin
  have hle0 : Phi4 u1 u2 u3 u4 + (1 / 1000 : ℝ) * (z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2) ≤ 0 :=
    nonpos_of_mul_nonpos_right hdiv (by norm_num)
  linarith only [hle0]

/-- Strict Lie derivative negativity on `Ω_{c₄} \ {u*}`, proved by pure algebraic Degree-6 SOS. -/
theorem lie_deriv_neg_5bus_sos (u1 u2 u3 u4 : ℝ) (h : inOmega4 u1 u2 u3 u4)
    (hne : (u1, u2, u3, u4) ≠ (uStar1, uStar2, uStar3, uStar4)) :
    Vdot4 u1 u2 u3 u4 < 0 := by
  have hL : (1 / 5 : ℝ) ≤ L4 u1 u2 u3 u4 := omega4_denom_ge u1 u2 u3 u4 h
  have hLsq : 0 < (L4 u1 u2 u3 u4) ^ 2 := by positivity
  have hVdot_eq : Vdot4 u1 u2 u3 u4 = Phi4 u1 u2 u3 u4 / (L4 u1 u2 u3 u4) ^ 2 := by
    unfold Vdot4 Phi4 dV4_du1 dV4_du2 dV4_du3 dV4_du4; ring
  have hPhi_le := phi4_le_neg_decay u1 u2 u3 u4 h
  have hnorm_pos : 0 < (u1 - uStar1) ^ 2 + (u2 - uStar2) ^ 2 + (u3 - uStar3) ^ 2 + (u4 - uStar4) ^ 2 := by
    by_contra hle
    push_neg at hle
    have h1 : (u1 - uStar1) ^ 2 = 0 := by nlinarith [sq_nonneg (u1 - uStar1), sq_nonneg (u2 - uStar2), sq_nonneg (u3 - uStar3), sq_nonneg (u4 - uStar4)]
    have h2 : (u2 - uStar2) ^ 2 = 0 := by nlinarith [sq_nonneg (u1 - uStar1), sq_nonneg (u2 - uStar2), sq_nonneg (u3 - uStar3), sq_nonneg (u4 - uStar4)]
    have h3 : (u3 - uStar3) ^ 2 = 0 := by nlinarith [sq_nonneg (u1 - uStar1), sq_nonneg (u2 - uStar2), sq_nonneg (u3 - uStar3), sq_nonneg (u4 - uStar4)]
    have h4 : (u4 - uStar4) ^ 2 = 0 := by nlinarith [sq_nonneg (u1 - uStar1), sq_nonneg (u2 - uStar2), sq_nonneg (u3 - uStar3), sq_nonneg (u4 - uStar4)]
    apply hne
    have e1 : u1 = uStar1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
    have e2 : u2 = uStar2 := sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
    have e3 : u3 = uStar3 := sub_eq_zero.mp (sq_eq_zero_iff.mp h3)
    have e4 : u4 = uStar4 := sub_eq_zero.mp (sq_eq_zero_iff.mp h4)
    simp [e1, e2, e3, e4]
  rw [hVdot_eq]
  exact div_neg_of_neg_of_pos (by linarith) hLsq

end DroopMicrogrid.FiveBusLossySOS
