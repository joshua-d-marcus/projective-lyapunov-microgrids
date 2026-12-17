import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
import CosBounds
import CertTreeLossy

/-!
# Benchmark 3: Machine-Checked Projective Rational Lyapunov Certificate for a
# 3-Bus Lossy Heterogeneous Distribution Microgrid Ring

## Physical Model
Three-bus resistive-inductive AC distribution microgrid ring with:
- Line susceptance `B = 1` p.u. and transfer conductance `G = 2/5` p.u. (`R/X = G/B = 0.4`,
  impedance loss angle `α = arctan(0.4) ≈ 21.8°`),
- Heterogeneous droop gains `D₁ = 1`, `D₂ = 1/2`, `D₃ = 2`,
- Reduced edge-angle coordinates `u₁ = θ₁ - θ₂`, `u₂ = θ₁ - θ₃`, `θ₂ - θ₃ = u₂ - u₁`,
- Lossy AC power flow `Pᵢⱼ(δ) = sin δ + (2/5)(1 - cos δ)`,
- Stressed operating equilibrium `u* = (9/10, 1/5)`,
- Safe security polytope `S = { |u₁| ≤ 6/5, |u₂| ≤ 6/5, |u₁ - u₂| ≤ 6/5 }` (`Area(S) = 4.32`).

Because `G = 2/5 > 0`, the network has non-zero transfer conductances (`Pᵢⱼ(δ) + Pⱼᵢ(-δ) = (4/5)(1 - cos δ) ≠ 0`),
so **no classical Bregman–cosine energy function exists**; moreover, **Nagumo ℓ∞ polytopic invariance fails**
on `∂S` (outward flow `+0.097 > 0`).

## Formal Guarantees (Zero `sorry`, Zero `native_decide`, Standard Axioms Only)
1. **Exact S-lemma SOS safety & denominator margin**:
   `inOmega3 u1 u2 → inSafe3 u1 u2 ∧ 1/10 ≤ denomL3 u1 u2` (all 7 rational SOS identities).
2. **Exact sublevel characterization**:
   `inOmega3 u1 u2 ↔ 0 < denomL3 u1 u2 ∧ V3 u1 u2 ≤ c3_val`.
3. **Kernel-checked `HasDerivAt` partial derivatives**:
   `dV3du1`, `dV3du2` are proved to be the exact partial derivatives of `V3` via quotient rule.
4. **Two-zone strict Lie derivative decay**:
   `vdotNum3 u1 u2 < 0` on all of `Ω_{c3} \ {u*}` via Zone 1 Taylor–Lagrange ball (`r₀ = 0.01`)
   and Zone 2 kernel-checked 831-leaf fixed-point `Int` interval trees (`qLL`, `qLU`, `qRL`, `qRU`).
-/

namespace DroopMicrogrid.LossyRing

open DroopMicrogrid.SinBounds

/-! ### 1. Benchmark 3 System & Projective Certificate Definitions -/

noncomputable def u1s : ℝ := 9 / 10
noncomputable def u2s : ℝ := 1 / 5
noncomputable def gmax3 : ℝ := 6 / 5

/-- Equilibrium power-balance constants `C₁, C₂` (so `f1_lossy u1s u2s = 0` and `f2_lossy u1s u2s = 0`). -/
noncomputable def C1_lossy : ℝ :=
  3 * Real.sin u1s + (2 / 5 : ℝ) * Real.cos u1s + Real.sin u2s - (2 / 5 : ℝ) * Real.cos u2s +
  2 * Real.sin (u1s - u2s) + (4 / 5 : ℝ) * Real.cos (u1s - u2s)

noncomputable def C2_lossy : ℝ :=
  Real.sin u1s - (2 / 5 : ℝ) * Real.cos u1s + (3 / 2 : ℝ) * Real.sin u2s - (1 / 5 : ℝ) * Real.cos u2s -
  (1 / 2 : ℝ) * Real.sin (u1s - u2s) + (1 / 5 : ℝ) * Real.cos (u1s - u2s)

/-- Lossy heterogeneous 3-bus droop-ring vector field `du₁/dt = f1_lossy u₁ u₂`. -/
noncomputable def f1_lossy (u1 u2 : ℝ) : ℝ :=
  C1_lossy - 3 * Real.sin u1 - (2 / 5 : ℝ) * Real.cos u1 - Real.sin u2 + (2 / 5 : ℝ) * Real.cos u2 -
  2 * Real.sin (u1 - u2) - (4 / 5 : ℝ) * Real.cos (u1 - u2)

/-- Lossy heterogeneous 3-bus droop-ring vector field `du₂/dt = f2_lossy u₁ u₂`. -/
noncomputable def f2_lossy (u1 u2 : ℝ) : ℝ :=
  C2_lossy - Real.sin u1 + (2 / 5 : ℝ) * Real.cos u1 - (3 / 2 : ℝ) * Real.sin u2 + (1 / 5 : ℝ) * Real.cos u2 +
  (1 / 2 : ℝ) * Real.sin (u1 - u2) - (1 / 5 : ℝ) * Real.cos (u1 - u2)

def inSafe3 (u1 u2 : ℝ) : Prop :=
  |u1| ≤ gmax3 ∧ |u2| ≤ gmax3 ∧ |u1 - u2| ≤ gmax3

/-- Projective rational numerator `N₃(u) = (u₁ - u₁*)² - (u₁ - u₁*)(u₂ - u₂*) + (6/5)(u₂ - u₂*)²`. -/
noncomputable def quadN3 (u1 u2 : ℝ) : ℝ :=
  (u1 - u1s) ^ 2 - (u1 - u1s) * (u2 - u2s) + (6 / 5 : ℝ) * (u2 - u2s) ^ 2

/-- Projective linear denominator `L₃(u) = 1 - (7/2)(u₁ - u₁*) + (9/10)(u₂ - u₂*)`. -/
noncomputable def denomL3 (u1 u2 : ℝ) : ℝ :=
  1 - (7 / 2 : ℝ) * (u1 - u1s) + (9 / 10 : ℝ) * (u2 - u2s)

noncomputable def c3_val : ℝ := 43 / 100

noncomputable def V3 (u1 u2 : ℝ) : ℝ := quadN3 u1 u2 / denomL3 u1 u2

def inOmega3 (u1 u2 : ℝ) : Prop := quadN3 u1 u2 ≤ c3_val * denomL3 u1 u2

noncomputable def dV3du1 (u1 u2 : ℝ) : ℝ :=
  (denomL3 u1 u2 * (2 * (u1 - u1s) - (u2 - u2s)) + (7 / 2 : ℝ) * quadN3 u1 u2) /
    (denomL3 u1 u2) ^ 2

noncomputable def dV3du2 (u1 u2 : ℝ) : ℝ :=
  (denomL3 u1 u2 * (-(u1 - u1s) + (12 / 5 : ℝ) * (u2 - u2s)) - (9 / 10 : ℝ) * quadN3 u1 u2) /
    (denomL3 u1 u2) ^ 2

/-- Numerator of `V̇₃(u) = vdotNum3 u1 u2 / (denomL3 u1 u2)²`. -/
noncomputable def vdotNum3 (u1 u2 : ℝ) : ℝ :=
  denomL3 u1 u2 * ((2 * (u1 - u1s) - (u2 - u2s)) * f1_lossy u1 u2 +
                    (-(u1 - u1s) + (12 / 5 : ℝ) * (u2 - u2s)) * f2_lossy u1 u2) +
  quadN3 u1 u2 * ((7 / 2 : ℝ) * f1_lossy u1 u2 - (9 / 10 : ℝ) * f2_lossy u1 u2)

/-! ### 2. Exact Rational S-Lemma SOS Safety & Denominator Proofs -/

lemma omega3_u1_le {u1 u2 : ℝ} (h : inOmega3 u1 u2) : u1 ≤ gmax3 := by
  unfold inOmega3 quadN3 denomL3 c3_val u1s u2s gmax3 at *
  have hId : (6 / 5 : ℝ) - u1 - (11 / 20 : ℝ) * ((43 / 100 : ℝ) * (1 - (7 / 2 : ℝ) * (u1 - 9 / 10) +
      (9 / 10 : ℝ) * (u2 - 1 / 5)) - ((u1 - 9 / 10) ^ 2 - (u1 - 9 / 10) * (u2 - 1 / 5) +
      (6 / 5 : ℝ) * (u2 - 1 / 5) ^ 2)) =
      (11 / 20 : ℝ) * ((u1 - 9 / 10) - (1 / 2 : ℝ) * (u2 - 1 / 5) - 689 / 4400) ^ 2 +
      (209 / 400 : ℝ) * ((u2 - 1 / 5) - 11959 / 41800) ^ 2 + 1514239 / 209000000 := by ring
  nlinarith [sq_nonneg ((u1 - 9 / 10) - (1 / 2 : ℝ) * (u2 - 1 / 5) - 689 / 4400),
             sq_nonneg ((u2 - 1 / 5) - 11959 / 41800)]

lemma omega3_neg_u1_le {u1 u2 : ℝ} (h : inOmega3 u1 u2) : -u1 ≤ gmax3 := by
  unfold inOmega3 quadN3 denomL3 c3_val u1s u2s gmax3 at *
  have hId : (6 / 5 : ℝ) + u1 - (11 / 20 : ℝ) * ((43 / 100 : ℝ) * (1 - (7 / 2 : ℝ) * (u1 - 9 / 10) +
      (9 / 10 : ℝ) * (u2 - 1 / 5)) - ((u1 - 9 / 10) ^ 2 - (u1 - 9 / 10) * (u2 - 1 / 5) +
      (6 / 5 : ℝ) * (u2 - 1 / 5) ^ 2)) =
      (11 / 20 : ℝ) * ((u1 - 9 / 10) - (1 / 2 : ℝ) * (u2 - 1 / 5) + 7311 / 4400) ^ 2 +
      (209 / 400 : ℝ) * ((u2 - 1 / 5) + 28041 / 41800) ^ 2 + 22964239 / 209000000 := by ring
  nlinarith [sq_nonneg ((u1 - 9 / 10) - (1 / 2 : ℝ) * (u2 - 1 / 5) + 7311 / 4400),
             sq_nonneg ((u2 - 1 / 5) + 28041 / 41800)]

lemma omega3_u2_le {u1 u2 : ℝ} (h : inOmega3 u1 u2) : u2 ≤ gmax3 := by
  unfold inOmega3 quadN3 denomL3 c3_val u1s u2s gmax3 at *
  have hId : (6 / 5 : ℝ) - u2 - (51 / 100 : ℝ) * ((43 / 100 : ℝ) * (1 - (7 / 2 : ℝ) * (u1 - 9 / 10) +
      (9 / 10 : ℝ) * (u2 - 1 / 5)) - ((u1 - 9 / 10) ^ 2 - (u1 - 9 / 10) * (u2 - 1 / 5) +
      (6 / 5 : ℝ) * (u2 - 1 / 5) ^ 2)) =
      (51 / 100 : ℝ) * ((u1 - 9 / 10) - (1 / 2 : ℝ) * (u2 - 1 / 5) + 301 / 400) ^ 2 +
      (969 / 2000 : ℝ) * ((u2 - 1 / 5) - 162719 / 193800) ^ 2 + 728458559 / 4845000000 := by ring
  nlinarith [sq_nonneg ((u1 - 9 / 10) - (1 / 2 : ℝ) * (u2 - 1 / 5) + 301 / 400),
             sq_nonneg ((u2 - 1 / 5) - 162719 / 193800)]

lemma omega3_neg_u2_le {u1 u2 : ℝ} (h : inOmega3 u1 u2) : -u2 ≤ gmax3 := by
  unfold inOmega3 quadN3 denomL3 c3_val u1s u2s gmax3 at *
  have hId : (6 / 5 : ℝ) + u2 - (51 / 100 : ℝ) * ((43 / 100 : ℝ) * (1 - (7 / 2 : ℝ) * (u1 - 9 / 10) +
      (9 / 10 : ℝ) * (u2 - 1 / 5)) - ((u1 - 9 / 10) ^ 2 - (u1 - 9 / 10) * (u2 - 1 / 5) +
      (6 / 5 : ℝ) * (u2 - 1 / 5) ^ 2)) =
      (51 / 100 : ℝ) * ((u1 - 9 / 10) - (1 / 2 : ℝ) * (u2 - 1 / 5) + 301 / 400) ^ 2 +
      (969 / 2000 : ℝ) * ((u2 - 1 / 5) + 237281 / 193800) ^ 2 + 802408559 / 4845000000 := by ring
  nlinarith [sq_nonneg ((u1 - 9 / 10) - (1 / 2 : ℝ) * (u2 - 1 / 5) + 301 / 400),
             sq_nonneg ((u2 - 1 / 5) + 237281 / 193800)]

lemma omega3_u1_sub_u2_le {u1 u2 : ℝ} (h : inOmega3 u1 u2) : u1 - u2 ≤ gmax3 := by
  unfold inOmega3 quadN3 denomL3 c3_val u1s u2s gmax3 at *
  have hId : (6 / 5 : ℝ) - (u1 - u2) - (11 / 20 : ℝ) * ((43 / 100 : ℝ) * (1 - (7 / 2 : ℝ) * (u1 - 9 / 10) +
      (9 / 10 : ℝ) * (u2 - 1 / 5)) - ((u1 - 9 / 10) ^ 2 - (u1 - 9 / 10) * (u2 - 1 / 5) +
      (6 / 5 : ℝ) * (u2 - 1 / 5) ^ 2)) =
      (11 / 20 : ℝ) * ((u1 - 9 / 10) - (1 / 2 : ℝ) * (u2 - 1 / 5) - 689 / 4400) ^ 2 +
      (209 / 400 : ℝ) * ((u2 - 1 / 5) + 28041 / 41800) ^ 2 + 3109239 / 209000000 := by ring
  nlinarith [sq_nonneg ((u1 - 9 / 10) - (1 / 2 : ℝ) * (u2 - 1 / 5) - 689 / 4400),
             sq_nonneg ((u2 - 1 / 5) + 28041 / 41800)]

lemma omega3_u2_sub_u1_le {u1 u2 : ℝ} (h : inOmega3 u1 u2) : u2 - u1 ≤ gmax3 := by
  unfold inOmega3 quadN3 denomL3 c3_val u1s u2s gmax3 at *
  have hId : (6 / 5 : ℝ) - (u2 - u1) - (11 / 20 : ℝ) * ((43 / 100 : ℝ) * (1 - (7 / 2 : ℝ) * (u1 - 9 / 10) +
      (9 / 10 : ℝ) * (u2 - 1 / 5)) - ((u1 - 9 / 10) ^ 2 - (u1 - 9 / 10) * (u2 - 1 / 5) +
      (6 / 5 : ℝ) * (u2 - 1 / 5) ^ 2)) =
      (11 / 20 : ℝ) * ((u1 - 9 / 10) - (1 / 2 : ℝ) * (u2 - 1 / 5) + 7311 / 4400) ^ 2 +
      (209 / 400 : ℝ) * ((u2 - 1 / 5) - 11959 / 41800) ^ 2 + 21369239 / 209000000 := by ring
  nlinarith [sq_nonneg ((u1 - 9 / 10) - (1 / 2 : ℝ) * (u2 - 1 / 5) + 7311 / 4400),
             sq_nonneg ((u2 - 1 / 5) - 11959 / 41800)]

theorem omega3_subset_safe {u1 u2 : ℝ} (h : inOmega3 u1 u2) : inSafe3 u1 u2 := by
  refine ⟨abs_le.mpr ⟨by linarith [omega3_neg_u1_le h], omega3_u1_le h⟩,
          abs_le.mpr ⟨by linarith [omega3_neg_u2_le h], omega3_u2_le h⟩,
          abs_le.mpr ⟨by linarith [omega3_u2_sub_u1_le h], omega3_u1_sub_u2_le h⟩⟩

theorem omega3_denom_ge {u1 u2 : ℝ} (h : inOmega3 u1 u2) : (1 / 10 : ℝ) ≤ denomL3 u1 u2 := by
  unfold inOmega3 quadN3 denomL3 c3_val u1s u2s at *
  have hId : (1 - (7 / 2 : ℝ) * (u1 - 9 / 10) + (9 / 10 : ℝ) * (u2 - 1 / 5)) - (1 / 10 : ℝ) -
      (89 / 50 : ℝ) * ((43 / 100 : ℝ) * (1 - (7 / 2 : ℝ) * (u1 - 9 / 10) +
      (9 / 10 : ℝ) * (u2 - 1 / 5)) - ((u1 - 9 / 10) ^ 2 - (u1 - 9 / 10) * (u2 - 1 / 5) +
      (6 / 5 : ℝ) * (u2 - 1 / 5) ^ 2)) =
      (89 / 50 : ℝ) * ((u1 - 9 / 10) - (1 / 2 : ℝ) * (u2 - 1 / 5) - 8211 / 35600) ^ 2 +
      (1691 / 1000 : ℝ) * ((u2 - 1 / 5) - 19941 / 338200) ^ 2 + 143859439 / 4227500000 := by ring
  nlinarith [sq_nonneg ((u1 - 9 / 10) - (1 / 2 : ℝ) * (u2 - 1 / 5) - 8211 / 35600),
             sq_nonneg ((u2 - 1 / 5) - 19941 / 338200)]

/-! ### 3. Basic Lyapunov Properties & `HasDerivAt` Proofs -/

theorem omega3_iff_sublevel (u1 u2 : ℝ) :
    inOmega3 u1 u2 ↔ 0 < denomL3 u1 u2 ∧ V3 u1 u2 ≤ c3_val := by
  constructor
  · intro h
    have hL : 0 < denomL3 u1 u2 := by have := omega3_denom_ge h; linarith
    exact ⟨hL, (div_le_iff₀ hL).mpr h⟩
  · rintro ⟨hL, hV⟩
    exact (div_le_iff₀ hL).mp hV

lemma V3_eq_zero : V3 u1s u2s = 0 := by
  unfold V3 quadN3 denomL3; norm_num

lemma V3_pos_on_omega {u1 u2 : ℝ} (h : inOmega3 u1 u2) (hne : u1 ≠ u1s ∨ u2 ≠ u2s) :
    0 < V3 u1 u2 := by
  have hL : 0 < denomL3 u1 u2 := by have := omega3_denom_ge h; linarith
  have hN : 0 < quadN3 u1 u2 := by
    have hId : quadN3 u1 u2 = ((u1 - u1s) - (1 / 2 : ℝ) * (u2 - u2s)) ^ 2 +
        (19 / 20 : ℝ) * (u2 - u2s) ^ 2 := by unfold quadN3; ring
    rw [hId]
    rcases hne with h1 | h2
    · by_cases h2' : u2 = u2s
      · rw [h2', sub_self]; have : 0 < (u1 - u1s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1); linarith
      · have : 0 < (u2 - u2s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h2')
        nlinarith [sq_nonneg ((u1 - u1s) - (1 / 2 : ℝ) * (u2 - u2s))]
    · have : 0 < (u2 - u2s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h2)
      nlinarith [sq_nonneg ((u1 - u1s) - (1 / 2 : ℝ) * (u2 - u2s))]
  exact div_pos hN hL

lemma hasDerivAt_V3_u1 {u1 u2 : ℝ} (h : inOmega3 u1 u2) :
    HasDerivAt (fun x => V3 x u2) (dV3du1 u1 u2) u1 := by
  have hL : denomL3 u1 u2 ≠ 0 := by have := omega3_denom_ge h; linarith
  have hN : HasDerivAt (fun x => quadN3 x u2) (2 * (u1 - u1s) - (u2 - u2s)) u1 := by
    unfold quadN3
    have hd := (hasDerivAt_id u1).sub_const u1s
    convert ((hd.pow 2).sub (hd.mul_const (u2 - u2s))).add
      (hasDerivAt_const u1 ((6 / 5 : ℝ) * (u2 - u2s) ^ 2)) using 1; norm_num
  have hD : HasDerivAt (fun x => denomL3 x u2) (-(7 / 2 : ℝ)) u1 := by
    unfold denomL3
    have hd := ((hasDerivAt_id u1).sub_const u1s).const_mul (7 / 2 : ℝ)
    convert ((hasDerivAt_const u1 (1 : ℝ)).sub hd).add
      (hasDerivAt_const u1 ((9 / 10 : ℝ) * (u2 - u2s))) using 1; norm_num
  unfold V3 dV3du1
  convert hN.div hD hL using 1; ring

lemma hasDerivAt_V3_u2 {u1 u2 : ℝ} (h : inOmega3 u1 u2) :
    HasDerivAt (fun y => V3 u1 y) (dV3du2 u1 u2) u2 := by
  have hL : denomL3 u1 u2 ≠ 0 := by have := omega3_denom_ge h; linarith
  have hN : HasDerivAt (fun y => quadN3 u1 y) (-(u1 - u1s) + (12 / 5 : ℝ) * (u2 - u2s)) u2 := by
    unfold quadN3
    have hd := (hasDerivAt_id u2).sub_const u2s
    convert ((hasDerivAt_const u2 ((u1 - u1s) ^ 2)).sub (hd.const_mul (u1 - u1s))).add
      ((hd.pow 2).const_mul (6 / 5 : ℝ)) using 1; norm_num; ring
  have hD : HasDerivAt (fun y => denomL3 u1 y) (9 / 10 : ℝ) u2 := by
    unfold denomL3
    have hd := ((hasDerivAt_id u2).sub_const u2s).const_mul (9 / 10 : ℝ)
    convert (hasDerivAt_const u2 (1 - (7 / 2 : ℝ) * (u1 - u1s))).add hd using 1; ring
  unfold V3 dV3du2
  convert hN.div hD hL using 1; ring

lemma lie3_eq_vdotNum_div (u1 u2 : ℝ) :
    dV3du1 u1 u2 * f1_lossy u1 u2 + dV3du2 u1 u2 * f2_lossy u1 u2 =
      vdotNum3 u1 u2 / (denomL3 u1 u2) ^ 2 := by
  unfold dV3du1 dV3du2 vdotNum3; ring

/-! ### 4. Zone 1: Analytic Taylor–Lagrange Local Decay on `B(u*, 0.01)` -/

private lemma sin_u1s_bounds : (783 / 1000 : ℝ) ≤ Real.sin u1s ∧ Real.sin u1s ≤ 784 / 1000 := by
  have h1 := sinLo_le_sin 900000
  have h2 := sin_le_sinHi 900000
  have heq : ((900000 : Int) : ℝ) / SCALER = u1s := by norm_num [u1s, SCALER, SCALE]
  rw [heq] at h1 h2
  have hlo : (783 / 1000 : ℝ) ≤ ((sinLo 900000 : Int) : ℝ) / SCALER := by
    norm_num [sinLo, sinLoNonneg, fdiv, cdiv, SCALER, SCALE]
  have hhi : ((sinHi 900000 : Int) : ℝ) / SCALER ≤ 784 / 1000 := by
    norm_num [sinHi, sinHiNonneg, fdiv, cdiv, SCALER, SCALE]
  exact ⟨le_trans hlo h1, le_trans h2 hhi⟩

private lemma cos_u1s_bounds : (621 / 1000 : ℝ) ≤ Real.cos u1s ∧ Real.cos u1s ≤ 622 / 1000 := by
  have h1 := cosLoNonneg_le_cos (n := 900000) (by decide)
  have h2 := cos_le_cosHiNonneg (n := 900000) (by decide)
  have heq : ((900000 : Int) : ℝ) / SCALER = u1s := by norm_num [u1s, SCALER, SCALE]
  rw [heq] at h1 h2
  have hlo : (621 / 1000 : ℝ) ≤ ((cosLoNonneg 900000 : Int) : ℝ) / SCALER := by
    norm_num [cosLoNonneg, fdiv, cdiv, SCALER, SCALE]
  have hhi : ((cosHiNonneg 900000 : Int) : ℝ) / SCALER ≤ 622 / 1000 := by
    norm_num [cosHiNonneg, fdiv, cdiv, SCALER, SCALE]
  exact ⟨le_trans hlo h1, le_trans h2 hhi⟩

private lemma sin_u2s_bounds : (198 / 1000 : ℝ) ≤ Real.sin u2s ∧ Real.sin u2s ≤ 199 / 1000 := by
  have h1 := sinLo_le_sin 200000
  have h2 := sin_le_sinHi 200000
  have heq : ((200000 : Int) : ℝ) / SCALER = u2s := by norm_num [u2s, SCALER, SCALE]
  rw [heq] at h1 h2
  have hlo : (198 / 1000 : ℝ) ≤ ((sinLo 200000 : Int) : ℝ) / SCALER := by
    norm_num [sinLo, sinLoNonneg, fdiv, cdiv, SCALER, SCALE]
  have hhi : ((sinHi 200000 : Int) : ℝ) / SCALER ≤ 199 / 1000 := by
    norm_num [sinHi, sinHiNonneg, fdiv, cdiv, SCALER, SCALE]
  exact ⟨le_trans hlo h1, le_trans h2 hhi⟩

private lemma cos_u2s_bounds : (980 / 1000 : ℝ) ≤ Real.cos u2s ∧ Real.cos u2s ≤ 981 / 1000 := by
  have h1 := cosLoNonneg_le_cos (n := 200000) (by decide)
  have h2 := cos_le_cosHiNonneg (n := 200000) (by decide)
  have heq : ((200000 : Int) : ℝ) / SCALER = u2s := by norm_num [u2s, SCALER, SCALE]
  rw [heq] at h1 h2
  have hlo : (980 / 1000 : ℝ) ≤ ((cosLoNonneg 200000 : Int) : ℝ) / SCALER := by
    norm_num [cosLoNonneg, fdiv, cdiv, SCALER, SCALE]
  have hhi : ((cosHiNonneg 200000 : Int) : ℝ) / SCALER ≤ 981 / 1000 := by
    norm_num [cosHiNonneg, fdiv, cdiv, SCALER, SCALE]
  exact ⟨le_trans hlo h1, le_trans h2 hhi⟩

private lemma sin_diff_bounds : (644 / 1000 : ℝ) ≤ Real.sin (u1s - u2s) ∧ Real.sin (u1s - u2s) ≤ 645 / 1000 := by
  have h1 := sinLo_le_sin 700000
  have h2 := sin_le_sinHi 700000
  have heq : ((700000 : Int) : ℝ) / SCALER = u1s - u2s := by norm_num [u1s, u2s, SCALER, SCALE]
  rw [heq] at h1 h2
  have hlo : (644 / 1000 : ℝ) ≤ ((sinLo 700000 : Int) : ℝ) / SCALER := by
    norm_num [sinLo, sinLoNonneg, fdiv, cdiv, SCALER, SCALE]
  have hhi : ((sinHi 700000 : Int) : ℝ) / SCALER ≤ 645 / 1000 := by
    norm_num [sinHi, sinHiNonneg, fdiv, cdiv, SCALER, SCALE]
  exact ⟨le_trans hlo h1, le_trans h2 hhi⟩

private lemma cos_diff_bounds : (764 / 1000 : ℝ) ≤ Real.cos (u1s - u2s) ∧ Real.cos (u1s - u2s) ≤ 765 / 1000 := by
  have h1 := cosLoNonneg_le_cos (n := 700000) (by decide)
  have h2 := cos_le_cosHiNonneg (n := 700000) (by decide)
  have heq : ((700000 : Int) : ℝ) / SCALER = u1s - u2s := by norm_num [u1s, u2s, SCALER, SCALE]
  rw [heq] at h1 h2
  have hlo : (764 / 1000 : ℝ) ≤ ((cosLoNonneg 700000 : Int) : ℝ) / SCALER := by
    norm_num [cosLoNonneg, fdiv, cdiv, SCALER, SCALE]
  have hhi : ((cosHiNonneg 700000 : Int) : ℝ) / SCALER ≤ 765 / 1000 := by
    norm_num [cosHiNonneg, fdiv, cdiv, SCALER, SCALE]
  exact ⟨le_trans hlo h1, le_trans h2 hhi⟩

set_option maxHeartbeats 800000 in
private lemma zone1_algebraic_core
    (d1 d2 J11 J12 J21 J22 R1 R2 : ℝ)
    (hball : d1 ^ 2 + d2 ^ 2 ≤ 1 / 10000)
    (hne : d1 ≠ 0 ∨ d2 ≠ 0)
    (hR1 : |R1| ≤ 5 * (d1 ^ 2 + d2 ^ 2))
    (hR2 : |R2| ≤ 2 * (d1 ^ 2 + d2 ^ 2))
    (hJ11 : |J11| ≤ 3) (hJ12 : |J12| ≤ 1) (hJ21 : |J21| ≤ 1) (hJ22 : |J22| ≤ 3)
    (ha11 : 2 * J11 - J21 ≤ -(46 / 10 : ℝ))
    (ha22 : -J12 + (12 / 5 : ℝ) * J22 ≤ -(47 / 10 : ℝ))
    (ha12 : |2 * J12 - J11 + (12 / 5 : ℝ) * J21 - J22| ≤ 36 / 10) :
    (1 - (7 / 2 : ℝ) * d1 + (9 / 10 : ℝ) * d2) *
      ((2 * d1 - d2) * (J11 * d1 + J12 * d2 + R1) +
       (-d1 + (12 / 5 : ℝ) * d2) * (J21 * d1 + J22 * d2 + R2)) +
    (d1 ^ 2 - d1 * d2 + (6 / 5 : ℝ) * d2 ^ 2) *
      ((7 / 2 : ℝ) * (J11 * d1 + J12 * d2 + R1) - (9 / 10 : ℝ) * (J21 * d1 + J22 * d2 + R2)) < 0 := by
  have hd1_abs : |d1| ≤ 1 / 100 := abs_le_of_sq_le_sq (by nlinarith only [hball, sq_nonneg d2]) (by norm_num)
  have hd2_abs : |d2| ≤ 1 / 100 := abs_le_of_sq_le_sq (by nlinarith only [hball, sq_nonneg d1]) (by norm_num)
  have hd_sum : |d1| + |d2| ≤ 1 / 50 := by linarith only [hd1_abs, hd2_abs]
  have hsq_le : d1 ^ 2 + d2 ^ 2 ≤ (|d1| + |d2|) ^ 2 := by
    nlinarith only [sq_abs d1, sq_abs d2, abs_nonneg d1, abs_nonneg d2]
  have h2ab : 2 * (|d1| * |d2|) ≤ d1 ^ 2 + d2 ^ 2 := by
    nlinarith only [sq_nonneg (|d1| - |d2|), sq_abs d1, sq_abs d2]
  -- 1. Leading quadratic term ≤ -2.8 * (d1^2 + d2^2)
  have hlead : (2 * d1 - d2) * (J11 * d1 + J12 * d2) + (-d1 + (12 / 5 : ℝ) * d2) * (J21 * d1 + J22 * d2) ≤
      -(28 / 10 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by
    have hEq : (2 * d1 - d2) * (J11 * d1 + J12 * d2) + (-d1 + (12 / 5 : ℝ) * d2) * (J21 * d1 + J22 * d2) =
        (2 * J11 - J21) * d1 ^ 2 + (2 * J12 - J11 + (12 / 5 : ℝ) * J21 - J22) * (d1 * d2) +
        (-J12 + (12 / 5 : ℝ) * J22) * d2 ^ 2 := by ring
    rw [hEq]
    have h1 : |(2 * J12 - J11 + (12 / 5 : ℝ) * J21 - J22) * (d1 * d2)| ≤ (36 / 10 : ℝ) * (|d1| * |d2|) := by
      rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right ha12 (by positivity)
    have hcross : (2 * J12 - J11 + (12 / 5 : ℝ) * J21 - J22) * (d1 * d2) ≤ (18 / 10 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by
      linarith only [le_abs_self ((2 * J12 - J11 + (12 / 5 : ℝ) * J21 - J22) * (d1 * d2)), h1, h2ab]
    nlinarith only [ha11, ha22, hcross, sq_nonneg d1, sq_nonneg d2]
  -- 2. Bounds on |F1|, |F2|, |g1|, |g2|, N
  have hF1 : |J11 * d1 + J12 * d2 + R1| ≤ 4 * (|d1| + |d2|) := by
    have t1 := abs_add_le (J11 * d1 + J12 * d2) R1
    have t2 := abs_add_le (J11 * d1) (J12 * d2)
    rw [abs_mul, abs_mul] at t2
    have hR1_lin : |R1| ≤ (1 / 10 : ℝ) * (|d1| + |d2|) := by nlinarith only [hR1, hsq_le, hd_sum, abs_nonneg d1, abs_nonneg d2]
    nlinarith only [t1, t2, hJ11, hJ12, hR1_lin, abs_nonneg d1, abs_nonneg d2]
  have hF2 : |J21 * d1 + J22 * d2 + R2| ≤ 4 * (|d1| + |d2|) := by
    have t1 := abs_add_le (J21 * d1 + J22 * d2) R2
    have t2 := abs_add_le (J21 * d1) (J22 * d2)
    rw [abs_mul, abs_mul] at t2
    have hR2_lin : |R2| ≤ (1 / 10 : ℝ) * (|d1| + |d2|) := by nlinarith only [hR2, hsq_le, hd_sum, abs_nonneg d1, abs_nonneg d2]
    nlinarith only [t1, t2, hJ21, hJ22, hR2_lin, abs_nonneg d1, abs_nonneg d2]
  have hg1 : |2 * d1 - d2| ≤ 2 * |d1| + |d2| := by
    have t := abs_sub (2 * d1) d2; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t; exact t
  have hg2 : |-d1 + (12 / 5 : ℝ) * d2| ≤ |d1| + (12 / 5 : ℝ) * |d2| := by
    have t := abs_add_le (-d1) ((12 / 5 : ℝ) * d2)
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12 / 5)] at t; exact t
  have hN_nn : 0 ≤ d1 ^ 2 - d1 * d2 + (6 / 5 : ℝ) * d2 ^ 2 := by
    nlinarith only [sq_nonneg (d1 - (1 / 2 : ℝ) * d2), sq_nonneg d2]
  have hN_le : d1 ^ 2 - d1 * d2 + (6 / 5 : ℝ) * d2 ^ 2 ≤ 2 * (d1 ^ 2 + d2 ^ 2) := by
    nlinarith only [sq_nonneg (d1 + (1 / 2 : ℝ) * d2), sq_nonneg d2]
  -- 3. Bound the 3 perturbation terms
  have hterm1 : (2 * d1 - d2) * R1 + (-d1 + (12 / 5 : ℝ) * d2) * R2 ≤ (1 / 2 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by
    have h1 : |(2 * d1 - d2) * R1| ≤ (3 / 100 : ℝ) * (5 * (d1 ^ 2 + d2 ^ 2)) := by
      rw [abs_mul]; exact mul_le_mul (by linarith only [hg1, hd1_abs, hd2_abs]) hR1 (abs_nonneg _) (by norm_num)
    have h2 : |(-d1 + (12 / 5 : ℝ) * d2) * R2| ≤ (4 / 100 : ℝ) * (2 * (d1 ^ 2 + d2 ^ 2)) := by
      rw [abs_mul]; exact mul_le_mul (by linarith only [hg2, hd1_abs, hd2_abs]) hR2 (abs_nonneg _) (by norm_num)
    linarith only [le_abs_self ((2 * d1 - d2) * R1), le_abs_self ((-d1 + (12 / 5 : ℝ) * d2) * R2), h1, h2, sq_nonneg d1, sq_nonneg d2]
  have hterm2 : -((7 / 2 : ℝ) * d1 - (9 / 10 : ℝ) * d2) *
      ((2 * d1 - d2) * (J11 * d1 + J12 * d2 + R1) + (-d1 + (12 / 5 : ℝ) * d2) * (J21 * d1 + J22 * d2 + R2)) ≤
      (12 / 10 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by
    have hwd : |(7 / 2 : ℝ) * d1 - (9 / 10 : ℝ) * d2| ≤ 44 / 1000 := by
      have t := abs_sub ((7 / 2 : ℝ) * d1) ((9 / 10 : ℝ) * d2)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)] at t
      linarith only [t, hd1_abs, hd2_abs]
    have hgf : |(2 * d1 - d2) * (J11 * d1 + J12 * d2 + R1) + (-d1 + (12 / 5 : ℝ) * d2) * (J21 * d1 + J22 * d2 + R2)| ≤
        27 * (d1 ^ 2 + d2 ^ 2) := by
      have t := abs_add_le ((2 * d1 - d2) * (J11 * d1 + J12 * d2 + R1)) ((-d1 + (12 / 5 : ℝ) * d2) * (J21 * d1 + J22 * d2 + R2))
      have h1 : |(2 * d1 - d2) * (J11 * d1 + J12 * d2 + R1)| ≤ (2 * |d1| + |d2|) * (4 * (|d1| + |d2|)) := by
        rw [abs_mul]; exact mul_le_mul hg1 hF1 (abs_nonneg _) (by positivity)
      have h2 : |(-d1 + (12 / 5 : ℝ) * d2) * (J21 * d1 + J22 * d2 + R2)| ≤ (|d1| + (12 / 5 : ℝ) * |d2|) * (4 * (|d1| + |d2|)) := by
        rw [abs_mul]; exact mul_le_mul hg2 hF2 (abs_nonneg _) (by positivity)
      nlinarith only [t, h1, h2, h2ab, sq_abs d1, sq_abs d2, abs_nonneg d1, abs_nonneg d2]
    have hmul : |((7 / 2 : ℝ) * d1 - (9 / 10 : ℝ) * d2) *
        ((2 * d1 - d2) * (J11 * d1 + J12 * d2 + R1) + (-d1 + (12 / 5 : ℝ) * d2) * (J21 * d1 + J22 * d2 + R2))| ≤
        (44 / 1000 : ℝ) * (27 * (d1 ^ 2 + d2 ^ 2)) := by
      rw [abs_mul]; exact mul_le_mul hwd hgf (abs_nonneg _) (by norm_num)
    linarith only [(abs_le.mp hmul).1, sq_nonneg d1, sq_nonneg d2]
  have hterm3 : (d1 ^ 2 - d1 * d2 + (6 / 5 : ℝ) * d2 ^ 2) *
      ((7 / 2 : ℝ) * (J11 * d1 + J12 * d2 + R1) - (9 / 10 : ℝ) * (J21 * d1 + J22 * d2 + R2)) ≤
      (8 / 10 : ℝ) * (d1 ^ 2 + d2 ^ 2) := by
    have hwf : |(7 / 2 : ℝ) * (J11 * d1 + J12 * d2 + R1) - (9 / 10 : ℝ) * (J21 * d1 + J22 * d2 + R2)| ≤ 4 / 10 := by
      have t := abs_sub ((7 / 2 : ℝ) * (J11 * d1 + J12 * d2 + R1)) ((9 / 10 : ℝ) * (J21 * d1 + J22 * d2 + R2))
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)] at t
      linarith only [t, hF1, hF2, hd_sum]
    have hmul : |(d1 ^ 2 - d1 * d2 + (6 / 5 : ℝ) * d2 ^ 2) *
        ((7 / 2 : ℝ) * (J11 * d1 + J12 * d2 + R1) - (9 / 10 : ℝ) * (J21 * d1 + J22 * d2 + R2))| ≤
        (2 * (d1 ^ 2 + d2 ^ 2)) * (4 / 10 : ℝ) := by
      rw [abs_mul, abs_of_nonneg hN_nn]
      exact mul_le_mul hN_le hwf (abs_nonneg _) (by positivity)
    linarith only [(abs_le.mp hmul).2, sq_nonneg d1, sq_nonneg d2]
  have hid : (1 - (7 / 2 : ℝ) * d1 + (9 / 10 : ℝ) * d2) *
      ((2 * d1 - d2) * (J11 * d1 + J12 * d2 + R1) +
       (-d1 + (12 / 5 : ℝ) * d2) * (J21 * d1 + J22 * d2 + R2)) +
      (d1 ^ 2 - d1 * d2 + (6 / 5 : ℝ) * d2 ^ 2) *
      ((7 / 2 : ℝ) * (J11 * d1 + J12 * d2 + R1) - (9 / 10 : ℝ) * (J21 * d1 + J22 * d2 + R2)) =
      ((2 * d1 - d2) * (J11 * d1 + J12 * d2) + (-d1 + (12 / 5 : ℝ) * d2) * (J21 * d1 + J22 * d2)) +
      ((2 * d1 - d2) * R1 + (-d1 + (12 / 5 : ℝ) * d2) * R2) +
      (-((7 / 2 : ℝ) * d1 - (9 / 10 : ℝ) * d2) *
        ((2 * d1 - d2) * (J11 * d1 + J12 * d2 + R1) + (-d1 + (12 / 5 : ℝ) * d2) * (J21 * d1 + J22 * d2 + R2))) +
      (d1 ^ 2 - d1 * d2 + (6 / 5 : ℝ) * d2 ^ 2) *
        ((7 / 2 : ℝ) * (J11 * d1 + J12 * d2 + R1) - (9 / 10 : ℝ) * (J21 * d1 + J22 * d2 + R2)) := by ring
  have hr2_pos : 0 < d1 ^ 2 + d2 ^ 2 := by
    rcases hne with h1 | h2
    · linarith only [sq_pos_of_ne_zero h1, sq_nonneg d2]
    · linarith only [sq_pos_of_ne_zero h2, sq_nonneg d1]
  linarith only [hid, hlead, hterm1, hterm2, hterm3, hr2_pos]

theorem zone1_local_decay3 {u1 u2 : ℝ}
    (hball : (u1 - u1s) ^ 2 + (u2 - u2s) ^ 2 ≤ 1 / 10000)
    (hne : u1 ≠ u1s ∨ u2 ≠ u2s) : vdotNum3 u1 u2 < 0 := by
  have ⟨hs1_lo, hs1_hi⟩ := sin_u1s_bounds
  have ⟨hc1_lo, hc1_hi⟩ := cos_u1s_bounds
  have ⟨hs2_lo, hs2_hi⟩ := sin_u2s_bounds
  have ⟨hc2_lo, hc2_hi⟩ := cos_u2s_bounds
  have ⟨hs12_lo, hs12_hi⟩ := sin_diff_bounds
  have ⟨hc12_lo, hc12_hi⟩ := cos_diff_bounds
  have hrs1 : |Real.sin u1 - Real.sin u1s - Real.cos u1s * (u1 - u1s)| ≤ (u1 - u1s) ^ 2 / 2 := by
    have h := sin_taylor2_bound u1s (u1 - u1s); rwa [add_sub_cancel] at h
  have hrc1 : |Real.cos u1 - Real.cos u1s + Real.sin u1s * (u1 - u1s)| ≤ (u1 - u1s) ^ 2 / 2 := by
    have h := cos_taylor_remainder u1s (u1 - u1s); rwa [add_sub_cancel] at h
  have hrs2 : |Real.sin u2 - Real.sin u2s - Real.cos u2s * (u2 - u2s)| ≤ (u2 - u2s) ^ 2 / 2 := by
    have h := sin_taylor2_bound u2s (u2 - u2s); rwa [add_sub_cancel] at h
  have hrc2 : |Real.cos u2 - Real.cos u2s + Real.sin u2s * (u2 - u2s)| ≤ (u2 - u2s) ^ 2 / 2 := by
    have h := cos_taylor_remainder u2s (u2 - u2s); rwa [add_sub_cancel] at h
  have hrs12 : |Real.sin (u1 - u2) - Real.sin (u1s - u2s) - Real.cos (u1s - u2s) * ((u1 - u1s) - (u2 - u2s))| ≤
      ((u1 - u1s) - (u2 - u2s)) ^ 2 / 2 := by
    have h := sin_taylor2_bound (u1s - u2s) ((u1 - u1s) - (u2 - u2s))
    have : u1s - u2s + ((u1 - u1s) - (u2 - u2s)) = u1 - u2 := by ring
    rwa [this] at h
  have hrc12 : |Real.cos (u1 - u2) - Real.cos (u1s - u2s) + Real.sin (u1s - u2s) * ((u1 - u1s) - (u2 - u2s))| ≤
      ((u1 - u1s) - (u2 - u2s)) ^ 2 / 2 := by
    have h := cos_taylor_remainder (u1s - u2s) ((u1 - u1s) - (u2 - u2s))
    have : u1s - u2s + ((u1 - u1s) - (u2 - u2s)) = u1 - u2 := by ring
    rwa [this] at h
  have hd_diff_sq : ((u1 - u1s) - (u2 - u2s)) ^ 2 ≤ 2 * ((u1 - u1s) ^ 2 + (u2 - u2s) ^ 2) := by
    nlinarith [sq_nonneg ((u1 - u1s) + (u2 - u2s))]
  have hne' : u1 - u1s ≠ 0 ∨ u2 - u2s ≠ 0 :=
    hne.imp sub_ne_zero.mpr sub_ne_zero.mpr
  let J11 := -3 * Real.cos u1s + (2 / 5 : ℝ) * Real.sin u1s - 2 * Real.cos (u1s - u2s) + (4 / 5 : ℝ) * Real.sin (u1s - u2s)
  let J12 := -Real.cos u2s - (2 / 5 : ℝ) * Real.sin u2s + 2 * Real.cos (u1s - u2s) - (4 / 5 : ℝ) * Real.sin (u1s - u2s)
  let J21 := -Real.cos u1s - (2 / 5 : ℝ) * Real.sin u1s + (1 / 2 : ℝ) * Real.cos (u1s - u2s) + (1 / 5 : ℝ) * Real.sin (u1s - u2s)
  let J22 := -(3 / 2 : ℝ) * Real.cos u2s - (1 / 5 : ℝ) * Real.sin u2s - (1 / 2 : ℝ) * Real.cos (u1s - u2s) - (1 / 5 : ℝ) * Real.sin (u1s - u2s)
  let rs1 := Real.sin u1 - Real.sin u1s - Real.cos u1s * (u1 - u1s)
  let rc1 := Real.cos u1 - Real.cos u1s + Real.sin u1s * (u1 - u1s)
  let rs2 := Real.sin u2 - Real.sin u2s - Real.cos u2s * (u2 - u2s)
  let rc2 := Real.cos u2 - Real.cos u2s + Real.sin u2s * (u2 - u2s)
  let rs12 := Real.sin (u1 - u2) - Real.sin (u1s - u2s) - Real.cos (u1s - u2s) * ((u1 - u1s) - (u2 - u2s))
  let rc12 := Real.cos (u1 - u2) - Real.cos (u1s - u2s) + Real.sin (u1s - u2s) * ((u1 - u1s) - (u2 - u2s))
  let R1 := -3 * rs1 - (2 / 5 : ℝ) * rc1 - rs2 + (2 / 5 : ℝ) * rc2 - 2 * rs12 - (4 / 5 : ℝ) * rc12
  let R2 := -rs1 + (2 / 5 : ℝ) * rc1 - (3 / 2 : ℝ) * rs2 + (1 / 5 : ℝ) * rc2 + (1 / 2 : ℝ) * rs12 - (1 / 5 : ℝ) * rc12
  have hR1 : |R1| ≤ 5 * ((u1 - u1s) ^ 2 + (u2 - u2s) ^ 2) := by
    have t1 := abs_sub (-3 * rs1 - (2 / 5 : ℝ) * rc1 - rs2 + (2 / 5 : ℝ) * rc2 - 2 * rs12) ((4 / 5 : ℝ) * rc12)
    have t2 := abs_sub (-3 * rs1 - (2 / 5 : ℝ) * rc1 - rs2 + (2 / 5 : ℝ) * rc2) (2 * rs12)
    have t3 := abs_add_le (-3 * rs1 - (2 / 5 : ℝ) * rc1 - rs2) ((2 / 5 : ℝ) * rc2)
    have t4 := abs_sub (-3 * rs1 - (2 / 5 : ℝ) * rc1) rs2
    have t5 := abs_sub (-3 * rs1) ((2 / 5 : ℝ) * rc1)
    simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5), abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)] at t1 t2 t3 t4 t5
    change |R1| ≤ _
    dsimp only [R1]
    linarith [t1, t2, t3, t4, t5, hrs1, hrc1, hrs2, hrc2, hrs12, hrc12, hd_diff_sq, sq_nonneg (u1 - u1s), sq_nonneg (u2 - u2s)]
  have hR2 : |R2| ≤ 2 * ((u1 - u1s) ^ 2 + (u2 - u2s) ^ 2) := by
    have t1 := abs_sub (-rs1 + (2 / 5 : ℝ) * rc1 - (3 / 2 : ℝ) * rs2 + (1 / 5 : ℝ) * rc2 + (1 / 2 : ℝ) * rs12) ((1 / 5 : ℝ) * rc12)
    have t2 := abs_add_le (-rs1 + (2 / 5 : ℝ) * rc1 - (3 / 2 : ℝ) * rs2 + (1 / 5 : ℝ) * rc2) ((1 / 2 : ℝ) * rs12)
    have t3 := abs_add_le (-rs1 + (2 / 5 : ℝ) * rc1 - (3 / 2 : ℝ) * rs2) ((1 / 5 : ℝ) * rc2)
    have t4 := abs_sub (-rs1 + (2 / 5 : ℝ) * rc1) ((3 / 2 : ℝ) * rs2)
    have t5 := abs_add_le (-rs1) ((2 / 5 : ℝ) * rc1)
    simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at t1 t2 t3 t4 t5
    change |R2| ≤ _
    dsimp only [R2]
    linarith [t1, t2, t3, t4, t5, hrs1, hrc1, hrs2, hrc2, hrs12, hrc12, hd_diff_sq, sq_nonneg (u1 - u1s), sq_nonneg (u2 - u2s)]
  have hcore := zone1_algebraic_core (u1 - u1s) (u2 - u2s) J11 J12 J21 J22 R1 R2 hball hne' hR1 hR2
    (abs_le.mpr ⟨by dsimp [J11]; linarith, by dsimp [J11]; linarith⟩)
    (abs_le.mpr ⟨by dsimp [J12]; linarith, by dsimp [J12]; linarith⟩)
    (abs_le.mpr ⟨by dsimp [J21]; linarith, by dsimp [J21]; linarith⟩)
    (abs_le.mpr ⟨by dsimp [J22]; linarith, by dsimp [J22]; linarith⟩)
    (by dsimp [J11, J21]; linarith)
    (by dsimp [J12, J22]; linarith)
    (abs_le.mpr ⟨by dsimp [J11, J12, J21, J22]; linarith, by dsimp [J11, J12, J21, J22]; linarith⟩)
  have hf1_eq : f1_lossy u1 u2 = J11 * (u1 - u1s) + J12 * (u2 - u2s) + R1 := by
    unfold f1_lossy C1_lossy; dsimp [J11, J12, R1, rs1, rc1, rs2, rc2, rs12, rc12]; ring
  have hf2_eq : f2_lossy u1 u2 = J21 * (u1 - u1s) + J22 * (u2 - u2s) + R2 := by
    unfold f2_lossy C2_lossy; dsimp [J21, J22, R2, rs1, rc1, rs2, rc2, rs12, rc12]; ring
  have hEq : vdotNum3 u1 u2 =
      (1 - (7 / 2 : ℝ) * (u1 - u1s) + (9 / 10 : ℝ) * (u2 - u2s)) *
        ((2 * (u1 - u1s) - (u2 - u2s)) * (J11 * (u1 - u1s) + J12 * (u2 - u2s) + R1) +
         (-(u1 - u1s) + (12 / 5 : ℝ) * (u2 - u2s)) * (J21 * (u1 - u1s) + J22 * (u2 - u2s) + R2)) +
      ((u1 - u1s) ^ 2 - (u1 - u1s) * (u2 - u2s) + (6 / 5 : ℝ) * (u2 - u2s) ^ 2) *
        ((7 / 2 : ℝ) * (J11 * (u1 - u1s) + J12 * (u2 - u2s) + R1) -
         (9 / 10 : ℝ) * (J21 * (u1 - u1s) + J22 * (u2 - u2s) + R2)) := by
    unfold vdotNum3 denomL3 quadN3; rw [hf1_eq, hf2_eq]
  rw [hEq]; exact hcore

/-! ### 5. Zone 2: Kernel-Verified Fixed-Point `Int` Interval Trees (`by decide`) -/

def fpC1_lossy : FPInterval :=
  let s1 := fpSin ⟨900000, 900000⟩; let c1 := fpCos ⟨900000, 900000⟩
  let s2 := fpSin ⟨200000, 200000⟩; let c2 := fpCos ⟨200000, 200000⟩
  let s12 := fpSin ⟨700000, 700000⟩; let c12 := fpCos ⟨700000, 700000⟩
  fpAdd (fpAdd (fpAdd (fpScale 3 s1) (fpMul ⟨400000, 400000⟩ c1))
               (fpSub s2 (fpMul ⟨400000, 400000⟩ c2)))
        (fpAdd (fpScale 2 s12) (fpMul ⟨800000, 800000⟩ c12))

def fpC2_lossy : FPInterval :=
  let s1 := fpSin ⟨900000, 900000⟩; let c1 := fpCos ⟨900000, 900000⟩
  let s2 := fpSin ⟨200000, 200000⟩; let c2 := fpCos ⟨200000, 200000⟩
  let s12 := fpSin ⟨700000, 700000⟩; let c12 := fpCos ⟨700000, 700000⟩
  fpAdd (fpAdd (fpSub s1 (fpMul ⟨400000, 400000⟩ c1))
               (fpSub (fpMul ⟨1500000, 1500000⟩ s2) (fpMul ⟨200000, 200000⟩ c2)))
        (fpAdd (fpMul ⟨-500000, -500000⟩ s12) (fpMul ⟨200000, 200000⟩ c12))

def checkLeaf3 (I1 I2 : FPInterval) : Bool :=
  let d1 := fpSub I1 ⟨900000, 900000⟩
  let d2 := fpSub I2 ⟨200000, 200000⟩
  let dist2 := fpAdd (fpSq d1) (fpSq d2)
  if dist2.hi ≤ 100 then true
  else
    let N := fpAdd (fpSub (fpSq d1) (fpMul d1 d2)) (fpMul ⟨1200000, 1200000⟩ (fpSq d2))
    let L := fpSub ⟨1000000, 1000000⟩
      (fpAdd (fpMul ⟨3500000, 3500000⟩ d1) (fpMul ⟨-900000, -900000⟩ d2))
    let sub := fpSub N (fpMul ⟨430000, 430000⟩ L)
    if 0 < sub.lo then true
    else
      let diff := fpSub I1 I2
      if 1200000 < diff.lo || diff.hi < -1200000 then true
      else
        let diffC : FPInterval := ⟨max diff.lo (-1200000), min diff.hi 1200000⟩
        let s1 := fpSin I1; let c1 := fpCos I1
        let s2 := fpSin I2; let c2 := fpCos I2
        let s12 := fpSin diffC; let c12 := fpCos diffC
        let F1 := fpSub (fpSub (fpAdd (fpSub (fpSub (fpSub fpC1_lossy (fpScale 3 s1))
          (fpMul ⟨400000, 400000⟩ c1)) s2) (fpMul ⟨400000, 400000⟩ c2))
          (fpScale 2 s12)) (fpMul ⟨800000, 800000⟩ c12)
        let F2 := fpSub (fpAdd (fpAdd (fpSub (fpAdd (fpSub fpC2_lossy s1)
          (fpMul ⟨400000, 400000⟩ c1)) (fpMul ⟨1500000, 1500000⟩ s2))
          (fpMul ⟨200000, 200000⟩ c2)) (fpMul ⟨500000, 500000⟩ s12))
          (fpMul ⟨200000, 200000⟩ c12)
        let g1 := fpSub (fpScale 2 d1) d2
        let g2 := fpAdd (fpScale (-1) d1) (fpMul ⟨2400000, 2400000⟩ d2)
        let gradNf := fpAdd (fpMul g1 F1) (fpMul g2 F2)
        let wf := fpAdd (fpMul ⟨3500000, 3500000⟩ F1) (fpMul ⟨-900000, -900000⟩ F2)
        let vdot := fpAdd (fpMul L gradNf) (fpMul N wf)
        decide (vdot.hi < 0)

def checkTree3 : CertTree3 → FPInterval → FPInterval → Bool
  | .leaf, I1, I2 => checkLeaf3 I1 I2
  | .splitX mid l r, I1, I2 =>
      decide (I1.lo ≤ mid ∧ mid ≤ I1.hi) &&
      checkTree3 l ⟨I1.lo, mid⟩ I2 &&
      checkTree3 r ⟨mid, I1.hi⟩ I2
  | .splitY mid l r, I1, I2 =>
      decide (I2.lo ≤ mid ∧ mid ≤ I2.hi) &&
      checkTree3 l I1 ⟨I2.lo, mid⟩ &&
      checkTree3 r I1 ⟨mid, I2.hi⟩

private lemma mem_const3 (k : Int) : (FPInterval.mk k k).mem ((k : ℝ) / SCALER) :=
  ⟨le_refl _, le_refl _⟩

private lemma mem_fpC1_lossy : fpC1_lossy.mem C1_lossy := by
  have hs1 : (fpSin ⟨900000, 900000⟩).mem (Real.sin u1s) := by
    have : u1s = ((900000 : Int) : ℝ) / SCALER := by norm_num [u1s, SCALER, SCALE]
    rw [this]; exact mem_sin (mem_const3 900000) (by decide) (by decide)
  have hc1 : (fpCos ⟨900000, 900000⟩).mem (Real.cos u1s) := by
    have : u1s = ((900000 : Int) : ℝ) / SCALER := by norm_num [u1s, SCALER, SCALE]
    rw [this]; exact mem_cos (mem_const3 900000) (by decide) (by decide)
  have hs2 : (fpSin ⟨200000, 200000⟩).mem (Real.sin u2s) := by
    have : u2s = ((200000 : Int) : ℝ) / SCALER := by norm_num [u2s, SCALER, SCALE]
    rw [this]; exact mem_sin (mem_const3 200000) (by decide) (by decide)
  have hc2 : (fpCos ⟨200000, 200000⟩).mem (Real.cos u2s) := by
    have : u2s = ((200000 : Int) : ℝ) / SCALER := by norm_num [u2s, SCALER, SCALE]
    rw [this]; exact mem_cos (mem_const3 200000) (by decide) (by decide)
  have hs12 : (fpSin ⟨700000, 700000⟩).mem (Real.sin (u1s - u2s)) := by
    have : u1s - u2s = ((700000 : Int) : ℝ) / SCALER := by norm_num [u1s, u2s, SCALER, SCALE]
    rw [this]; exact mem_sin (mem_const3 700000) (by decide) (by decide)
  have hc12 : (fpCos ⟨700000, 700000⟩).mem (Real.cos (u1s - u2s)) := by
    have : u1s - u2s = ((700000 : Int) : ℝ) / SCALER := by norm_num [u1s, u2s, SCALER, SCALE]
    rw [this]; exact mem_cos (mem_const3 700000) (by decide) (by decide)
  have h := mem_add (mem_add (mem_add (mem_scale (k := 3) hs1) (mem_mul (mem_const3 400000) hc1))
                             (mem_sub hs2 (mem_mul (mem_const3 400000) hc2)))
                    (mem_add (mem_scale (k := 2) hs12) (mem_mul (mem_const3 800000) hc12))
  convert h using 1; unfold C1_lossy; norm_num [SCALER, SCALE]; ring

private lemma mem_fpC2_lossy : fpC2_lossy.mem C2_lossy := by
  have hs1 : (fpSin ⟨900000, 900000⟩).mem (Real.sin u1s) := by
    have : u1s = ((900000 : Int) : ℝ) / SCALER := by norm_num [u1s, SCALER, SCALE]
    rw [this]; exact mem_sin (mem_const3 900000) (by decide) (by decide)
  have hc1 : (fpCos ⟨900000, 900000⟩).mem (Real.cos u1s) := by
    have : u1s = ((900000 : Int) : ℝ) / SCALER := by norm_num [u1s, SCALER, SCALE]
    rw [this]; exact mem_cos (mem_const3 900000) (by decide) (by decide)
  have hs2 : (fpSin ⟨200000, 200000⟩).mem (Real.sin u2s) := by
    have : u2s = ((200000 : Int) : ℝ) / SCALER := by norm_num [u2s, SCALER, SCALE]
    rw [this]; exact mem_sin (mem_const3 200000) (by decide) (by decide)
  have hc2 : (fpCos ⟨200000, 200000⟩).mem (Real.cos u2s) := by
    have : u2s = ((200000 : Int) : ℝ) / SCALER := by norm_num [u2s, SCALER, SCALE]
    rw [this]; exact mem_cos (mem_const3 200000) (by decide) (by decide)
  have hs12 : (fpSin ⟨700000, 700000⟩).mem (Real.sin (u1s - u2s)) := by
    have : u1s - u2s = ((700000 : Int) : ℝ) / SCALER := by norm_num [u1s, u2s, SCALER, SCALE]
    rw [this]; exact mem_sin (mem_const3 700000) (by decide) (by decide)
  have hc12 : (fpCos ⟨700000, 700000⟩).mem (Real.cos (u1s - u2s)) := by
    have : u1s - u2s = ((700000 : Int) : ℝ) / SCALER := by norm_num [u1s, u2s, SCALER, SCALE]
    rw [this]; exact mem_cos (mem_const3 700000) (by decide) (by decide)
  have h := mem_add (mem_add (mem_sub hs1 (mem_mul (mem_const3 400000) hc1))
                             (mem_sub (mem_mul (mem_const3 1500000) hs2) (mem_mul (mem_const3 200000) hc2)))
                    (mem_add (mem_mul (mem_const3 (-500000)) hs12) (mem_mul (mem_const3 200000) hc12))
  convert h using 1; unfold C2_lossy; norm_num [SCALER, SCALE]; ring

lemma checkLeaf3_sound {I1 I2 : FPInterval}
    (h1_b : -1200000 ≤ I1.lo ∧ I1.hi ≤ 1200000)
    (h2_b : -1200000 ≤ I2.lo ∧ I2.hi ≤ 1200000)
    (hchk : checkLeaf3 I1 I2 = true) :
    ∀ u1 u2 : ℝ, I1.mem u1 → I2.mem u2 → inOmega3 u1 u2 → (u1 ≠ u1s ∨ u2 ≠ u2s) → vdotNum3 u1 u2 < 0 := by
  intro u1 u2 hu1 hu2 hOm hne
  have hSafe := omega3_subset_safe hOm
  unfold checkLeaf3 at hchk
  set d1I := fpSub I1 ⟨900000, 900000⟩
  set d2I := fpSub I2 ⟨200000, 200000⟩
  have hd1 : d1I.mem (u1 - u1s) := by
    have : u1s = ((900000 : Int) : ℝ) / SCALER := by norm_num [u1s, SCALER, SCALE]
    rw [this]; exact mem_sub hu1 (mem_const3 900000)
  have hd2 : d2I.mem (u2 - u2s) := by
    have : u2s = ((200000 : Int) : ℝ) / SCALER := by norm_num [u2s, SCALER, SCALE]
    rw [this]; exact mem_sub hu2 (mem_const3 200000)
  set dist2I := fpAdd (fpSq d1I) (fpSq d2I)
  have hdist2 : dist2I.mem ((u1 - u1s) ^ 2 + (u2 - u2s) ^ 2) := mem_add (mem_sq hd1) (mem_sq hd2)
  by_cases hball : dist2I.hi ≤ 100
  · refine zone1_local_decay3 ?_ hne
    have hhi : (dist2I.hi : ℝ) / SCALER ≤ (100 : ℝ) / SCALER :=
      div_le_div_of_nonneg_right (by exact_mod_cast hball) (by norm_num [SCALER, SCALE])
    have hle := le_trans hdist2.2 hhi
    norm_num [SCALER, SCALE] at hle ⊢; linarith
  · rw [if_neg hball] at hchk
    set NI := fpAdd (fpSub (fpSq d1I) (fpMul d1I d2I)) (fpMul ⟨1200000, 1200000⟩ (fpSq d2I))
    set LI := fpSub ⟨1000000, 1000000⟩
      (fpAdd (fpMul ⟨3500000, 3500000⟩ d1I) (fpMul ⟨-900000, -900000⟩ d2I))
    set subI := fpSub NI (fpMul ⟨430000, 430000⟩ LI)
    have hN : NI.mem (quadN3 u1 u2) := by
      have h := mem_add (mem_sub (mem_sq hd1) (mem_mul hd1 hd2))
                        (mem_mul (mem_const3 1200000) (mem_sq hd2))
      convert h using 1; unfold quadN3; norm_num [SCALER, SCALE]
    have hL : LI.mem (denomL3 u1 u2) := by
      have h := mem_sub (mem_const3 1000000)
                        (mem_add (mem_mul (mem_const3 3500000) hd1) (mem_mul (mem_const3 (-900000)) hd2))
      convert h using 1; unfold denomL3; norm_num [SCALER, SCALE]; ring
    have hsub : subI.mem (quadN3 u1 u2 - c3_val * denomL3 u1 u2) := by
      have h := mem_sub hN (mem_mul (mem_const3 430000) hL)
      convert h using 1; unfold c3_val; norm_num [SCALER, SCALE]
    by_cases hout : 0 < subI.lo
    · exfalso
      have hlo : (0 : ℝ) < (subI.lo : ℝ) / SCALER :=
        div_pos (Int.cast_pos.mpr hout) (by norm_num [SCALER, SCALE])
      unfold inOmega3 at hOm; linarith [hlo, hsub.1, hOm]
    · rw [if_neg hout] at hchk
      set diffI := fpSub I1 I2
      have hdiff : diffI.mem (u1 - u2) := mem_sub hu1 hu2
      have hdiff_safe : (-1200000 : ℝ) / SCALER ≤ u1 - u2 ∧ u1 - u2 ≤ (1200000 : ℝ) / SCALER := by
        have h12 := abs_le.mp hSafe.2.2
        unfold gmax3 at h12; norm_num [SCALER, SCALE]
        exact ⟨by linarith [h12.1], by linarith [h12.2]⟩
      by_cases hhex : (1200000 < diffI.lo || diffI.hi < -1200000) = true
      · exfalso
        rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hhex
        rcases hhex with hgt | hlt
        · have : (1200000 : ℝ) / SCALER < (diffI.lo : ℝ) / SCALER :=
            div_lt_div_of_pos_right (by exact_mod_cast hgt) (by norm_num [SCALER, SCALE])
          linarith [hdiff.1, hdiff_safe.2]
        · have : (diffI.hi : ℝ) / SCALER < (-1200000 : ℝ) / SCALER :=
            div_lt_div_of_pos_right (by exact_mod_cast hlt) (by norm_num [SCALER, SCALE])
          linarith [hdiff.2, hdiff_safe.1]
      · rw [if_neg hhex] at hchk
        rw [decide_eq_true_eq] at hchk
        set diffC : FPInterval := ⟨max diffI.lo (-1200000), min diffI.hi 1200000⟩
        have hS : (0 : ℝ) < SCALER := by norm_num [SCALER, SCALE]
        have hdiffC : diffC.mem (u1 - u2) := by
          unfold FPInterval.mem; simp only [diffC]; constructor
          · rw [div_le_iff₀ hS]; push_cast
            exact max_le ((div_le_iff₀ hS).mp hdiff.1) ((div_le_iff₀ hS).mp hdiff_safe.1)
          · rw [le_div_iff₀ hS]; push_cast
            exact le_min ((le_div_iff₀ hS).mp hdiff.2) ((le_div_iff₀ hS).mp hdiff_safe.2)
        have hs1 : (fpSin I1).mem (Real.sin u1) := mem_sin hu1 h1_b.1 h1_b.2
        have hc1 : (fpCos I1).mem (Real.cos u1) := mem_cos hu1 h1_b.1 h1_b.2
        have hs2 : (fpSin I2).mem (Real.sin u2) := mem_sin hu2 h2_b.1 h2_b.2
        have hc2 : (fpCos I2).mem (Real.cos u2) := mem_cos hu2 h2_b.1 h2_b.2
        have hs12 : (fpSin diffC).mem (Real.sin (u1 - u2)) := mem_sin hdiffC (le_max_right _ _) (min_le_right _ _)
        have hc12 : (fpCos diffC).mem (Real.cos (u1 - u2)) := mem_cos hdiffC (le_max_right _ _) (min_le_right _ _)
        set F1I := fpSub (fpSub (fpAdd (fpSub (fpSub (fpSub fpC1_lossy (fpScale 3 (fpSin I1)))
          (fpMul ⟨400000, 400000⟩ (fpCos I1))) (fpSin I2)) (fpMul ⟨400000, 400000⟩ (fpCos I2)))
          (fpScale 2 (fpSin diffC))) (fpMul ⟨800000, 800000⟩ (fpCos diffC))
        set F2I := fpSub (fpAdd (fpAdd (fpSub (fpAdd (fpSub fpC2_lossy (fpSin I1))
          (fpMul ⟨400000, 400000⟩ (fpCos I1))) (fpMul ⟨1500000, 1500000⟩ (fpSin I2)))
          (fpMul ⟨200000, 200000⟩ (fpCos I2))) (fpMul ⟨500000, 500000⟩ (fpSin diffC)))
          (fpMul ⟨200000, 200000⟩ (fpCos diffC))
        set g1I := fpSub (fpScale 2 d1I) d2I
        set g2I := fpAdd (fpScale (-1) d1I) (fpMul ⟨2400000, 2400000⟩ d2I)
        set gradI := fpAdd (fpMul g1I F1I) (fpMul g2I F2I)
        set wfI := fpAdd (fpMul ⟨3500000, 3500000⟩ F1I) (fpMul ⟨-900000, -900000⟩ F2I)
        set vdotI := fpAdd (fpMul LI gradI) (fpMul NI wfI)
        have hF1 : F1I.mem (f1_lossy u1 u2) := by
          have h := mem_sub (mem_sub (mem_add (mem_sub (mem_sub (mem_sub mem_fpC1_lossy (mem_scale (k := 3) hs1))
            (mem_mul (mem_const3 400000) hc1)) hs2) (mem_mul (mem_const3 400000) hc2))
            (mem_scale (k := 2) hs12)) (mem_mul (mem_const3 800000) hc12)
          convert h using 1; unfold f1_lossy; norm_num [SCALER, SCALE]
        have hF2 : F2I.mem (f2_lossy u1 u2) := by
          have h := mem_sub (mem_add (mem_add (mem_sub (mem_add (mem_sub mem_fpC2_lossy hs1)
            (mem_mul (mem_const3 400000) hc1)) (mem_mul (mem_const3 1500000) hs2))
            (mem_mul (mem_const3 200000) hc2)) (mem_mul (mem_const3 500000) hs12))
            (mem_mul (mem_const3 200000) hc12)
          convert h using 1; unfold f2_lossy; norm_num [SCALER, SCALE]
        have hg1 : g1I.mem (2 * (u1 - u1s) - (u2 - u2s)) := by
          have h := mem_sub (mem_scale (k := 2) hd1) hd2
          convert h using 1
        have hg2 : g2I.mem (-(u1 - u1s) + (12 / 5 : ℝ) * (u2 - u2s)) := by
          have h := mem_add (mem_scale (k := -1) hd1) (mem_mul (mem_const3 2400000) hd2)
          convert h using 1; norm_num [SCALER, SCALE]
        have hgrad : gradI.mem
            ((2 * (u1 - u1s) - (u2 - u2s)) * f1_lossy u1 u2 +
             (-(u1 - u1s) + (12 / 5 : ℝ) * (u2 - u2s)) * f2_lossy u1 u2) :=
          mem_add (mem_mul hg1 hF1) (mem_mul hg2 hF2)
        have hwf : wfI.mem ((7 / 2 : ℝ) * f1_lossy u1 u2 - (9 / 10 : ℝ) * f2_lossy u1 u2) := by
          have h := mem_add (mem_mul (mem_const3 3500000) hF1) (mem_mul (mem_const3 (-900000)) hF2)
          convert h using 1; norm_num [SCALER, SCALE]; ring
        have hvdot : vdotI.mem (vdotNum3 u1 u2) := mem_add (mem_mul hL hgrad) (mem_mul hN hwf)
        have hhi : (vdotI.hi : ℝ) / SCALER < 0 :=
          div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hchk) (by norm_num [SCALER, SCALE])
        exact lt_of_le_of_lt hvdot.2 hhi

theorem checkTree3_sound (t : CertTree3) (I1 I2 : FPInterval)
    (h1_b : -1200000 ≤ I1.lo ∧ I1.hi ≤ 1200000)
    (h2_b : -1200000 ≤ I2.lo ∧ I2.hi ≤ 1200000)
    (hchk : checkTree3 t I1 I2 = true) :
    ∀ u1 u2 : ℝ, I1.mem u1 → I2.mem u2 → inOmega3 u1 u2 → (u1 ≠ u1s ∨ u2 ≠ u2s) → vdotNum3 u1 u2 < 0 := by
  induction t generalizing I1 I2 with
  | leaf => exact checkLeaf3_sound h1_b h2_b hchk
  | splitX mid l r ihl ihr =>
    unfold checkTree3 at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨hlo, hhi⟩, hl⟩, hr⟩ := hchk
    intro u1 u2 hu1 hu2 hOm hne
    rcases le_total u1 ((mid : ℝ) / SCALER) with hle | hge
    · exact ihl ⟨I1.lo, mid⟩ I2 ⟨h1_b.1, le_trans hhi h1_b.2⟩ h2_b hl u1 u2 ⟨hu1.1, hle⟩ hu2 hOm hne
    · exact ihr ⟨mid, I1.hi⟩ I2 ⟨le_trans h1_b.1 hlo, h1_b.2⟩ h2_b hr u1 u2 ⟨hge, hu1.2⟩ hu2 hOm hne
  | splitY mid l r ihl ihr =>
    unfold checkTree3 at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨hlo, hhi⟩, hl⟩, hr⟩ := hchk
    intro u1 u2 hu1 hu2 hOm hne
    rcases le_total u2 ((mid : ℝ) / SCALER) with hle | hge
    · exact ihl I1 ⟨I2.lo, mid⟩ h1_b ⟨h2_b.1, le_trans hhi h2_b.2⟩ hl u1 u2 hu1 ⟨hu2.1, hle⟩ hOm hne
    · exact ihr I1 ⟨mid, I2.hi⟩ h1_b ⟨le_trans h2_b.1 hlo, h2_b.2⟩ hr u1 u2 hu1 ⟨hge, hu2.2⟩ hOm hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem qLL_verified : checkTree3 qLL ⟨-1200000, 0⟩ ⟨-1200000, 0⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem qLU_verified : checkTree3 qLU ⟨-1200000, 0⟩ ⟨0, 1200000⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem qRL_verified : checkTree3 qRL ⟨0, 1200000⟩ ⟨-1200000, 0⟩ = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem qRU_verified : checkTree3 qRU ⟨0, 1200000⟩ ⟨0, 1200000⟩ = true := by decide

/-- Complete STRICT Lie derivative decay `vdotNum3 u1 u2 < 0` on ALL of `Ω_{c3} \ {u*}` (ZERO `sorry`s!). -/
theorem lie_deriv_neg_lossy {u1 u2 : ℝ} (h : inOmega3 u1 u2) (hne : u1 ≠ u1s ∨ u2 ≠ u2s) :
    vdotNum3 u1 u2 < 0 := by
  have hSafe := omega3_subset_safe h
  have h1 := abs_le.mp hSafe.1
  have h2 := abs_le.mp hSafe.2.1
  unfold gmax3 at h1 h2
  rcases le_total u1 0 with hu1_le | hu1_ge
  · rcases le_total u2 0 with hu2_le | hu2_ge
    · exact checkTree3_sound qLL ⟨-1200000, 0⟩ ⟨-1200000, 0⟩ (by decide) (by decide) qLL_verified u1 u2
        (by unfold FPInterval.mem; norm_num [SCALER, SCALE]; exact ⟨h1.1, hu1_le⟩)
        (by unfold FPInterval.mem; norm_num [SCALER, SCALE]; exact ⟨h2.1, hu2_le⟩) h hne
    · exact checkTree3_sound qLU ⟨-1200000, 0⟩ ⟨0, 1200000⟩ (by decide) (by decide) qLU_verified u1 u2
        (by unfold FPInterval.mem; norm_num [SCALER, SCALE]; exact ⟨h1.1, hu1_le⟩)
        (by unfold FPInterval.mem; norm_num [SCALER, SCALE]; exact ⟨hu2_ge, h2.2⟩) h hne
  · rcases le_total u2 0 with hu2_le | hu2_ge
    · exact checkTree3_sound qRL ⟨0, 1200000⟩ ⟨-1200000, 0⟩ (by decide) (by decide) qRL_verified u1 u2
        (by unfold FPInterval.mem; norm_num [SCALER, SCALE]; exact ⟨hu1_ge, h1.2⟩)
        (by unfold FPInterval.mem; norm_num [SCALER, SCALE]; exact ⟨h2.1, hu2_le⟩) h hne
    · exact checkTree3_sound qRU ⟨0, 1200000⟩ ⟨0, 1200000⟩ (by decide) (by decide) qRU_verified u1 u2
        (by unfold FPInterval.mem; norm_num [SCALER, SCALE]; exact ⟨hu1_ge, h1.2⟩)
        (by unfold FPInterval.mem; norm_num [SCALER, SCALE]; exact ⟨hu2_ge, h2.2⟩) h hne

#print axioms omega3_subset_safe
#print axioms omega3_denom_ge
#print axioms lie_deriv_neg_lossy

end DroopMicrogrid.LossyRing
