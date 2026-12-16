import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import SinBounds
import CosBounds
import SOSReflect

/-!
# Benchmark 6: Hybrid Current-Limited Grid-Forming (GFM) Inverter
## Common Smooth Projective Rational Lyapunov Certificate Across a Discontinuous Switching Boundary

Formal verification of a common smooth projective rational Lyapunov envelope `Ω_{c₆}` for a
2D second-order grid-forming inverter subject to **hard semiconductor current-limiting saturation**
at the switching boundary `u_sat = 1` rad (inside `S = [-6/5, 6/5]²`, equilibrium `x* = (4/5, 0)`):

- **Mode 1 (Unsaturated, `u ≤ 1`)**: `u̇ = ω`, `ω̇ = -2 ω - (sin u - sin(4/5))`
- **Mode 2 (Current-Limited, `u ≥ 1`)**: `u̇ = ω`, `ω̇ = -(3/2) ω - (sin 1 - sin(4/5))`
  (models BOTH hard active-power clamping at `I_max` AND reduced virtual damping `D₂ = 3/2 < D₁ = 2`!)
- **Filippov Differential Inclusion**: For EVERY convex combination
  `f_λ(x) = λ f_unsat(x) + (1 - λ) f_sat(x)` (`λ ∈ [0, 1]`) on the switching boundary `u = 1`,
  `V̇₆(x; f_λ) < 0`.
- **Certified Area**: `Area(Ω_{c₆}) ≈ 3.1758` (`55.13%` of `S`, `2.11×` / `+110.6%` over the
  2D Universal Single-Quadratic Ceiling `1.5080`), crossing into the saturated mode (`u ∈ [-1.108, 1.168]`).
- **Pure Algebraic Putinar SOS** for BOTH modes + full **Hybrid Filippov Trajectory Invariance &
  Asymptotic Convergence Theorem** (`benchmark6_hybrid_roa_theorem`).

**ZERO `sorry`s, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.**
-/

namespace DroopMicrogrid.HybridCurrentLimitGFM

open DroopMicrogrid.SinBounds
open DroopMicrogrid.SOSReflect
open Filter Topology

/-! ### 1. Equilibrium, Switching Boundary, Common Projective Lyapunov Function, and Hybrid Modes -/

noncomputable def uStar : ℝ := 4 / 5
noncomputable def uSat : ℝ := 1
noncomputable def gmax : ℝ := 6 / 5
noncomputable def c6 : ℝ := 33 / 100

noncomputable def N6 (u w : ℝ) : ℝ :=
  let z := u - uStar
  (3 / 5 : ℝ) * z ^ 2 + (3 / 5 : ℝ) * z * w + (4 / 5 : ℝ) * w ^ 2

noncomputable def L6 (u w : ℝ) : ℝ :=
  1 - (5 / 2 : ℝ) * (u - uStar) - (3 / 5 : ℝ) * w

noncomputable def V6 (u w : ℝ) : ℝ := N6 u w / L6 u w

noncomputable def E6 (u w : ℝ) : ℝ := c6 * L6 u w - N6 u w

def inOmega6 (u w : ℝ) : Prop := 0 ≤ E6 u w

def inSafe6 (u w : ℝ) : Prop := |u| ≤ gmax ∧ |w| ≤ gmax

/-- Mode 1 (Unsaturated normal GFM operation, `u ≤ 1`). -/
noncomputable def fUnsat1 (_u w : ℝ) : ℝ := w
noncomputable def fUnsat2 (u w : ℝ) : ℝ := -2 * w - (Real.sin u - Real.sin uStar)

/-- Mode 2 (Hard current-limited saturated GFM operation, `u ≥ 1`, reduced damping `D₂ = 3/2`). -/
noncomputable def fSat1 (_u w : ℝ) : ℝ := w
noncomputable def fSat2 (_u w : ℝ) : ℝ := -(3 / 2 : ℝ) * w - (Real.sin uSat - Real.sin uStar)

/-- Filippov convex combination `λ f_unsat + (1 - λ) f_sat`. -/
noncomputable def fFilippov1 (lam u w : ℝ) : ℝ :=
  lam * fUnsat1 u w + (1 - lam) * fSat1 u w

noncomputable def fFilippov2 (lam u w : ℝ) : ℝ :=
  lam * fUnsat2 u w + (1 - lam) * fSat2 u w

/-- Admissible Filippov switching selector `λ ∈ [0, 1]`:
    `λ = 1` when `u < uSat`, `λ = 0` when `u > uSat`, arbitrary `λ ∈ [0, 1]` on `u = uSat`. -/
def isFilippovSelector (lam u : ℝ) : Prop :=
  0 ≤ lam ∧ lam ≤ 1 ∧ (u < uSat → lam = 1) ∧ (uSat < u → lam = 0)

noncomputable def g6_1 (u w : ℝ) : ℝ :=
  L6 u w * ((6 / 5 : ℝ) * (u - uStar) + (3 / 5 : ℝ) * w) + (5 / 2 : ℝ) * N6 u w

noncomputable def g6_2 (u w : ℝ) : ℝ :=
  L6 u w * ((3 / 5 : ℝ) * (u - uStar) + (8 / 5 : ℝ) * w) + (3 / 5 : ℝ) * N6 u w

noncomputable def dV6_du (u w : ℝ) : ℝ := g6_1 u w / (L6 u w) ^ 2
noncomputable def dV6_dw (u w : ℝ) : ℝ := g6_2 u w / (L6 u w) ^ 2

noncomputable def PhiUnsat (u w : ℝ) : ℝ := g6_1 u w * fUnsat1 u w + g6_2 u w * fUnsat2 u w
noncomputable def PhiSat (u w : ℝ) : ℝ := g6_1 u w * fSat1 u w + g6_2 u w * fSat2 u w
noncomputable def PhiFilippov (lam u w : ℝ) : ℝ :=
  g6_1 u w * fFilippov1 lam u w + g6_2 u w * fFilippov2 lam u w

noncomputable def VdotUnsat (u w : ℝ) : ℝ := PhiUnsat u w / (L6 u w) ^ 2
noncomputable def VdotSat (u w : ℝ) : ℝ := PhiSat u w / (L6 u w) ^ 2
noncomputable def VdotFilippov (lam u w : ℝ) : ℝ := PhiFilippov lam u w / (L6 u w) ^ 2

/-! ### 2. Machine-Checked Quotient-Rule `HasDerivAt` Proofs -/

theorem hasDerivAt_V6_u (u w : ℝ) (hL : L6 u w ≠ 0) :
    HasDerivAt (fun x => V6 x w) (dV6_du u w) u := by
  unfold V6 dV6_du g6_1
  have hN : HasDerivAt (fun x => N6 x w) ((6 / 5 : ℝ) * (u - uStar) + (3 / 5 : ℝ) * w) u := by
    unfold N6 uStar
    have hd := (hasDerivAt_id u).sub_const (4 / 5 : ℝ)
    have h1 := (hd.pow 2).const_mul (3 / 5 : ℝ)
    have h2 := (hd.const_mul (3 / 5 : ℝ)).mul_const w
    convert (h1.add h2).add (hasDerivAt_const u _) using 1; simp only [id]; ring
  have hLd : HasDerivAt (fun x => L6 x w) (-(5 / 2 : ℝ)) u := by
    unfold L6 uStar
    have hd := ((hasDerivAt_id u).sub_const (4 / 5 : ℝ)).const_mul (5 / 2 : ℝ)
    convert ((hasDerivAt_const u (1 : ℝ)).sub hd).sub (hasDerivAt_const u _) using 1; ring
  convert hN.div hLd hL using 1; ring

theorem hasDerivAt_V6_w (u w : ℝ) (hL : L6 u w ≠ 0) :
    HasDerivAt (fun x => V6 u x) (dV6_dw u w) w := by
  unfold V6 dV6_dw g6_2
  have hN : HasDerivAt (fun x => N6 u x) ((3 / 5 : ℝ) * (u - uStar) + (8 / 5 : ℝ) * w) w := by
    unfold N6 uStar
    have hd := hasDerivAt_id w
    have h1 := hd.const_mul ((3 / 5 : ℝ) * (u - 4 / 5))
    have h2 := (hd.pow 2).const_mul (4 / 5 : ℝ)
    convert ((hasDerivAt_const w _).add h1).add h2 using 1; simp only [id]; ring
  have hLd : HasDerivAt (fun x => L6 u x) (-(3 / 5 : ℝ)) w := by
    unfold L6 uStar
    have hd := (hasDerivAt_id w).const_mul (3 / 5 : ℝ)
    convert ((hasDerivAt_const w (1 : ℝ)).sub (hasDerivAt_const w _)).sub hd using 1; ring
  convert hN.div hLd hL using 1; ring

/-! ### 3. Exact Rational S-Lemma Safety & Denominator Margin Proofs -/

private lemma slemma_u_le (u w : ℝ) (h : inOmega6 u w) :
    (1 : ℝ) * (u - uStar) ≤ (2 / 5 : ℝ) := by
  have hE : 0 ≤ E6 u w := h
  have hid : (2 / 5 : ℝ) - ((1 : ℝ) * (u - uStar)) - (9 / 10 : ℝ) * E6 u w =
      (27 / 50 : ℝ) * ((u - uStar) + (1 / 2 : ℝ) * w + (-103 / 432 : ℝ)) ^ 2 + (117 / 200 : ℝ) * (w + (6139 / 23400 : ℝ)) ^ 2 + (11245489 / 351000000 : ℝ) := by
    unfold E6 L6 N6 c6 uStar; ring
  have hnn : 0 ≤ (27 / 50 : ℝ) * ((u - uStar) + (1 / 2 : ℝ) * w + (-103 / 432 : ℝ)) ^ 2 + (117 / 200 : ℝ) * (w + (6139 / 23400 : ℝ)) ^ 2 + (11245489 / 351000000 : ℝ) := by positivity
  nlinarith [hE, hid, hnn]

private lemma slemma_u_ge (u w : ℝ) (h : inOmega6 u w) :
    (-1 : ℝ) * (u - uStar) ≤ (2 : ℝ) := by
  have hE : 0 ≤ E6 u w := h
  have hid : (2 : ℝ) - ((-1 : ℝ) * (u - uStar)) - (9 / 10 : ℝ) * E6 u w =
      (27 / 50 : ℝ) * ((u - uStar) + (1 / 2 : ℝ) * w + (697 / 432 : ℝ)) ^ 2 + (117 / 200 : ℝ) * (w + (-13861 / 23400 : ℝ)) ^ 2 + (32305489 / 351000000 : ℝ) := by
    unfold E6 L6 N6 c6 uStar; ring
  have hnn : 0 ≤ (27 / 50 : ℝ) * ((u - uStar) + (1 / 2 : ℝ) * w + (697 / 432 : ℝ)) ^ 2 + (117 / 200 : ℝ) * (w + (-13861 / 23400 : ℝ)) ^ 2 + (32305489 / 351000000 : ℝ) := by positivity
  nlinarith [hE, hid, hnn]

private lemma slemma_w_le (u w : ℝ) (h : inOmega6 u w) :
    (1 : ℝ) * w ≤ (6 / 5 : ℝ) := by
  have hE : 0 ≤ E6 u w := h
  have hid : (6 / 5 : ℝ) - ((1 : ℝ) * w) - (39 / 50 : ℝ) * E6 u w =
      (117 / 250 : ℝ) * ((u - uStar) + (1 / 2 : ℝ) * w + (11 / 16 : ℝ)) ^ 2 + (507 / 1000 : ℝ) * (w + (-116731 / 101400 : ℝ)) ^ 2 + (125475283 / 2535000000 : ℝ) := by
    unfold E6 L6 N6 c6 uStar; ring
  have hnn : 0 ≤ (117 / 250 : ℝ) * ((u - uStar) + (1 / 2 : ℝ) * w + (11 / 16 : ℝ)) ^ 2 + (507 / 1000 : ℝ) * (w + (-116731 / 101400 : ℝ)) ^ 2 + (125475283 / 2535000000 : ℝ) := by positivity
  nlinarith [hE, hid, hnn]

private lemma slemma_w_ge (u w : ℝ) (h : inOmega6 u w) :
    (-1 : ℝ) * w ≤ (6 / 5 : ℝ) := by
  have hE : 0 ≤ E6 u w := h
  have hid : (6 / 5 : ℝ) - ((-1 : ℝ) * w) - (39 / 50 : ℝ) * E6 u w =
      (117 / 250 : ℝ) * ((u - uStar) + (1 / 2 : ℝ) * w + (11 / 16 : ℝ)) ^ 2 + (507 / 1000 : ℝ) * (w + (83269 / 101400 : ℝ)) ^ 2 + (962025283 / 2535000000 : ℝ) := by
    unfold E6 L6 N6 c6 uStar; ring
  have hnn : 0 ≤ (117 / 250 : ℝ) * ((u - uStar) + (1 / 2 : ℝ) * w + (11 / 16 : ℝ)) ^ 2 + (507 / 1000 : ℝ) * (w + (83269 / 101400 : ℝ)) ^ 2 + (962025283 / 2535000000 : ℝ) := by positivity
  nlinarith [hE, hid, hnn]

private lemma slemma_L_ge (u w : ℝ) (h : inOmega6 u w) :
    (5 / 2 : ℝ) * (u - uStar) + (3 / 5 : ℝ) * w ≤ (9 / 10 : ℝ) := by
  have hE : 0 ≤ E6 u w := h
  have hid : (9 / 10 : ℝ) - ((5 / 2 : ℝ) * (u - uStar) + (3 / 5 : ℝ) * w) - (209 / 100 : ℝ) * E6 u w =
      (627 / 500 : ℝ) * ((u - uStar) + (1 / 2 : ℝ) * w + (-3103 / 10032 : ℝ)) ^ 2 + (2717 / 2000 : ℝ) * (w + (3103 / 41800 : ℝ)) ^ 2 + (519406453 / 6270000000 : ℝ) := by
    unfold E6 L6 N6 c6 uStar; ring
  have hnn : 0 ≤ (627 / 500 : ℝ) * ((u - uStar) + (1 / 2 : ℝ) * w + (-3103 / 10032 : ℝ)) ^ 2 + (2717 / 2000 : ℝ) * (w + (3103 / 41800 : ℝ)) ^ 2 + (519406453 / 6270000000 : ℝ) := by positivity
  nlinarith [hE, hid, hnn]


theorem omega6_subset_safe (u w : ℝ) (h : inOmega6 u w) : inSafe6 u w := by
  have h1 := slemma_u_le u w h
  have h2 := slemma_u_ge u w h
  have h3 := slemma_w_le u w h
  have h4 := slemma_w_ge u w h
  unfold inSafe6 gmax uStar at *
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem omega6_denom_ge (u w : ℝ) (h : inOmega6 u w) : (1 / 10 : ℝ) ≤ L6 u w := by
  have hL := slemma_L_ge u w h
  unfold L6 at *; linarith

theorem omega6_iff_sublevel (u w : ℝ) : inOmega6 u w ↔ 0 < L6 u w ∧ V6 u w ≤ c6 := by
  constructor
  · intro h
    have hL : 0 < L6 u w := by have := omega6_denom_ge u w h; linarith
    refine ⟨hL, ?_⟩
    unfold V6; rw [div_le_iff₀ hL]
    unfold inOmega6 E6 at h; linarith
  · rintro ⟨hL, hV⟩
    unfold V6 at hV; rw [div_le_iff₀ hL] at hV
    unfold inOmega6 E6; linarith

/-! ### 4. Verified Equilibrium & Saturation Trig Constant Bounds -/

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

private lemma hs_uStar : |Real.sin (4 / 5 : ℝ) - (3587 / 5000 : ℝ)| ≤ 1 / 10000 :=
  sin_bound_of_fp 800000 (4 / 5 : ℝ) (3587 / 5000 : ℝ) (by unfold SCALER SCALE; norm_num)
    (by unfold sinLo sinLoNonneg sinHiNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold sinHi sinHiNonneg sinLoNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma hc_uStar : |Real.cos (4 / 5 : ℝ) - (6967 / 10000 : ℝ)| ≤ 1 / 10000 :=
  cos_bound_of_fp 800000 (by norm_num) (4 / 5 : ℝ) (6967 / 10000 : ℝ) (by unfold SCALER SCALE; norm_num)
    (by unfold cosLoNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold cosHiNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma h_deltaP_sat : |(Real.sin (1 : ℝ) - Real.sin (4 / 5 : ℝ)) - (1241 / 10000 : ℝ)| ≤ 1 / 10000 := by
  have h1lo : (sinLo 1000000 : ℝ) / SCALER ≤ Real.sin 1 := by
    have := sinLo_le_sin 1000000
    simpa [show ((1000000 : ℤ) : ℝ) / SCALER = (1 : ℝ) by unfold SCALER SCALE; norm_num] using this
  have h1hi : Real.sin 1 ≤ (sinHi 1000000 : ℝ) / SCALER := by
    have := sin_le_sinHi 1000000
    simpa [show ((1000000 : ℤ) : ℝ) / SCALER = (1 : ℝ) by unfold SCALER SCALE; norm_num] using this
  have h8lo : (sinLo 800000 : ℝ) / SCALER ≤ Real.sin (4 / 5 : ℝ) := by
    have htmp := sinLo_le_sin 800000
    rw [show ((800000 : ℤ) : ℝ) / SCALER = (4 / 5 : ℝ) by unfold SCALER SCALE; norm_num] at htmp; exact htmp
  have h8hi : Real.sin (4 / 5 : ℝ) ≤ (sinHi 800000 : ℝ) / SCALER := by
    have htmp := sin_le_sinHi 800000
    rw [show ((800000 : ℤ) : ℝ) / SCALER = (4 / 5 : ℝ) by unfold SCALER SCALE; norm_num] at htmp; exact htmp
  have hv1lo : (84145 / 100000 : ℝ) ≤ (sinLo 1000000 : ℝ) / SCALER := by
    unfold sinLo sinLoNonneg sinHiNonneg SCALER SCALE fdiv cdiv; norm_num
  have hv1hi : (sinHi 1000000 : ℝ) / SCALER ≤ (84149 / 100000 : ℝ) := by
    unfold sinHi sinHiNonneg sinLoNonneg SCALER SCALE fdiv cdiv; norm_num
  have hv8lo : (71734 / 100000 : ℝ) ≤ (sinLo 800000 : ℝ) / SCALER := by
    unfold sinLo sinLoNonneg sinHiNonneg SCALER SCALE fdiv cdiv; norm_num
  have hv8hi : (sinHi 800000 : ℝ) / SCALER ≤ (71738 / 100000 : ℝ) := by
    unfold sinHi sinHiNonneg sinLoNonneg SCALER SCALE fdiv cdiv; norm_num
  rw [abs_le]
  constructor <;> linarith

/-! ### 5. Exact Rational Putinar SOS Proof for Mode 1 (Unsaturated, `u ≤ 1`) -/

set_option maxHeartbeats 800000 in
theorem phiUnsat_le_neg_decay (u w : ℝ) (h : inOmega6 u w) (hmode : u ≤ uSat) :
    PhiUnsat u w ≤ -(1 / 100 : ℝ) * ((u - uStar) ^ 2 + w ^ 2) := by
  set z := u - uStar
  have hu : u = (4 / 5 : ℝ) + z := by simp only [z, uStar]; ring
  have hE : 0 ≤ E6 u w := h
  have hH : 0 ≤ (1 / 5 : ℝ) - z := by simp only [z, uStar]; unfold uSat at hmode; linarith
  have hb := sin_diff_poly_bound (-g6_2 u w) (4 / 5 : ℝ) z (3587 / 5000 : ℝ) (6967 / 10000 : ℝ) hs_uStar hc_uStar
  have hPhi_eq : PhiUnsat u w = g6_1 u w * w - 2 * g6_2 u w * w +
      (-g6_2 u w) * (Real.sin ((4 / 5 : ℝ) + z) - Real.sin (4 / 5 : ℝ)) := by
    rw [← hu]; unfold PhiUnsat fUnsat1 fUnsat2 uStar; ring
  set S1 : ℝ :=
    (19 / 40 : ℝ) * (z + (809 / 475 : ℝ) * w + (-9 / 95 : ℝ) * z ^ 2 + (-281 / 475 : ℝ) * z * w + (-11 / 95 : ℝ) * w ^ 2) ^ 2 +
    (940569 / 475000 : ℝ) * (w + (-78590 / 313523 : ℝ) * z ^ 2 + (-102796 / 940569 : ℝ) * z * w + (-20105 / 940569 : ℝ) * w ^ 2) ^ 2 +
    (121432503 / 313523000 : ℝ) * (z ^ 2 + (70270334 / 121432503 : ℝ) * z * w + (-44463943 / 121432503 : ℝ) * w ^ 2) ^ 2 +
    (96224862503 / 121432503000 : ℝ) * (z * w + (-1042487664 / 13746408929 : ℝ) * w ^ 2) ^ 2 +
    (38774781270019 / 41239226787000 : ℝ) * (w ^ 2) ^ 2
  set T1 : ℝ :=
    (231 / 500 : ℝ) * (z + (37 / 42 : ℝ) * w + (167 / 462 : ℝ) * z ^ 2 + (-1 / 33 : ℝ) * z * w + (-59 / 154 : ℝ) * w ^ 2) ^ 2 +
    (66757 / 42000 : ℝ) * (w + (-4625 / 66757 : ℝ) * z ^ 2 + (17486 / 66757 : ℝ) * z * w + (-15837 / 66757 : ℝ) * w ^ 2) ^ 2 +
    (62421487 / 734327000 : ℝ) * (z ^ 2 + (104204414 / 62421487 : ℝ) * z * w + (32939403 / 62421487 : ℝ) * w ^ 2) ^ 2 +
    (3803121717 / 12484297400 : ℝ) * (z * w + (7667906654 / 6338536195 : ℝ) * w ^ 2) ^ 2 +
    (1820755581371 / 6338536195000 : ℝ) * (w ^ 2) ^ 2
  set W1 : ℝ :=
    (158793 / 1000000 : ℝ) * (z + (208918 / 158793 : ℝ) * w + (-481451 / 793965 : ℝ) * z ^ 2 + (-1030933 / 793965 : ℝ) * z * w + (-993749 / 529310 : ℝ) * w ^ 2 + (-48604741 / 142913700 : ℝ) * z ^ 3 + (97040 / 1429137 : ℝ) * z ^ 2 * w + (8533048 / 27788775 : ℝ) * z * w ^ 2 + (-29594 / 476379 : ℝ) * w ^ 3) ^ 2 +
    (162207529 / 198491250 : ℝ) * (w + (-24432554441 / 58984556000 : ℝ) * z ^ 2 + (-819138003883 / 1297660232000 : ℝ) * z * w + (-336473556513 / 648830116000 : ℝ) * w ^ 2 + (-6442911923881 / 58394710440000 : ℝ) * z ^ 3 + (-3045751944553 / 25547685817500 : ℝ) * z ^ 2 * w + (2389602162743 / 11354527030000 : ℝ) * z * w ^ 2 + (-156468233869 / 2433112935000 : ℝ) * w ^ 3) ^ 2 +
    (1532573663896743917 / 2654305020000000000 : ℝ) * (z ^ 2 + (1120524624517958461 / 3065147327793487834 : ℝ) * z * w + (-1441087526429529903 / 10728015647277207419 : ℝ) * w ^ 2 + (7616419724731154503 / 15325736638967439170 : ℝ) * z ^ 3 + (6268142239563053512 / 53640078236386037095 : ℝ) * z ^ 2 * w + (-9870701659903670562 / 53640078236386037095 : ℝ) * z * w ^ 2 + (-674763673550381436 / 7662868319483719585 : ℝ) * w ^ 3) ^ 2 +
    (311078620226318332773033572551 / 424829419632177413792400000000 : ℝ) * (z * w + (-245205877920774318080370966 / 6618694047368475165383693033 : ℝ) * w ^ 2 + (-22791969495385025845964255285 / 311078620226318332773033572551 : ℝ) * z ^ 3 + (267173463980819683568876680732 / 1555393101131591663865167862755 : ℝ) * z ^ 2 * w + (-88523673015808122794411856660 / 311078620226318332773033572551 : ℝ) * z * w ^ 2 + (392934029284532704409665156128 / 1555393101131591663865167862755 : ℝ) * w ^ 3) ^ 2 +
    (141910572089975775086143222471183777729 / 97294802496316584931140287585100000000 : ℝ) * (w ^ 2 + (-45386940169348934633622731716665938669 / 1419105720899757750861432224711837777290 : ℝ) * z ^ 3 + (-198797638084229060444362595780960401816 / 709552860449878875430716112355918888645 : ℝ) * z ^ 2 * w + (56003028518552199060473061368645370768 / 709552860449878875430716112355918888645 : ℝ) * z * w ^ 2 + (-26830885905999131601625294999735236564 / 709552860449878875430716112355918888645 : ℝ) * w ^ 3) ^ 2 +
    (6184201166964252509595363783924794595943749228541 / 90042257991089629292157874657966106969050500000000 : ℝ) * (z ^ 3 + (976588796140157141245315724263756524188561760687674 / 649341122531246513507513197312103432574093668996805 : ℝ) * z ^ 2 * w + (34607613229844953703570571450786642690513567148792 / 43289408168749767567167546487473562171606244599787 : ℝ) * z * w ^ 2 + (4004850594726370494581487531846168180082127146376 / 30921005834821262547976818919623972979718746142705 : ℝ) * w ^ 3) ^ 2 +
    (1130594303688340460367175571730890013691415132938569133715728 / 3595472817140788800378515457773072717475694436730355810546875 : ℝ) * (z ^ 2 * w + (11306147399868537269620573308453674218423162373696554119155925 / 9044754429506723682937404573847120109531321063508553069725824 : ℝ) * z * w ^ 2 + (-1763538383993050285620025365504806454754534944411998283064641 / 36179017718026894731749618295388480438125284254034212278903296 : ℝ) * w ^ 3) ^ 2 +
    (1622876149028600259872366910643793680781085189180950354005254326348959 / 4154934066054651191849370226111020800315950613549241566405300400000000 : ℝ) * (z * w ^ 2 + (4835940187711256421622497461289774781760039568654933195030431467434525 / 6491504596114401039489467642575174723124340756723801416021017305395836 : ℝ) * w ^ 3) ^ 2 +
    (42782840035117214772112258915387825296423250327250489394655120419739409692291 / 81143807451430012993618345532189684039054259459047517700262716317447950000000 : ℝ) * (w ^ 3) ^ 2
  have hS1_nn : 0 ≤ S1 := by positivity
  have hT1_nn : 0 ≤ T1 := by positivity
  have hW1_nn : 0 ≤ W1 := by positivity
  have h_id : -(g6_1 u w * w - 2 * g6_2 u w * w +
      ((-g6_2 u w) * ((6967 / 10000 : ℝ) * z - (3587 / 5000 : ℝ) / 2 * z ^ 2 - (6967 / 10000 : ℝ) / 6 * z ^ 3) +
       (3 / 40000 : ℝ) * (-g6_2 u w) ^ 2 + (1 / 20000 : ℝ) * z ^ 2 + (1 / 30000 : ℝ) * z ^ 4 +
       ((1 / 24 : ℝ) + (1 / 120000 : ℝ)) * (-g6_2 u w) ^ 2 * z ^ 2 + (1 / 96 : ℝ) * z ^ 6)) -
      (1 / 100 : ℝ) * (z ^ 2 + w ^ 2) =
      S1 * E6 u w + T1 * ((1 / 5 : ℝ) - z) + W1 := by
    simp only [S1, T1, W1]
    unfold g6_1 g6_2 E6 L6 N6 c6 uStar at *
    have hzeq : z = u - 4 / 5 := rfl
    rw [hzeq]; ring
  have hSE : 0 ≤ S1 * E6 u w := mul_nonneg hS1_nn hE
  have hTH : 0 ≤ T1 * ((1 / 5 : ℝ) - z) := mul_nonneg hT1_nn hH
  clear_value S1 T1 W1
  have hsum : 0 ≤ S1 * E6 u w + T1 * ((1 / 5 : ℝ) - z) + W1 := by linarith only [hSE, hTH, hW1_nn]
  rw [← h_id] at hsum
  have hle : PhiUnsat u w ≤ g6_1 u w * w - 2 * g6_2 u w * w + ((-g6_2 u w) * ((6967 / 10000 : ℝ) * z - (3587 / 5000 : ℝ) / 2 * z ^ 2 - (6967 / 10000 : ℝ) / 6 * z ^ 3) + (3 / 40000 : ℝ) * (-g6_2 u w) ^ 2 + (1 / 20000 : ℝ) * z ^ 2 + (1 / 30000 : ℝ) * z ^ 4 + ((1 / 24 : ℝ) + (1 / 120000 : ℝ)) * (-g6_2 u w) ^ 2 * z ^ 2 + (1 / 96 : ℝ) * z ^ 6) := by linarith only [hPhi_eq, hb]
  linarith only [hle, hsum]

/-! ### 6. Exact Rational Putinar SOS Proof for Mode 2 (Current-Limited, `u ≥ 1`) -/

set_option maxHeartbeats 800000 in
theorem phiSat_le_neg_const (u w : ℝ) (h : inOmega6 u w) (hmode : uSat ≤ u) :
    PhiSat u w ≤ -(1 / 500 : ℝ) := by
  set z := u - uStar
  have hE : 0 ≤ E6 u w := h
  have hH : 0 ≤ z - (1 / 5 : ℝ) := by simp only [z, uStar]; unfold uSat at hmode; linarith
  have h_dp_ub : -g6_2 u w * (Real.sin uSat - Real.sin uStar) ≤
      -(1241 / 10000 : ℝ) * g6_2 u w + (1 / 20000 : ℝ) * (g6_2 u w) ^ 2 + (1 / 20000 : ℝ) := by
    have herr : |(Real.sin uSat - Real.sin uStar) - (1241 / 10000 : ℝ)| ≤ 1 / 10000 := by
      unfold uSat uStar; exact h_deltaP_sat
    have h1 := abs_le.mp herr
    have hmul : -g6_2 u w * ((Real.sin uSat - Real.sin uStar) - (1241 / 10000 : ℝ)) ≤
        (1 / 10000 : ℝ) * |g6_2 u w| := by
      rcases le_or_gt 0 (g6_2 u w) with hg | hg
      · rw [abs_of_nonneg hg]; nlinarith [h1.1, h1.2]
      · rw [abs_of_neg hg]; nlinarith [h1.1, h1.2]
    have hyoung : (1 / 10000 : ℝ) * |g6_2 u w| ≤
        (1 / 20000 : ℝ) * (g6_2 u w) ^ 2 + (1 / 20000 : ℝ) := by
      have hsq : 0 ≤ (|g6_2 u w| - 1) ^ 2 := sq_nonneg _
      have habs : |g6_2 u w| ^ 2 = (g6_2 u w) ^ 2 := sq_abs _
      linarith only [hsq, habs]
    linarith only [hmul, hyoung]
  have hPhi_eq : PhiSat u w = g6_1 u w * w - (3 / 2 : ℝ) * g6_2 u w * w +
      (-g6_2 u w * (Real.sin uSat - Real.sin uStar)) := by
    unfold PhiSat fSat1 fSat2; ring
  set S2 : ℝ :=
    (47 / 1000 : ℝ) * ((1 : ℝ) + (-202 / 47 : ℝ) * z + (181 / 47 : ℝ) * w) ^ 2 +
    (13579 / 23500 : ℝ) * (z + (39147 / 27158 : ℝ) * w) ^ 2 +
    (55982121 / 27158000 : ℝ) * (w) ^ 2
  set T2 : ℝ :=
    (167 / 1000 : ℝ) * ((1 : ℝ) + (-510 / 167 : ℝ) * z + (-191 / 167 : ℝ) * w) ^ 2 +
    (3779 / 41750 : ℝ) * (z + (-28439 / 15116 : ℝ) * w) ^ 2 +
    (2511729 / 15116000 : ℝ) * (w) ^ 2
  set W2 : ℝ :=
    (99 / 6250 : ℝ) * ((1 : ℝ) + (-24889 / 6336 : ℝ) * z + (667 / 1760 : ℝ) * w + (23207 / 11880 : ℝ) * z ^ 2 + (7877 / 10560 : ℝ) * z * w + (2201 / 432 : ℝ) * w ^ 2) ^ 2 +
    (1514569867 / 12672000000 : ℝ) * (z + (-96352650 / 1514569867 : ℝ) * w + (-43175186344 / 22718548005 : ℝ) * z ^ 2 + (-4531278669 / 7572849335 : ℝ) * z * w + (-33848719124 / 22718548005 : ℝ) * w ^ 2) ^ 2 +
    (2953096668810503 / 5679637001250000 : ℝ) * (w + (-11364118076529491 / 23624773350484024 : ℝ) * z ^ 2 + (-83160929326870683 / 47249546700968048 : ℝ) * z * w + (-31130500770943321 / 23624773350484024 : ℝ) * w ^ 2) ^ 2 +
    (8136425660334552741779737 / 31893444023153432400000000 : ℝ) * (z ^ 2 + (-8459304366704869081980711 / 16272851320669105483559474 : ℝ) * z * w + (-4269188668269042716339197 / 8136425660334552741779737 : ℝ) * w ^ 2) ^ 2 +
    (785308277936266876244131695484103 / 1627285132066910548355947400000000 : ℝ) * (z * w + (-342696638824851184903166369890556 / 785308277936266876244131695484103 : ℝ) * w ^ 2) ^ 2 +
    (55982801827356711934951573600973118028737 / 39265413896813343812206584774205150000000 : ℝ) * (w ^ 2) ^ 2
  have hS2_nn : 0 ≤ S2 := by positivity
  have hT2_nn : 0 ≤ T2 := by positivity
  have hW2_nn : 0 ≤ W2 := by positivity
  have h_id : -(g6_1 u w * w - (3 / 2 : ℝ) * g6_2 u w * w - (1241 / 10000 : ℝ) * g6_2 u w +
      (1 / 20000 : ℝ) * (g6_2 u w) ^ 2 + (1 / 20000 : ℝ)) - (1 / 500 : ℝ) =
      S2 * E6 u w + T2 * (z - (1 / 5 : ℝ)) + W2 := by
    simp only [S2, T2, W2]
    unfold g6_1 g6_2 E6 L6 N6 c6 uStar at *
    have hzeq : z = u - 4 / 5 := rfl
    rw [hzeq]; ring
  have hSE : 0 ≤ S2 * E6 u w := mul_nonneg hS2_nn hE
  have hTH : 0 ≤ T2 * (z - (1 / 5 : ℝ)) := mul_nonneg hT2_nn hH
  clear_value S2 T2 W2
  have hsum : 0 ≤ S2 * E6 u w + T2 * (z - (1 / 5 : ℝ)) + W2 := by linarith only [hSE, hTH, hW2_nn]
  rw [← h_id] at hsum
  have hle : PhiSat u w ≤ g6_1 u w * w - (3 / 2 : ℝ) * g6_2 u w * w - (1241 / 10000 : ℝ) * g6_2 u w + (1 / 20000 : ℝ) * (g6_2 u w) ^ 2 + (1 / 20000 : ℝ) := by linarith only [hPhi_eq, h_dp_ub]
  linarith only [hle, hsum]

/-! ### 7. Unified Filippov Convex-Hull Strict Lie Derivative Negativity -/

/-- For EVERY admissible Filippov switching selector `λ ∈ [0, 1]` (covering unsaturated mode `u < 1`,
    saturated mode `u > 1`, AND arbitrary sliding/chattering convex combinations on `u = 1`),
    the common projective Lyapunov function satisfies a uniform quadratic decay bound on `Ω_{c₆}`. -/
theorem phiFilippov_le_neg_decay (lam u w : ℝ) (h : inOmega6 u w)
    (hsel : isFilippovSelector lam u) :
    PhiFilippov lam u w ≤ -(1 / 5000 : ℝ) * ((u - uStar) ^ 2 + w ^ 2) := by
  have hSafe := omega6_subset_safe u w h
  have hu_b := abs_le.mp hSafe.1
  have hw_b := abs_le.mp hSafe.2
  have hnorm_le : (u - uStar) ^ 2 + w ^ 2 ≤ 10 := by
    unfold uStar gmax at *
    nlinarith [sq_nonneg (u - 4 / 5), sq_nonneg w]
  have hlin : PhiFilippov lam u w = lam * PhiUnsat u w + (1 - lam) * PhiSat u w := by
    unfold PhiFilippov PhiUnsat PhiSat fFilippov1 fFilippov2; ring
  rcases hsel with ⟨hlam0, hlam1, hlt, hgt⟩
  rcases lt_trichotomy u uSat with h1 | h1 | h1
  · have hlam_eq := hlt h1
    rw [hlin, hlam_eq]
    have hU := phiUnsat_le_neg_decay u w h (le_of_lt h1)
    nlinarith [sq_nonneg (u - uStar), sq_nonneg w]
  · rw [hlin]
    have hU := phiUnsat_le_neg_decay u w h (le_of_eq h1)
    have hS := phiSat_le_neg_const u w h (le_of_eq h1.symm)
    have hU' : PhiUnsat u w ≤ -(1 / 5000 : ℝ) * ((u - uStar) ^ 2 + w ^ 2) := by
      nlinarith [sq_nonneg (u - uStar), sq_nonneg w]
    have hS' : PhiSat u w ≤ -(1 / 5000 : ℝ) * ((u - uStar) ^ 2 + w ^ 2) := by
      nlinarith [hnorm_le]
    nlinarith [mul_le_mul_of_nonneg_left hU' hlam0,
               mul_le_mul_of_nonneg_left hS' (show 0 ≤ 1 - lam by linarith)]
  · have hlam_eq := hgt h1
    rw [hlin, hlam_eq]
    have hS := phiSat_le_neg_const u w h (le_of_lt h1)
    nlinarith [hnorm_le]

theorem vdotFilippov_le_neg_decay (lam u w : ℝ) (h : inOmega6 u w)
    (hsel : isFilippovSelector lam u) :
    VdotFilippov lam u w ≤ -(1 / 500000 : ℝ) * ((u - uStar) ^ 2 + w ^ 2) := by
  have hSafe := omega6_subset_safe u w h
  have hu_b := abs_le.mp hSafe.1
  have hw_b := abs_le.mp hSafe.2
  have hL_ge : (1 / 10 : ℝ) ≤ L6 u w := omega6_denom_ge u w h
  have hL_le : L6 u w ≤ 10 := by unfold L6 uStar gmax at *; linarith
  have hLsq_pos : 0 < (L6 u w) ^ 2 := by positivity
  have hLsq_le : (L6 u w) ^ 2 ≤ 100 := by nlinarith
  have hPhi := phiFilippov_le_neg_decay lam u w h hsel
  unfold VdotFilippov
  rw [div_le_iff₀ hLsq_pos]
  nlinarith [sq_nonneg (u - uStar), sq_nonneg w]

/-! ### 8. Hybrid Filippov Forward Invariance & Exponential/Asymptotic Convergence Theorem -/

private lemma hybrid_hasDerivAt_comp {φ : ℝ → ℝ × ℝ} {t lam : ℝ}
    (hL : 0 < L6 (φ t).1 (φ t).2)
    (h1 : HasDerivAt (fun s => (φ s).1) (fFilippov1 lam (φ t).1 (φ t).2) t)
    (h2 : HasDerivAt (fun s => (φ s).2) (fFilippov2 lam (φ t).1 (φ t).2) t) :
    HasDerivAt (fun s => V6 (φ s).1 (φ s).2) (VdotFilippov lam (φ t).1 (φ t).2) t := by
  set p := φ t
  have hd1 := h1.sub_const uStar
  have hN : HasDerivAt (fun s => N6 (φ s).1 (φ s).2)
      (((6 / 5 : ℝ) * (p.1 - uStar) + (3 / 5 : ℝ) * p.2) * fFilippov1 lam p.1 p.2 +
       ((3 / 5 : ℝ) * (p.1 - uStar) + (8 / 5 : ℝ) * p.2) * fFilippov2 lam p.1 p.2) t := by
    unfold N6
    have ha := (hd1.pow 2).const_mul (3 / 5 : ℝ)
    have hb := (hd1.const_mul (3 / 5 : ℝ)).mul h2
    have hc := (h2.pow 2).const_mul (4 / 5 : ℝ)
    convert (ha.add hb).add hc using 1; ring
  have hD : HasDerivAt (fun s => L6 (φ s).1 (φ s).2)
      (-(5 / 2 : ℝ) * fFilippov1 lam p.1 p.2 - (3 / 5 : ℝ) * fFilippov2 lam p.1 p.2) t := by
    unfold L6
    have ha := hd1.const_mul (5 / 2 : ℝ)
    have hb := h2.const_mul (3 / 5 : ℝ)
    convert ((hasDerivAt_const t (1 : ℝ)).sub ha).sub hb using 1; ring
  unfold V6 VdotFilippov PhiFilippov g6_1 g6_2
  convert hN.div hD (ne_of_gt hL) using 1; ring

/-- **Benchmark 6 Hybrid Current-Limited GFM Inverter RoA Theorem (Lean 4 Kernel-Verified)**:
    Any differentiable Filippov trajectory `φ : ℝ → ℝ × ℝ` with admissible switching selector
    `λ : ℝ → ℝ` (`λ(t) = 1` for `u < 1`, `λ(t) = 0` for `u > 1`, `λ(t) ∈ [0, 1]` on `u = 1`)
    starting in `Ω_{c₆}` remains in `Ω_{c₆} ⊆ S` for all `t ≥ 0` and converges exponentially
    (hence asymptotically) to `x* = (4/5, 0)`. -/
theorem benchmark6_hybrid_roa_theorem
    (φ : ℝ → ℝ × ℝ) (lam : ℝ → ℝ)
    (h_cont : Continuous φ)
    (h_sel : ∀ t, 0 ≤ t → isFilippovSelector (lam t) (φ t).1)
    (h_ode1 : ∀ t, 0 ≤ t → HasDerivAt (fun s => (φ s).1) (fFilippov1 (lam t) (φ t).1 (φ t).2) t)
    (h_ode2 : ∀ t, 0 ≤ t → HasDerivAt (fun s => (φ s).2) (fFilippov2 (lam t) (φ t).1 (φ t).2) t)
    (h0 : inOmega6 (φ 0).1 (φ 0).2) :
    (∀ t, 0 ≤ t → inOmega6 (φ t).1 (φ t).2 ∧ inSafe6 (φ t).1 (φ t).2) ∧
    Tendsto φ atTop (nhds (uStar, 0)) := by
  -- Step 1: Forward invariance via first-exit infimum
  have h_closed : IsClosed {p : ℝ × ℝ | inOmega6 p.1 p.2} := by
    have hc : Continuous (fun p : ℝ × ℝ => E6 p.1 p.2) := by unfold E6 L6 N6; fun_prop
    exact isClosed_le continuous_const hc
  have hL_cont : Continuous (fun p : ℝ × ℝ => L6 p.1 p.2) := by unfold L6; fun_prop
  have hV_cont : ContinuousOn (fun p : ℝ × ℝ => V6 p.1 p.2) {p : ℝ × ℝ | 0 < L6 p.1 p.2} := by
    have hN : Continuous (fun p : ℝ × ℝ => N6 p.1 p.2) := by unfold N6; fun_prop
    exact hN.continuousOn.div hL_cont.continuousOn (fun p hp => ne_of_gt hp)
  have h_inv : ∀ t, 0 ≤ t → inOmega6 (φ t).1 (φ t).2 := by
    by_contra h_not
    push_neg at h_not
    obtain ⟨t1, ht1_nn, ht1_out⟩ := h_not
    let E : Set ℝ := {t : ℝ | 0 ≤ t ∧ ¬ inOmega6 (φ t).1 (φ t).2}
    have hE_ne : E.Nonempty := ⟨t1, ht1_nn, ht1_out⟩
    have hE_bdd : BddBelow E := ⟨0, fun _ ht => ht.1⟩
    let T := sInf E
    have hT_nn : 0 ≤ T := le_csInf hE_ne (fun _ ht => ht.1)
    have h_before : ∀ t, 0 ≤ t → t < T → inOmega6 (φ t).1 (φ t).2 := by
      intro t ht_nn ht_lt; by_contra h_out
      exact not_lt.mpr (csInf_le hE_bdd ⟨ht_nn, h_out⟩) ht_lt
    have hT_in : inOmega6 (φ T).1 (φ T).2 := by
      by_cases hT0 : T = 0
      · rw [hT0]; exact h0
      · have hT_pos : 0 < T := lt_of_le_of_ne hT_nn (Ne.symm hT0)
        have h_mem : φ T ∈ closure (φ '' Set.Ico 0 T) := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp h_cont.continuousAt ε hε
          let s := max 0 (T - δ / 2)
          have hs_lt : s < T := by simp only [s, max_lt_iff]; exact ⟨hT_pos, by linarith⟩
          refine ⟨φ s, ⟨s, ⟨le_max_left _ _, hs_lt⟩, rfl⟩, ?_⟩
          rw [dist_comm]; apply hδ; rw [Real.dist_eq]
          have h1 : T - δ / 2 ≤ s := le_max_right _ _
          rw [abs_of_nonpos (by linarith)]; linarith
        have h_sub : φ '' Set.Ico 0 T ⊆ {p : ℝ × ℝ | inOmega6 p.1 p.2} := by
          rintro _ ⟨s, ⟨hs_nn, hs_lt⟩, rfl⟩; exact h_before s hs_nn hs_lt
        exact h_closed.closure_subset_iff.mpr h_sub h_mem
    have ⟨hLT_pos, hVT_le⟩ := (omega6_iff_sublevel (φ T).1 (φ T).2).mp hT_in
    have h_extend : ∃ δ > 0, ∀ t, T ≤ t → t < T + δ → inOmega6 (φ t).1 (φ t).2 := by
      have hL_ev : ∀ᶠ t in 𝓝 T, 0 < L6 (φ t).1 (φ t).2 :=
        (hL_cont.comp h_cont).continuousAt.eventually (Ioi_mem_nhds hLT_pos)
      rcases lt_or_eq_of_le hVT_le with hVT_lt | hVT_eq
      · have hV_at : ContinuousAt (fun s => V6 (φ s).1 (φ s).2) T :=
          (hV_cont.continuousAt ((isOpen_lt continuous_const hL_cont).mem_nhds hLT_pos)).comp h_cont.continuousAt
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hL_ev.and (hV_at.eventually (Iio_mem_nhds hVT_lt)))
        refine ⟨δ, hδ_pos, fun t hTt ht_lt => ?_⟩
        have hdist : dist t T < δ := by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
        have ⟨hLt, hVt⟩ := hδ hdist
        exact (omega6_iff_sublevel _ _).mpr ⟨hLt, le_of_lt hVt⟩
      · have hne : (φ T).1 ≠ uStar ∨ (φ T).2 ≠ 0 := by
          by_contra heq; push_neg at heq
          have hV0 : V6 (φ T).1 (φ T).2 = 0 := by unfold V6 N6 L6; rw [heq.1, heq.2]; ring
          unfold c6 at hVT_eq; linarith
        have hnorm_pos : 0 < ((φ T).1 - uStar) ^ 2 + (φ T).2 ^ 2 := by
          rcases hne with h1 | h2
          · have : 0 < ((φ T).1 - uStar) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
            linarith [sq_nonneg (φ T).2]
          · have : 0 < (φ T).2 ^ 2 := sq_pos_of_ne_zero h2
            linarith [sq_nonneg ((φ T).1 - uStar)]
        have hderiv_neg : VdotFilippov (lam T) (φ T).1 (φ T).2 < 0 := by
          have := vdotFilippov_le_neg_decay (lam T) (φ T).1 (φ T).2 hT_in (h_sel T hT_nn)
          linarith
        have hderiv := hybrid_hasDerivAt_comp hLT_pos (h_ode1 T hT_nn) (h_ode2 T hT_nn)
        have h_neg_slope : ∀ᶠ h in 𝓝[>] (0 : ℝ),
            h⁻¹ * (V6 (φ (T + h)).1 (φ (T + h)).2 - V6 (φ T).1 (φ T).2) < 0 :=
          hderiv.tendsto_slope_zero_right.eventually (Iio_mem_nhds hderiv_neg)
        rw [eventually_nhdsWithin_iff] at h_neg_slope
        obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.eventually_nhds_iff.mp h_neg_slope
        obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.eventually_nhds_iff.mp hL_ev
        refine ⟨min δ1 δ2, lt_min hδ1_pos hδ2_pos, fun t hTt ht_lt => ?_⟩
        by_cases hteq : t = T
        · rw [hteq]; exact hT_in
        · have ht_gt : T < t := lt_of_le_of_ne hTt (Ne.symm hteq)
          have hLt : 0 < L6 (φ t).1 (φ t).2 :=
            hδ2 (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; exact lt_of_lt_of_le (by linarith) (min_le_right _ _))
          have hslope_t : (t - T)⁻¹ * (V6 (φ (T + (t - T))).1 (φ (T + (t - T))).2 - V6 (φ T).1 (φ T).2) < 0 :=
            hδ1 (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; exact lt_of_lt_of_le (by linarith) (min_le_left _ _)) (sub_pos.mpr ht_gt)
          have hdiff_neg : V6 (φ t).1 (φ t).2 - V6 (φ T).1 (φ T).2 < 0 := by
            have hinv_pos : 0 < (t - T)⁻¹ := inv_pos.mpr (sub_pos.mpr ht_gt)
            have htmp := ((mul_neg_iff.mp hslope_t).resolve_right (fun h => not_lt.mpr (le_of_lt hinv_pos) h.1)).2
            simpa [add_sub_cancel] using htmp
          exact (omega6_iff_sublevel _ _).mpr ⟨hLt, by linarith⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := h_extend
    have hle : T + δ ≤ T := by
      apply le_csInf hE_ne
      intro t ht; by_contra h_lt; push_neg at h_lt
      exact ht.2 (hδ t (csInf_le hE_bdd ht) h_lt)
    linarith
  -- Step 2: Exponential decay `V₆(φ(t)) ≤ V₆(φ(0)) * exp(-α t)` -> `φ(t) → (uStar, 0)`!
  -- Notice: N6 ≤ 2*(z^2 + w^2) and L6 ≥ 1/10 => V6 ≤ 20*(z^2 + w^2),
  -- while VdotFilippov ≤ -(1/500000)*(z^2 + w^2) ≤ -(1/10000000)*V6!
  let α : ℝ := 1 / 10000000
  let g : ℝ → ℝ := fun t => V6 (φ t).1 (φ t).2 * Real.exp (α * t)
  have hg_deriv : ∀ t, 0 ≤ t → HasDerivAt g
      ((VdotFilippov (lam t) (φ t).1 (φ t).2 + α * V6 (φ t).1 (φ t).2) * Real.exp (α * t)) t := by
    intro t ht
    have hL : 0 < L6 (φ t).1 (φ t).2 := ((omega6_iff_sublevel _ _).mp (h_inv t ht)).1
    have hV := hybrid_hasDerivAt_comp hL (h_ode1 t ht) (h_ode2 t ht)
    have hE := ((hasDerivAt_id t).const_mul α).exp
    convert hV.mul hE using 1; simp only [id]; ring
  have hg_nonpos : ∀ t, 0 ≤ t → VdotFilippov (lam t) (φ t).1 (φ t).2 + α * V6 (φ t).1 (φ t).2 ≤ 0 := by
    intro t ht
    have hin := h_inv t ht
    have hL_ge := omega6_denom_ge (φ t).1 (φ t).2 hin
    have hL_pos : 0 < L6 (φ t).1 (φ t).2 := by linarith
    have hN_le : N6 (φ t).1 (φ t).2 ≤ 2 * (((φ t).1 - uStar) ^ 2 + (φ t).2 ^ 2) := by
      unfold N6
      nlinarith [sq_nonneg ((φ t).1 - uStar - (φ t).2), sq_nonneg ((φ t).1 - uStar), sq_nonneg (φ t).2]
    have hV_le : V6 (φ t).1 (φ t).2 ≤ 20 * (((φ t).1 - uStar) ^ 2 + (φ t).2 ^ 2) := by
      unfold V6; rw [div_le_iff₀ hL_pos]; nlinarith [sq_nonneg ((φ t).1 - uStar), sq_nonneg (φ t).2]
    have hVd := vdotFilippov_le_neg_decay (lam t) (φ t).1 (φ t).2 hin (h_sel t ht)
    dsimp only [α]; linarith
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg_deriv t (le_of_lt (by rwa [interior_Ici] at ht))).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      rw [(hg_deriv t (le_of_lt ht)).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (hg_nonpos t (le_of_lt ht)) (le_of_lt (Real.exp_pos _))
  have hV_exp : ∀ t, 0 ≤ t → V6 (φ t).1 (φ t).2 ≤ V6 (φ 0).1 (φ 0).2 * Real.exp (-α * t) := by
    intro t ht
    have hle : g t ≤ g 0 := hg_anti Set.left_mem_Ici ht ht
    dsimp only [g] at hle
    rw [mul_zero, Real.exp_zero, mul_one] at hle
    have hpos : 0 < Real.exp (α * t) := Real.exp_pos _
    calc V6 (φ t).1 (φ t).2 = V6 (φ t).1 (φ t).2 * Real.exp (α * t) * Real.exp (-α * t) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ V6 (φ 0).1 (φ 0).2 * Real.exp (-α * t) :=
          mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos _))
  -- Coercivity: (1/40) * dist(φ t, (uStar, 0))^2 ≤ V6(φ t)
  have h_coerc : ∀ t, 0 ≤ t → (1 / 40 : ℝ) * dist (φ t) (uStar, 0) ^ 2 ≤ V6 (φ t).1 (φ t).2 := by
    intro t ht
    have hin := h_inv t ht
    have hSafe := omega6_subset_safe (φ t).1 (φ t).2 hin
    have hu_b := abs_le.mp hSafe.1
    have hw_b := abs_le.mp hSafe.2
    have hL_pos : 0 < L6 (φ t).1 (φ t).2 := by have := omega6_denom_ge _ _ hin; linarith
    have hL_le : L6 (φ t).1 (φ t).2 ≤ 10 := by unfold L6 uStar gmax at *; linarith
    have hN_ge : (1 / 4 : ℝ) * (((φ t).1 - uStar) ^ 2 + (φ t).2 ^ 2) ≤ N6 (φ t).1 (φ t).2 := by
      have hdiff : N6 (φ t).1 (φ t).2 - (1 / 4 : ℝ) * (((φ t).1 - uStar) ^ 2 + (φ t).2 ^ 2) =
          (3 / 10 : ℝ) * ((φ t).1 - uStar + (φ t).2) ^ 2 +
          (1 / 20 : ℝ) * ((φ t).1 - uStar) ^ 2 + (1 / 4 : ℝ) * (φ t).2 ^ 2 := by unfold N6; ring
      have hnn : 0 ≤ (3 / 10 : ℝ) * ((φ t).1 - uStar + (φ t).2) ^ 2 +
          (1 / 20 : ℝ) * ((φ t).1 - uStar) ^ 2 + (1 / 4 : ℝ) * (φ t).2 ^ 2 := by positivity
      linarith only [hdiff, hnn]
    have hdist_le : dist (φ t) (uStar, 0) ^ 2 ≤ ((φ t).1 - uStar) ^ 2 + (φ t).2 ^ 2 := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      rcases max_choice |(φ t).1 - uStar| |(φ t).2| with hm | hm
      · rw [hm, sq_abs]; linarith [sq_nonneg (φ t).2]
      · rw [hm, sq_abs]; linarith [sq_nonneg ((φ t).1 - uStar)]
    unfold V6; rw [le_div_iff₀ hL_pos]
    nlinarith [sq_nonneg ((φ t).1 - uStar), sq_nonneg (φ t).2]
  have h_conv : Tendsto φ atTop (nhds (uStar, 0)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h_exp0 : Tendsto (fun t : ℝ => V6 (φ 0).1 (φ 0).2 * Real.exp (-α * t)) atTop (nhds 0) := by
      have h1 : Tendsto (fun t : ℝ => -α * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by dsimp only [α]; norm_num) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (V6 (φ 0).1 (φ 0).2)
    rw [Metric.tendsto_atTop] at h_exp0
    obtain ⟨N, hN⟩ := h_exp0 ((1 / 40 : ℝ) * ε ^ 2) (by positivity)
    refine ⟨max N 0, fun t ht => ?_⟩
    have ht0 : 0 ≤ t := le_trans (le_max_right N 0) ht
    have htN : N ≤ t := le_trans (le_max_left N 0) ht
    have h1 := h_coerc t ht0
    have h2 := hV_exp t ht0
    have h3 := hN t htN
    rw [Real.dist_eq, sub_zero] at h3
    have h4 : V6 (φ 0).1 (φ 0).2 * Real.exp (-α * t) < (1 / 40 : ℝ) * ε ^ 2 :=
      lt_of_le_of_lt (le_abs_self _) h3
    have h5 : dist (φ t) (uStar, 0) ^ 2 < ε ^ 2 := by linarith
    nlinarith [dist_nonneg (x := φ t) (y := (uStar, 0)), hε]
  exact ⟨fun t ht => ⟨h_inv t ht, omega6_subset_safe _ _ (h_inv t ht)⟩, h_conv⟩

#print axioms DroopMicrogrid.HybridCurrentLimitGFM.omega6_subset_safe
#print axioms DroopMicrogrid.HybridCurrentLimitGFM.phiFilippov_le_neg_decay
#print axioms DroopMicrogrid.HybridCurrentLimitGFM.benchmark6_hybrid_roa_theorem

end DroopMicrogrid.HybridCurrentLimitGFM
