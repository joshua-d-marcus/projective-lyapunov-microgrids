import Mathlib.Data.Complex.Exponential
import Mathlib.Data.Real.Pi.Bounds
import ClearingTime

/-!
# One inverter with a current limiter on a grid

Per unit. The inverter holds a voltage of size 1 at angle `δ`. The grid voltage has size `V` and
angle 0. Between them lies the grid impedance `R + j X`, plus whatever the current limiter adds.

A `Limiter` is any rule that adds a resistance and a reactance, neither negative, such that the
current equals `Imax` whenever it would otherwise be larger, and that adds nothing when it would
not. Added resistance, added reactance and mixtures of the two are all covered.
`Limiter.Survives` is the statement an engineer reads: every balanced sag that leaves at most `sag`
of the voltage and lasts at most `Tmax` seconds is survived.
-/

namespace DroopMicrogrid.ClearingTime

open Set Filter Topology Complex

/-- Squared size of the voltage across the impedance. -/
noncomputable def drop2 (V δ : ℝ) : ℝ := 1 + V ^ 2 - 2 * V * Real.cos δ

/-- A current limiter, given by the total series resistance `r` and reactance `x` it produces at
each grid voltage and angle. -/
structure Limiter (R X Imax : ℝ) where
  r : ℝ → ℝ → ℝ
  x : ℝ → ℝ → ℝ
  r_ge : ∀ V δ, R ≤ r V δ
  x_ge : ∀ V δ, X ≤ x V δ
  idle : ∀ V δ, drop2 V δ ≤ Imax ^ 2 * (R ^ 2 + X ^ 2) → r V δ = R ∧ x V δ = X
  acts : ∀ V δ, Imax ^ 2 * (R ^ 2 + X ^ 2) < drop2 V δ →
    drop2 V δ = Imax ^ 2 * (r V δ ^ 2 + x V δ ^ 2)
  cont_r : Continuous (r 1)
  cont_x : Continuous (x 1)

/-- `δ0` is the first angle, counted from zero, at which the power reaches the setpoint. -/
structure IsOperatingAngle (P : ℝ → ℝ) (Pset δ0 : ℝ) : Prop where
  pos : 0 < δ0
  power_eq : P δ0 = Pset
  first : ∀ x ∈ Ico 0 δ0, P x < Pset

/-- A continuous power curve that starts at zero and reaches the setpoint has an operating angle. -/
lemma exists_isOperatingAngle {P : ℝ → ℝ} {Pset d0 : ℝ} (hPc : Continuous P) (h00 : P 0 = 0)
    (hPs : 0 < Pset) (hd0 : 0 ≤ d0) (hreach : Pset ≤ P d0) : ∃ δ0, IsOperatingAngle P Pset δ0 := by
  have hsurj : ∀ b, 0 ≤ b → Pset ≤ P b → ∃ y ∈ Icc 0 b, P y = Pset :=
    fun b hb hPb => intermediate_value_Icc hb hPc.continuousOn ⟨by rw [h00]; exact hPs.le, hPb⟩
  have hSc : IsCompact (Icc 0 d0 ∩ {y | P y = Pset}) :=
    isCompact_Icc.inter_right (isClosed_eq hPc continuous_const)
  have hSne : (Icc 0 d0 ∩ {y | P y = Pset}).Nonempty := by
    obtain ⟨y, hy, hy2⟩ := hsurj d0 hd0 hreach
    exact ⟨y, hy, hy2⟩
  have hmem := hSc.sInf_mem hSne
  refine ⟨sInf (Icc 0 d0 ∩ {y | P y = Pset}), ⟨lt_of_le_of_ne hmem.1.1 ?_, hmem.2, ?_⟩⟩
  · intro h0
    have := hmem.2
    rw [mem_setOf_eq, ← h0, h00] at this
    linarith
  · intro y hy
    by_contra hge
    push_neg at hge
    obtain ⟨z, hz, hz2⟩ := hsurj y hy.1 hge
    have : sInf (Icc 0 d0 ∩ {y | P y = Pset}) ≤ z := csInf_le hSc.bddBelow
      ⟨⟨hz.1, (hz.2.trans hy.2.le).trans hmem.1.2⟩, hz2⟩
    linarith [hz.2, hy.2]

/-- The area under the setpoint between `-3` and the operating angle is at least the area above it
between the operating angle and `du`. Here `hi` bounds the power from above everywhere, and `lo`
bounds it at negative angles. -/
lemma area_right_le_left {P : ℝ → ℝ} {Pset P1 δ0 du lo hi : ℝ} (hPc : Continuous P)
    (hop : IsOperatingAngle P Pset δ0) (hP1 : P1 ≤ Pset) (hdu : δ0 ≤ du)
    (hhi : ∀ y, P y ≤ hi) (hlo : ∀ y ∈ Icc (-3) 0, P y ≤ lo)
    (hleft : (hi - P1) * du ≤ 3 * (P1 - lo)) :
    ∫ y in δ0..du, (P y - Pset) ≤ ∫ y in (-3)..δ0, (Pset - P y) := by
  have hfc : Continuous fun y => P y - Pset := hPc.sub continuous_const
  have hfc' : Continuous fun y => Pset - P y := continuous_const.sub hPc
  have h1 : ∫ y in δ0..du, (P y - Pset) ≤ (hi - P1) * du := by
    have h2 : ∫ y in δ0..du, (P y - Pset) ≤ ∫ _ in δ0..du, (hi - P1) :=
      intervalIntegral.integral_mono_on hdu (hfc.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun y _ => by linarith [hhi y])
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    have h3 : 0 ≤ hi - P1 := by
      have := hhi δ0; rw [hop.power_eq] at this; linarith
    nlinarith [mul_nonneg h3 hop.pos.le]
  have h4 : 3 * (P1 - lo) ≤ ∫ y in (-3)..0, (Pset - P y) := by
    have h5 : ∫ _ in (-3 : ℝ)..0, (P1 - lo) ≤ ∫ y in (-3)..0, (Pset - P y) :=
      intervalIntegral.integral_mono_on (by norm_num) (continuous_const.intervalIntegrable _ _)
        (hfc'.intervalIntegrable _ _) (fun y hy => by linarith [hlo y hy])
    rw [intervalIntegral.integral_const, smul_eq_mul] at h5
    linarith
  have h6 : 0 ≤ ∫ y in (0 : ℝ)..δ0, (Pset - P y) :=
    intervalIntegral.integral_nonneg hop.pos.le fun y hy => by
      rcases eq_or_lt_of_le hy.2 with h | h
      · rw [h, hop.power_eq, sub_self]
      · linarith [hop.first y ⟨hy.1, h⟩]
  have h7 := intervalIntegral.integral_add_adjacent_intervals
    (hfc'.intervalIntegrable (μ := MeasureTheory.volume) (-3) 0) (hfc'.intervalIntegrable 0 δ0)
  linarith

namespace Limiter

variable {R X Imax : ℝ}

/-- Current through the impedance. -/
noncomputable def current (L : Limiter R X Imax) (V δ : ℝ) : ℂ :=
  (Complex.exp (δ * I) - V) / (L.r V δ + L.x V δ * I)

/-- Active power at the inverter terminal, on the inverter side of the grid impedance `R + j X`. -/
noncomputable def power (L : Limiter R X Imax) (V δ : ℝ) : ℝ :=
  ((V + L.current V δ * (R + X * I)) * (starRingEnd ℂ) (L.current V δ)).re

/-- Every balanced sag that leaves a voltage between 0 and `sag`, varying in any way, and lasts at
most `Tmax` seconds is survived: the angle never leaves `(-π, π/2)`, returns to the operating angle,
and the rate returns to zero. -/
def Survives (L : Limiter R X Imax) (τ mp Pset sag Tmax : ℝ) : Prop :=
  (∃ δ0, IsOperatingAngle (L.power 1) Pset δ0) ∧
  ∀ δ0, IsOperatingAngle (L.power 1) Pset δ0 → ∀ (T : ℝ) (V δ ω : ℝ → ℝ), 0 ≤ T → T ≤ Tmax →
    (∀ t, 0 ≤ V t ∧ V t ≤ sag) →
    FaultRide τ mp Pset (fun t y => L.power (V t) y) (L.power 1) T δ ω → δ 0 = δ0 →
    (∀ t, 0 ≤ t → -Real.pi < δ t ∧ δ t < Real.pi / 2) ∧
      Tendsto δ atTop (𝓝 δ0) ∧ Tendsto ω atTop (𝓝 0)

/-! ## The circuit in real numbers -/

lemma power_split (L : Limiter R X Imax) (V δ : ℝ) :
    L.power V δ = V * (L.current V δ).re + R * normSq (L.current V δ) := by
  simp only [power, normSq_apply, mul_re, add_re, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    conj_re, conj_im]
  ring

lemma z2_pos (L : Limiter R X Imax) (hX : 0 < X) (V δ : ℝ) :
    0 < L.r V δ ^ 2 + L.x V δ ^ 2 := by
  have h : 0 < L.x V δ := hX.trans_le (L.x_ge V δ)
  positivity

lemma current_re (L : Limiter R X Imax) (V δ : ℝ) :
    (L.current V δ).re =
      ((Real.cos δ - V) * L.r V δ + Real.sin δ * L.x V δ) / (L.r V δ ^ 2 + L.x V δ ^ 2) := by
  have h1 : normSq ((L.r V δ : ℂ) + L.x V δ * I) = L.r V δ ^ 2 + L.x V δ ^ 2 := by
    rw [normSq_add_mul_I]
  rw [current, div_re, h1]
  simp only [sub_re, sub_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, ofReal_re, ofReal_im, add_re,
    add_im, mul_re, mul_im, I_re, I_im]
  ring

lemma current_normSq (L : Limiter R X Imax) (V δ : ℝ) :
    normSq (L.current V δ) = drop2 V δ / (L.r V δ ^ 2 + L.x V δ ^ 2) := by
  have h1 : normSq ((L.r V δ : ℂ) + L.x V δ * I) = L.r V δ ^ 2 + L.x V δ ^ 2 := by
    rw [normSq_add_mul_I]
  rw [current, normSq_div, h1]
  congr 1
  simp only [normSq_apply, sub_re, sub_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, ofReal_re,
    ofReal_im, drop2]
  linear_combination Real.sin_sq_add_cos_sq δ

/-- The limiter keeps the current at or below its limit. -/
theorem current_le (L : Limiter R X Imax) (hX : 0 < X) (V δ : ℝ) :
    normSq (L.current V δ) ≤ Imax ^ 2 := by
  have hz := L.z2_pos hX V δ
  rw [current_normSq, div_le_iff₀ hz]
  rcases le_or_lt (drop2 V δ) (Imax ^ 2 * (R ^ 2 + X ^ 2)) with h | h
  · obtain ⟨h1, h2⟩ := L.idle V δ h
    rwa [h1, h2]
  · exact (L.acts V δ h).le

lemma current_re_le (L : Limiter R X Imax) (hX : 0 < X) (hI : 0 < Imax) (V δ : ℝ) :
    (L.current V δ).re ≤ Imax := by
  have h1 := L.current_le hX V δ
  rw [normSq_apply] at h1
  nlinarith [mul_self_nonneg (L.current V δ).im]

lemma power_le (L : Limiter R X Imax) (hR : 0 ≤ R) (hX : 0 < X) (hI : 0 < Imax) {V : ℝ} (hV : 0 ≤ V)
    (δ : ℝ) : L.power V δ ≤ V * Imax + R * Imax ^ 2 := by
  rw [power_split]
  exact add_le_add (mul_le_mul_of_nonneg_left (L.current_re_le hX hI V δ) hV)
    (mul_le_mul_of_nonneg_left (L.current_le hX V δ) hR)

/-- During a sag the inverter still delivers power, as long as the voltage left is below `cos δ`. -/
lemma power_nonneg (L : Limiter R X Imax) (hR : 0 ≤ R) (hX : 0 < X) {V δ : ℝ} (hV : 0 ≤ V)
    (hδ : δ ∈ Icc 0 Real.pi) (hc : V ≤ Real.cos δ) : 0 ≤ L.power V δ := by
  rw [power_split, current_re]
  have h1 := Real.sin_nonneg_of_nonneg_of_le_pi hδ.1 hδ.2
  have h2 := L.r_ge V δ
  have h3 := L.x_ge V δ
  have h4 : 0 ≤ (Real.cos δ - V) * L.r V δ := mul_nonneg (by linarith) (by linarith)
  have h5 : 0 ≤ Real.sin δ * L.x V δ := mul_nonneg h1 (by linarith)
  exact add_nonneg (mul_nonneg hV (div_nonneg (by linarith) (L.z2_pos hX V δ).le))
    (mul_nonneg hR (normSq_nonneg _))

/-- Behind the grid voltage the inverter delivers at most the resistive loss. -/
lemma power_le_of_nonpos (L : Limiter R X Imax) (hR : 0 ≤ R) (hX : 0 < X) {δ : ℝ}
    (hδ : δ ∈ Icc (-Real.pi) 0) : L.power 1 δ ≤ R * Imax ^ 2 := by
  rw [power_split, current_re]
  have h1 := Real.sin_nonpos_of_nonnpos_of_neg_pi_le hδ.2 hδ.1
  have h2 := L.r_ge 1 δ
  have h3 := L.x_ge 1 δ
  have h4 : (Real.cos δ - 1) * L.r 1 δ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.cos_le_one δ]) (by linarith)
  have h5 : Real.sin δ * L.x 1 δ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 (by linarith)
  have h6 := div_nonpos_of_nonpos_of_nonneg (add_nonpos h4 h5) (L.z2_pos hX 1 δ).le
  have h7 := mul_le_mul_of_nonneg_left (L.current_le hX 1 δ) hR
  linarith

lemma power_continuous (L : Limiter R X Imax) (hX : 0 < X) : Continuous (L.power 1) := by
  have h : L.power 1 = fun δ => 1 * (((Real.cos δ - 1) * L.r 1 δ + Real.sin δ * L.x 1 δ) /
      (L.r 1 δ ^ 2 + L.x 1 δ ^ 2)) + R * (drop2 1 δ / (L.r 1 δ ^ 2 + L.x 1 δ ^ 2)) := by
    funext δ; rw [power_split, current_re, current_normSq]
  have hr := L.cont_r
  have hx := L.cont_x
  have hz : ∀ δ, L.r 1 δ ^ 2 + L.x 1 δ ^ 2 ≠ 0 := fun δ => (L.z2_pos hX 1 δ).ne'
  have hd : Continuous (drop2 1) := by unfold drop2; fun_prop
  rw [h]
  exact (continuous_const.mul (((Real.continuous_cos.sub continuous_const).mul hr |>.add
    (Real.continuous_sin.mul hx)).div ((hr.pow 2).add (hx.pow 2)) hz)).add
    (continuous_const.mul (hd.div ((hr.pow 2).add (hx.pow 2)) hz))

/-! ## The power after the fault -/

lemma drop2_one (δ : ℝ) : drop2 1 δ = 2 * (1 - Real.cos δ) := by unfold drop2; ring

lemma drop2_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    drop2 1 a ≤ drop2 1 b := by
  rw [drop2_one, drop2_one]
  linarith [Real.cos_le_cos_of_nonneg_of_le_pi ha hb hab]

/-- Power while the limiter is idle. -/
lemma power_idle (L : Limiter R X Imax) {δ : ℝ}
    (h : drop2 1 δ ≤ Imax ^ 2 * (R ^ 2 + X ^ 2)) :
    L.power 1 δ = (X * Real.sin δ + R * (1 - Real.cos δ)) / (R ^ 2 + X ^ 2) := by
  obtain ⟨h1, h2⟩ := L.idle 1 δ h
  rw [power_split, current_re, current_normSq, h1, h2, drop2_one]
  ring

/-- The power rises with the angle while the limiter is idle. -/
lemma idle_strictMono (hR : 0 ≤ R) (hX : 0 < X) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ Real.pi / 2) :
    X * Real.sin a + R * (1 - Real.cos a) < X * Real.sin b + R * (1 - Real.cos b) := by
  have hpi := Real.pi_pos
  have h1 := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hb hab
  have h2 := Real.cos_le_cos_of_nonneg_of_le_pi ha (by linarith) hab.le
  have h3 := mul_lt_mul_of_pos_left h1 hX
  have h4 := mul_le_mul_of_nonneg_left (sub_le_sub_left h2 1) hR
  linarith

/-- Power where the limiter is idle, from below, at any angle from `g` to a quarter turn and for any
impedance up to `Rb + j Xb`. -/
lemma le_power_of_idle (L : Limiter R X Imax) {Ra Rb Xb g δ : ℝ} (hRa : 0 ≤ Ra) (hR1 : Ra ≤ R)
    (hR2 : R ≤ Rb) (hX : 0 < X) (hX2 : X ≤ Xb) (hRX : R ≤ X) (hg : 0 ≤ g) (hgδ : g ≤ δ)
    (hδ : δ ≤ Real.pi / 2) (h : drop2 1 δ ≤ Imax ^ 2 * (R ^ 2 + X ^ 2)) :
    (Xb * Real.sin g + Ra * (1 - Real.cos g)) / (Rb ^ 2 + Xb ^ 2) ≤ L.power 1 δ := by
  have hpi := Real.pi_pos
  rw [L.power_idle h]
  have hs0 : 0 ≤ Real.sin g := Real.sin_nonneg_of_nonneg_of_le_pi hg (by linarith)
  have hs : Real.sin g ≤ Real.sin δ := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hδ hgδ
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi hg (by linarith) hgδ
  have hc1 := Real.cos_le_one g
  have hR0 : 0 ≤ R := hRa.trans hR1
  have hXb : 0 < Xb := hX.trans_le hX2
  have h1 : X * Real.sin g + Ra * (1 - Real.cos g) ≤ X * Real.sin δ + R * (1 - Real.cos δ) :=
    add_le_add (mul_le_mul_of_nonneg_left hs hX.le)
      (mul_le_mul hR1 (by linarith) (by linarith) hR0)
  have hRR : R ^ 2 ≤ Rb ^ 2 := pow_le_pow_left₀ hR0 hR2 2
  have hXX : X ^ 2 ≤ Xb ^ 2 := pow_le_pow_left₀ hX.le hX2 2
  have h2 : Xb * (R ^ 2 + X ^ 2) ≤ X * (Rb ^ 2 + Xb ^ 2) := by
    have h3 : R ^ 2 ≤ X * Xb := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hX2) (sub_nonneg.mpr h3),
      mul_le_mul_of_nonneg_left hRR hX.le]
  refine le_trans ?_ (div_le_div_of_nonneg_right h1 (by positivity))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 := mul_le_mul_of_nonneg_left h2 hs0
  have h5 := mul_le_mul_of_nonneg_left (add_le_add hRR hXX)
    (mul_nonneg hRa (sub_nonneg.mpr hc1))
  nlinarith

/-- `sin δ / (1 - cos δ)`, which is `cot (δ/2)`, falls as the angle grows. -/
lemma cot_half_lt {δ g : ℝ} (h0 : 0 < δ) (hδg : δ < g) (hg : g ≤ Real.pi) :
    Real.sin g / (1 - Real.cos g) < Real.sin δ / (1 - Real.cos δ) := by
  have hc : ∀ y, 0 < y → y ≤ Real.pi → 0 < 1 - Real.cos y := by
    intro y hy hy2
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hy2 hy
    rw [Real.cos_zero] at this
    linarith
  have h1 := hc δ h0 (by linarith)
  have h2 := hc g (by linarith) hg
  rw [div_lt_div_iff₀ h2 h1]
  have h3 : Real.sin g = Real.sin (g - δ) * Real.cos δ + Real.cos (g - δ) * Real.sin δ := by
    rw [← Real.sin_add]; congr 1; ring
  have h4 : Real.sin (g - δ) = Real.sin g * Real.cos δ - Real.cos g * Real.sin δ := Real.sin_sub _ _
  have h5 : 0 < Real.sin (g - δ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h6 : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi h0.le (by linarith)
  have h7 := mul_pos h5 h1
  have h8 := mul_nonneg h6 (sub_nonneg.mpr (Real.cos_le_one (g - δ)))
  nlinarith

/-- Power where the limiter acts, from below. `q` bounds the series resistance. -/
lemma acts_core (L : Limiter R X Imax) {Ra Xa I1 q κ g δ : ℝ} (hRa : 0 ≤ Ra) (hR1 : Ra ≤ R)
    (hXa : 0 < Xa) (hX1 : Xa ≤ X) (hI1 : 0 < I1) (hI : I1 ≤ Imax) (hq : 0 ≤ q)
    (hq2 : drop2 1 g / I1 ^ 2 - Xa ^ 2 ≤ q ^ 2) (hδ0 : 0 < δ) (hδg : δ ≤ g) (hg : g ≤ Real.pi)
    (h : Imax ^ 2 * (R ^ 2 + X ^ 2) < drop2 1 δ) (hκ : κ ≤ Real.sin δ / (1 - Real.cos δ))
    (hB : 0 ≤ Ra - q / 2 + Xa / 2 * κ) :
    I1 ^ 2 * (Ra - q / 2 + Xa / 2 * κ) ≤ L.power 1 δ := by
  have hX : 0 < X := hXa.trans_le hX1
  have hIm : 0 < Imax := hI1.trans_le hI
  have hz := L.z2_pos hX 1 δ
  have hact := L.acts 1 δ h
  have hr0 : 0 ≤ L.r 1 δ := (hRa.trans hR1).trans (L.r_ge 1 δ)
  have hx0 : Xa ≤ L.x 1 δ := hX1.trans (L.x_ge 1 δ)
  have hc : 0 < 1 - Real.cos δ := by
    have h1 : 0 < drop2 1 δ := by rw [hact]; positivity
    rw [drop2_one] at h1; linarith
  have hs : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ0.le (hδg.trans hg)
  have hII : I1 ^ 2 ≤ Imax ^ 2 := pow_le_pow_left₀ hI1.le hI 2
  -- the series resistance is at most `q`
  have hrq : L.r 1 δ ≤ q := by
    have h1 : L.r 1 δ ^ 2 + L.x 1 δ ^ 2 = drop2 1 δ / Imax ^ 2 := by
      rw [eq_div_iff (by positivity)]; linarith
    have h2 : drop2 1 δ / Imax ^ 2 ≤ drop2 1 g / I1 ^ 2 := by
      have h3 := drop2_mono hδ0.le hδg hg
      have h4 : 0 ≤ drop2 1 δ := by rw [hact]; positivity
      exact div_le_div₀ (h4.trans h3) h3 (by positivity) hII
    have h3 : Xa ^ 2 ≤ L.x 1 δ ^ 2 := pow_le_pow_left₀ hXa.le hx0 2
    exact le_of_sq_le_sq (by linarith) hq
  -- the power in terms of the limit
  have hP : L.power 1 δ = Imax ^ 2 *
      (R - L.r 1 δ / 2 + L.x 1 δ / 2 * (Real.sin δ / (1 - Real.cos δ))) := by
    rw [power_split, current_re, current_normSq]
    have h1 : L.r 1 δ ^ 2 + L.x 1 δ ^ 2 = 2 * (1 - Real.cos δ) / Imax ^ 2 := by
      rw [eq_div_iff (by positivity), ← drop2_one]; linarith
    rw [h1, drop2_one]
    field_simp
    ring
  rw [hP]
  have h5 : Xa / 2 * κ ≤ L.x 1 δ / 2 * (Real.sin δ / (1 - Real.cos δ)) :=
    calc Xa / 2 * κ ≤ Xa / 2 * (Real.sin δ / (1 - Real.cos δ)) :=
          mul_le_mul_of_nonneg_left hκ (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hs hc.le)
  exact mul_le_mul hII (by linarith) hB (by positivity)

lemma le_power_of_acts (L : Limiter R X Imax) {Ra Xa I1 q g δ : ℝ} (hRa : 0 ≤ Ra) (hR1 : Ra ≤ R)
    (hXa : 0 < Xa) (hX1 : Xa ≤ X) (hI1 : 0 < I1) (hI : I1 ≤ Imax) (hq : 0 ≤ q)
    (hq2 : drop2 1 g / I1 ^ 2 - Xa ^ 2 ≤ q ^ 2) (hδ0 : 0 < δ) (hδg : δ ≤ g) (hg : g ≤ Real.pi)
    (h : Imax ^ 2 * (R ^ 2 + X ^ 2) < drop2 1 δ)
    (hB : 0 ≤ Ra - q / 2 + Xa / 2 * (Real.sin g / (1 - Real.cos g))) :
    I1 ^ 2 * (Ra - q / 2 + Xa / 2 * (Real.sin g / (1 - Real.cos g))) ≤ L.power 1 δ := by
  refine L.acts_core hRa hR1 hXa hX1 hI1 hI hq hq2 hδ0 hδg hg h ?_ hB
  rcases eq_or_lt_of_le hδg with h1 | h1
  · rw [h1]
  · exact (cot_half_lt hδ0 h1 hg).le

lemma lt_power_of_acts (L : Limiter R X Imax) {Ra Xa I1 q g δ : ℝ} (hRa : 0 ≤ Ra) (hR1 : Ra ≤ R)
    (hXa : 0 < Xa) (hX1 : Xa ≤ X) (hI1 : 0 < I1) (hI : I1 ≤ Imax) (hq : 0 ≤ q)
    (hq2 : drop2 1 g / I1 ^ 2 - Xa ^ 2 ≤ q ^ 2) (hδ0 : 0 < δ) (hδg : δ < g) (hg : g ≤ Real.pi)
    (h : Imax ^ 2 * (R ^ 2 + X ^ 2) < drop2 1 δ)
    (hB : 0 ≤ Ra - q / 2 + Xa / 2 * (Real.sin g / (1 - Real.cos g))) :
    I1 ^ 2 * (Ra - q / 2 + Xa / 2 * (Real.sin g / (1 - Real.cos g))) < L.power 1 δ := by
  have h1 := mul_lt_mul_of_pos_left (cot_half_lt hδ0 hδg hg) (show 0 < Xa / 2 by linarith)
  refine lt_of_lt_of_le ?_ (L.acts_core hRa hR1 hXa hX1 hI1 hI hq hq2 hδ0 hδg.le hg h le_rfl
    (by linarith))
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

/-! ## From bounds to survival -/

set_option maxHeartbeats 1000000 in
/-- The bounds that the certificate supplies for one plant value. All plant values lie in ranges
`[Ra, Rb]`, `[Xa, Xb]`, `[I1, I2]`, `[P1, P2]`. -/
theorem survives_of_bounds (L : Limiter R X Imax)
    {τ mp Pset sag Tmax Ra Rb Xa Xb I1 I2 P1 P2 d0 du q dc uc area : ℝ}
    (hτ : 0 < τ) (hmp : 0 < mp) (hRa : 0 ≤ Ra) (hR1 : Ra ≤ R) (hR2 : R ≤ Rb)
    (hXa : 0 < Xa) (hX1 : Xa ≤ X) (hX2 : X ≤ Xb) (hRX : R ≤ X)
    (hI1 : 0 < I1) (hI : I1 ≤ Imax) (hI2 : Imax ≤ I2) (hP0 : 0 < P1) (hP1 : P1 ≤ Pset)
    (hP2 : Pset ≤ P2) (hd0 : 0 < d0) (hd0c : d0 ≤ dc) (hdcu : dc < du) (hdu : du ≤ 3 / 2)
    (hidle : P2 ≤ (Xb * Real.sin d0 + Ra * (1 - Real.cos d0)) / (Rb ^ 2 + Xb ^ 2))
    (hq : 0 ≤ q) (hq2 : drop2 1 du / I1 ^ 2 - Xa ^ 2 ≤ q ^ 2)
    (hacts : P2 ≤ I1 ^ 2 * (Ra - q / 2 + Xa / 2 * (Real.sin du / (1 - Real.cos du))))
    (hloss : Rb * I2 ^ 2 < P1) (hleft : (I2 + Rb * I2 ^ 2 - P1) * du ≤ 3 * (P1 - Rb * I2 ^ 2))
    (hsag : sag ≤ Real.cos du) (hsagP : sag * I2 + Rb * I2 ^ 2 ≤ P1)
    (hdc : d0 + mp * Pset * (Tmax - τ * (1 - Real.exp (-Tmax / τ))) ≤ dc)
    (huc : τ * (mp * Pset) * (1 - Real.exp (-Tmax / τ)) ≤ uc)
    (harea : area ≤ ∫ x in dc..du, (L.power 1 x - Pset))
    (hcrit : uc ^ 2 < (du - dc) ^ 2 + 2 * τ * mp * area) :
    L.Survives τ mp Pset sag Tmax := by
  have hpi := Real.pi_gt_three
  have hR : 0 ≤ R := hRa.trans hR1
  have hX : 0 < X := hXa.trans_le hX1
  have hIm : 0 < Imax := hI1.trans_le hI
  have hPs : 0 < Pset := hP0.trans_le hP1
  have hPc := L.power_continuous hX
  have hlossI : R * Imax ^ 2 ≤ Rb * I2 ^ 2 :=
    mul_le_mul hR2 (pow_le_pow_left₀ hIm.le hI2 2) (by positivity) (hR.trans hR2)
  have hB : 0 ≤ Ra - q / 2 + Xa / 2 * (Real.sin du / (1 - Real.cos du)) := by
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_pos_of_neg (show 0 < I1 ^ 2 by positivity) hneg
    linarith
  have h00 : L.power 1 0 = 0 := by
    rw [L.power_idle (by rw [drop2_one, Real.cos_zero]; simp; positivity)]
    simp
  have hreach : Pset ≤ L.power 1 d0 := by
    rcases le_or_lt (drop2 1 d0) (Imax ^ 2 * (R ^ 2 + X ^ 2)) with h | h
    · exact (hP2.trans hidle).trans
        (L.le_power_of_idle hRa hR1 hR2 hX hX2 hRX hd0.le le_rfl (by linarith) h)
    · exact (hP2.trans hacts).trans
        (L.le_power_of_acts hRa hR1 hXa hX1 hI1 hI hq hq2 hd0 (by linarith) (by linarith) h hB)
  refine ⟨exists_isOperatingAngle hPc h00 hPs hd0.le hreach, ?_⟩
  intro δ0 hop T V δ ω hT0 hT hV hride hδ0
  subst hδ0
  have hδd : δ 0 ≤ d0 := by
    by_contra hcon
    push_neg at hcon
    exact absurd (hop.first d0 ⟨hd0.le, hcon⟩) (not_lt.mpr hreach)
  have hlt : ∀ y ∈ Ioo (-3) (δ 0), L.power 1 y < Pset := by
    intro y hy
    rcases le_or_lt y 0 with h | h
    · exact lt_of_le_of_lt (L.power_le_of_nonpos hR hX ⟨by linarith [hy.1], h⟩) (by linarith)
    · exact hop.first y ⟨h.le, hy.2⟩
  have hgt : ∀ y ∈ Ioo (δ 0) du, Pset < L.power 1 y := by
    intro y hy
    have hy0 : 0 < y := hop.pos.trans hy.1
    rcases le_or_lt (drop2 1 y) (Imax ^ 2 * (R ^ 2 + X ^ 2)) with h | h
    · have h1 := (drop2_mono hop.pos.le hy.1.le (by linarith [hy.2])).trans h
      rw [← hop.power_eq, L.power_idle h, L.power_idle h1]
      exact div_lt_div_of_pos_right
        (idle_strictMono hR hX hop.pos.le hy.1 (by linarith [hy.2])) (by positivity)
    · exact lt_of_le_of_lt (hP2.trans hacts)
        (L.lt_power_of_acts hRa hR1 hXa hX1 hI1 hI hq hq2 hy0 hy.2 (by linarith) h hB)
  have hW : 0 ≤ mp * Pset := by positivity
  have hexp : Real.exp (-Tmax / τ) ≤ Real.exp (-T / τ) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hτ.le)
  have hbelow : ∀ y, L.power 1 y ≤ I2 + Rb * I2 ^ 2 := fun y => by
    have := L.power_le hR hX hIm zero_le_one y
    linarith
  have hres := hride.resync (pf := 0) (dL := -3) (du := du) (dc := dc) (uc := uc)
    hτ hmp hT0 hPs.le hPc hop.pos hop.power_eq (by norm_num) hlt hgt
    (area_right_le_left hPc hop hP1 (by linarith) hbelow
      (fun y hy => (L.power_le_of_nonpos hR hX ⟨by linarith [hy.1], hy.2⟩).trans hlossI)
      (by linarith))
    (by
      intro t _ hy
      have hcos : Real.cos du ≤ Real.cos (δ t) :=
        Real.cos_le_cos_of_nonneg_of_le_pi hy.1 (by linarith) hy.2
      refine ⟨L.power_nonneg hR hX (hV t).1 ⟨hy.1, by linarith [hy.2]⟩
        ((hV t).2.trans (hsag.trans hcos)), ?_⟩
      have h1 := L.power_le hR hX hIm (hV t).1 (δ t)
      have h2 : V t * Imax ≤ sag * I2 := mul_le_mul (hV t).2 hI2 hIm.le ((hV t).1.trans (hV t).2)
      linarith)
    (by
      have h1 := mul_le_mul_of_nonneg_left (lag_mono hτ hT0 hT) hW
      rw [sub_zero]; linarith)
    hdcu
    (by
      have h1 : τ * (mp * Pset) * (1 - Real.exp (-T / τ))
          ≤ τ * (mp * Pset) * (1 - Real.exp (-Tmax / τ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [sub_zero]; linarith)
    (by
      have h1 : 0 < 2 * τ * mp := by positivity
      nlinarith [mul_le_mul_of_nonneg_left harea h1.le])
  refine ⟨fun t ht => ?_, hres.2⟩
  have := hres.1 t ht
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

end Limiter

/-! ## Two limiters that fit the definition -/

/-- Voltage control with a circular limit on the current reference: the limiter acts as an added
resistance. -/
noncomputable def addedResistance {R X Imax : ℝ} (hR : 0 ≤ R) (hI : 0 < Imax) :
    Limiter R X Imax where
  r V δ := √(max (R ^ 2) (drop2 V δ / Imax ^ 2 - X ^ 2))
  x _ _ := X
  r_ge V δ := Real.le_sqrt_of_sq_le (le_max_left _ _)
  x_ge _ _ := le_rfl
  idle V δ h := by
    refine ⟨?_, rfl⟩
    dsimp only
    rw [max_eq_left, Real.sqrt_sq hR]
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith
  acts V δ h := by
    have h1 : R ^ 2 ≤ drop2 V δ / Imax ^ 2 - X ^ 2 := by
      rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
      linarith
    dsimp only
    rw [max_eq_right h1, Real.sq_sqrt ((sq_nonneg R).trans h1)]
    field_simp
    ring
  cont_r := by unfold drop2; fun_prop
  cont_x := continuous_const

/-- A virtual reactance that grows until the current equals its limit. -/
noncomputable def addedReactance {R X Imax : ℝ} (hX : 0 ≤ X) (hI : 0 < Imax) :
    Limiter R X Imax where
  r _ _ := R
  x V δ := √(max (X ^ 2) (drop2 V δ / Imax ^ 2 - R ^ 2))
  r_ge _ _ := le_rfl
  x_ge V δ := Real.le_sqrt_of_sq_le (le_max_left _ _)
  idle V δ h := by
    refine ⟨rfl, ?_⟩
    dsimp only
    rw [max_eq_left, Real.sqrt_sq hX]
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith
  acts V δ h := by
    have h1 : X ^ 2 ≤ drop2 V δ / Imax ^ 2 - R ^ 2 := by
      rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
      linarith
    dsimp only
    rw [max_eq_right h1, Real.sq_sqrt ((sq_nonneg X).trans h1)]
    field_simp
    ring
  cont_r := continuous_const
  cont_x := by unfold drop2; fun_prop

end DroopMicrogrid.ClearingTime
