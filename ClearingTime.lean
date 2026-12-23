import Mathlib.Tactic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.FundThmCalculus

/-!
# How long a fault one droop-controlled inverter survives

The angle `δ` and its rate `ω` follow

    δ' = ω,    τ ω' = -ω + mp (Pset - P)

where `P` is the delivered power. During the fault `P` is only assumed to lie between a floor `pf`
and the setpoint. After the fault it is a continuous function of the angle, above the setpoint
between the operating angle `δ0` and the angle `du`, and below it for smaller angles.

`FaultRide.resync` proves that the inverter returns to its operating angle when

    (rate at clearing · τ)² < (du - angle at clearing)² + 2 τ mp · (area between P and Pset up to du).

The second term is the equal-area criterion. The first is a credit for the damping of the droop loop.
-/

namespace DroopMicrogrid.ClearingTime

open Set Filter Topology MeasureTheory

/-! ## Two comparison lemmas -/

/-- A quantity that cannot increase while above `c`, and starts at or below `c`, stays at or below
`c`. Only the derivative to the right is used, so the rate may jump. -/
lemma le_of_no_growth_right {f f' : ℝ → ℝ} {a b c : ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivWithinAt f (f' t) (Ici t) t) (h0 : f a ≤ c)
    (hs : ∀ t ∈ Ioo a b, c < f t → f' t ≤ 0) : ∀ t ∈ Icc a b, f t ≤ c := by
  intro t1 ht1
  by_contra hcon
  push_neg at hcon
  set S : Set ℝ := Icc a t1 ∩ f ⁻¹' Iic c with hS
  have hsub : Icc a t1 ⊆ Icc a b := Icc_subset_Icc_right ht1.2
  have hclosed : IsClosed S := (hf.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hne : S.Nonempty := ⟨a, ⟨le_refl a, ht1.1⟩, h0⟩
  have hbdd : BddAbove S := ⟨t1, fun s hs => hs.1.2⟩
  have hmem : sSup S ∈ S := hclosed.csSup_mem hne hbdd
  set s0 := sSup S with hs0
  have hle0 : f s0 ≤ c := hmem.2
  have hlt : s0 < t1 := by
    rcases lt_or_eq_of_le hmem.1.2 with h | h
    · exact h
    · rw [h] at hle0; exact absurd hle0 (not_le.mpr hcon)
  have habove : ∀ s, s0 < s → s ≤ t1 → c < f s := by
    intro s hs1 hs2
    by_contra hle
    push_neg at hle
    exact absurd (le_csSup hbdd ⟨⟨hmem.1.1.trans hs1.le, hs2⟩, hle⟩) (not_le.mpr hs1)
  -- the value at `t1` is at most every value shortly after `s0`
  have hfall : ∀ s ∈ Ioo s0 t1, f t1 ≤ f s := by
    intro s hs1
    have hsab : Icc s t1 ⊆ Icc a b := (Icc_subset_Icc_left (hmem.1.1.trans hs1.1.le)).trans hsub
    exact image_le_of_deriv_right_le_deriv_boundary (B := fun _ => f s) (B' := fun _ => 0)
      (hf.mono hsab)
      (fun r hr => hd r ⟨hmem.1.1.trans_lt (hs1.1.trans_le hr.1), hr.2.trans_le ht1.2⟩) le_rfl
      continuousOn_const (fun r _ => hasDerivWithinAt_const _ _ _)
      (fun r hr => hs r ⟨hmem.1.1.trans_lt (hs1.1.trans_le hr.1), hr.2.trans_le ht1.2⟩
        (habove r (hs1.1.trans_le hr.1) hr.2.le)) ⟨hs1.2.le, le_rfl⟩
  have hlim : Tendsto f (𝓝[Ioo s0 t1] s0) (𝓝 (f s0)) :=
    ((hf.mono hsub) s0 hmem.1).mono fun s hs1 => ⟨hmem.1.1.trans hs1.1.le, hs1.2.le⟩
  have : (𝓝[Ioo s0 t1] s0).NeBot := left_nhdsWithin_Ioo_neBot hlt
  have := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hfall)
  linarith

lemma le_of_no_growth {f f' : ℝ → ℝ} {a b c : ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (h0 : f a ≤ c)
    (hs : ∀ t ∈ Ioo a b, c < f t → f' t ≤ 0) : ∀ t ∈ Icc a b, f t ≤ c :=
  le_of_no_growth_right hf (fun t ht => (hd t ht).hasDerivWithinAt) h0 hs

/-- The same on a half line. -/
lemma le_of_no_growth_Ici {f f' : ℝ → ℝ} {a c : ℝ} (hf : ContinuousOn f (Ici a))
    (hd : ∀ t, a < t → HasDerivAt f (f' t) t) (h0 : f a ≤ c)
    (hs : ∀ t, a < t → c < f t → f' t ≤ 0) : ∀ t, a ≤ t → f t ≤ c := fun t ht =>
  le_of_no_growth (hf.mono Icc_subset_Ici_self) (fun s hs1 => hd s hs1.1) h0
    (fun s hs1 => hs s hs1.1) t ⟨ht, le_refl t⟩

/-- A quantity that falls at least at rate `r > 0` while above `c` is eventually at or below `c`. -/
lemma eventually_le_of_decay {f f' : ℝ → ℝ} {a c r : ℝ} (hr : 0 < r) (hf : ContinuousOn f (Ici a))
    (hd : ∀ t, a < t → HasDerivAt f (f' t) t) (hs : ∀ t, a < t → c < f t → f' t ≤ -r) :
    ∃ t1, a ≤ t1 ∧ ∀ t, t1 ≤ t → f t ≤ c := by
  have hex : ∃ t1, a ≤ t1 ∧ f t1 ≤ c := by
    by_contra hcon
    push_neg at hcon
    have hg : ∀ t, a ≤ t → f t + r * (t - a) ≤ f a := by
      apply le_of_no_growth_Ici (f' := fun t => f' t + r)
      · exact hf.add (by fun_prop)
      · intro t ht
        have h1 : HasDerivAt (fun s : ℝ => r * (s - a)) r t := by
          simpa using ((hasDerivAt_id t).sub_const a).const_mul r
        exact (hd t ht).add h1
      · simp
      · intro t ht _
        linarith [hs t ht (hcon t ht.le)]
    have hpos : 0 ≤ (f a - c) / r := div_nonneg (by linarith [hcon a le_rfl]) hr.le
    have h1 := hg (a + (f a - c) / r) (by linarith)
    have h2 := hcon (a + (f a - c) / r) (by linarith)
    have h3 : r * (a + (f a - c) / r - a) = f a - c := by field_simp; ring
    linarith
  obtain ⟨t1, ht1, hle⟩ := hex
  exact ⟨t1, ht1, le_of_no_growth_Ici (hf.mono (Ici_subset_Ici.mpr ht1))
    (fun t ht => hd t (ht1.trans_lt ht)) hle
    (fun t ht hc => (hs t (ht1.trans_lt ht) hc).trans (by linarith))⟩

/-- Continuous induction. A continuous path that starts in a closed set `A`, and lies in an open
subset of `A` whenever its whole past lies in `A`, never leaves `A`. -/
lemma stay_in {E : Type*} [TopologicalSpace E] {φ : ℝ → E} {A O : Set E} {a : ℝ}
    (hφ : ContinuousOn φ (Ici a)) (hA : IsClosed A) (hO : IsOpen O) (hOA : O ⊆ A) (h0 : φ a ∈ A)
    (hstep : ∀ t, a ≤ t → (∀ s ∈ Icc a t, φ s ∈ A) → φ t ∈ O) : ∀ t, a ≤ t → φ t ∈ A := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨t1, ht1, hout⟩ := hcon
  set B : Set ℝ := {t | a ≤ t ∧ φ t ∉ A}
  have hne : B.Nonempty := ⟨t1, ht1, hout⟩
  have hbdd : BddBelow B := ⟨a, fun t ht => ht.1⟩
  set t0 := sInf B with ht0
  have hat0 : a ≤ t0 := le_csInf hne fun t ht => ht.1
  have hbefore : ∀ s, a ≤ s → s < t0 → φ s ∈ A := by
    intro s hs hlt
    by_contra h
    exact absurd (csInf_le hbdd ⟨hs, h⟩) (not_le.mpr hlt)
  have hin : φ t0 ∈ A := by
    rcases eq_or_lt_of_le hat0 with h | h
    · rw [← h]; exact h0
    · have hcl : t0 ∈ closure (Ico a t0) := by
        rw [closure_Ico h.ne]; exact ⟨hat0, le_rfl⟩
      have hcw : ContinuousWithinAt φ (Ico a t0) t0 := (hφ t0 hat0).mono fun s hs => hs.1
      have := hcw.mem_closure_image hcl
      refine hA.closure_subset_iff.mpr ?_ this
      rintro _ ⟨s, hs, rfl⟩
      exact hbefore s hs.1 hs.2
  have hO0 : φ t0 ∈ O := hstep t0 hat0 fun s hs => by
    rcases lt_or_eq_of_le hs.2 with h | h
    · exact hbefore s hs.1 h
    · rw [h]; exact hin
  have hev : ∀ᶠ t in 𝓝[Ici a] t0, φ t ∈ O := (hφ t0 hat0).eventually (hO.mem_nhds hO0)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  obtain ⟨t2, ht2, hlt⟩ := exists_lt_of_csInf_lt hne (show sInf B < t0 + ε by linarith)
  have hge : t0 ≤ t2 := csInf_le hbdd ht2
  exact ht2.2 (hOA (hball (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith) ht2.1))

/-- A continuous path that starts in an open interval and never meets its ends stays inside. -/
lemma stay_between {f : ℝ → ℝ} {a lo hi : ℝ} (hf : ContinuousOn f (Ici a)) (h0 : f a ∈ Ioo lo hi)
    (hlo : ∀ t, a ≤ t → f t ≠ lo) (hhi : ∀ t, a ≤ t → f t ≠ hi) : ∀ t, a ≤ t → f t ∈ Ioo lo hi := by
  intro t ht
  have hc : ContinuousOn f (Icc a t) := hf.mono Icc_subset_Ici_self
  constructor
  · by_contra h
    push_neg at h
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc' ht hc ⟨h, h0.1.le⟩
    exact hlo s hs.1 he
  · by_contra h
    push_neg at h
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc ht hc ⟨h0.2.le, h⟩
    exact hhi s hs.1 he

/-! ## The model -/

/-- A path of the angle `δ` and rate `ω` through a fault that lasts from `0` to `T`. It starts at
rest. `Pfault t x` is the power delivered during the fault at time `t` and angle `x`. During the
fault only the derivative of `ω` to the right is asked for, so the power may jump there. Nothing is
asked of the derivative of `ω` at the instant of clearing. -/
structure FaultRide (τ mp Pset : ℝ) (Pfault : ℝ → ℝ → ℝ) (P : ℝ → ℝ) (T : ℝ) (δ ω : ℝ → ℝ) :
    Prop where
  cont_angle : ContinuousOn δ (Ici 0)
  cont_rate : ContinuousOn ω (Ici 0)
  angle : ∀ t, 0 < t → HasDerivAt δ (ω t) t
  fault : ∀ t, 0 < t → t < T →
    HasDerivWithinAt ω ((-ω t + mp * (Pset - Pfault t (δ t))) / τ) (Ici t) t
  post : ∀ t, T < t → HasDerivAt ω ((-ω t + mp * (Pset - P (δ t))) / τ) t
  rest : ω 0 = 0

/-- A path after the fault, from time `a` on. -/
structure PostFault (τ mp Pset : ℝ) (P : ℝ → ℝ) (a : ℝ) (δ ω : ℝ → ℝ) : Prop where
  cont_angle : ContinuousOn δ (Ici a)
  cont_rate : ContinuousOn ω (Ici a)
  angle : ∀ t, a < t → HasDerivAt δ (ω t) t
  rate : ∀ t, a < t → HasDerivAt ω ((-ω t + mp * (Pset - P (δ t))) / τ) t

/-! ## During the fault -/

section Fault

variable {τ mp Pset pf T dmax : ℝ} {Pfault : ℝ → ℝ → ℝ} {P δ ω : ℝ → ℝ}

lemma hasDerivAt_decay (τ t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-s / τ)) (-(Real.exp (-t / τ) / τ)) t := by
  have h1 : HasDerivAt (fun s : ℝ => -s / τ) (-1 / τ) t := (hasDerivAt_id t).neg.div_const τ
  convert h1.exp using 1
  ring

lemma fault_bounds (hτ : 0 < τ) (hmp : 0 < mp) (h : FaultRide τ mp Pset Pfault P T δ ω)
    (hb : ∀ t ∈ Ioo 0 T, δ t ∈ Icc 0 dmax → pf ≤ Pfault t (δ t) ∧ Pfault t (δ t) ≤ Pset)
    {t1 : ℝ} (ht1 : t1 ≤ T) (hA : ∀ s ∈ Icc 0 t1, δ s ∈ Icc 0 dmax) :
    ∀ t ∈ Icc 0 t1, 0 ≤ ω t ∧ ω t ≤ mp * (Pset - pf) * (1 - Real.exp (-t / τ)) ∧ δ 0 ≤ δ t ∧
      δ t ≤ δ 0 + mp * (Pset - pf) * (t - τ * (1 - Real.exp (-t / τ))) := by
  have hsub : Icc 0 t1 ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
  have hω := fun t (ht : t ∈ Ioo 0 t1) => h.fault t ht.1 (ht.2.trans_le ht1)
  have hδ := fun t (ht : t ∈ Ioo 0 t1) => h.angle t ht.1
  have hp := fun t (ht : t ∈ Ioo 0 t1) =>
    hb t ⟨ht.1, ht.2.trans_le ht1⟩ (hA t (Ioo_subset_Icc_self ht))
  have h1 : ∀ t ∈ Icc 0 t1, -ω t ≤ 0 := by
    apply le_of_no_growth_right (h.cont_rate.mono hsub).neg (fun t ht => (hω t ht).neg)
    · simp [h.rest]
    · intro t ht hneg
      have := mul_nonneg hmp.le (sub_nonneg.mpr (hp t ht).2)
      have : 0 ≤ (-ω t + mp * (Pset - Pfault t (δ t))) / τ := div_nonneg (by linarith) hτ.le
      linarith
  have h2 : ∀ t ∈ Icc 0 t1, ω t - mp * (Pset - pf) * (1 - Real.exp (-t / τ)) ≤ 0 := by
    apply le_of_no_growth_right ((h.cont_rate.mono hsub).sub (by fun_prop))
      (fun t ht => (hω t ht).sub
        (((hasDerivAt_decay τ t).const_sub 1).const_mul (mp * (Pset - pf))).hasDerivWithinAt)
    · simp [h.rest]
    · intro t ht hpos
      have h3 : mp * (Pset - Pfault t (δ t)) ≤ mp * (Pset - pf) :=
        mul_le_mul_of_nonneg_left (by linarith [(hp t ht).1]) hmp.le
      have h4 : (-ω t + mp * (Pset - Pfault t (δ t))) / τ
          - mp * (Pset - pf) * (- -(Real.exp (-t / τ) / τ))
          = -((ω t - mp * (Pset - pf) * (1 - Real.exp (-t / τ)))
              + (mp * (Pset - pf) - mp * (Pset - Pfault t (δ t)))) / τ := by
        field_simp; ring
      rw [h4]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le
  have h3 : ∀ t ∈ Icc 0 t1, -δ t ≤ -δ 0 :=
    le_of_no_growth (h.cont_angle.mono hsub).neg (fun t ht => (hδ t ht).neg) le_rfl
      (fun t ht _ => h1 t (Ioo_subset_Icc_self ht))
  have h4 : ∀ t ∈ Icc 0 t1,
      δ t - mp * (Pset - pf) * (t - τ * (1 - Real.exp (-t / τ))) ≤ δ 0 := by
    apply le_of_no_growth ((h.cont_angle.mono hsub).sub (by fun_prop))
      (fun t ht => (hδ t ht).sub ((((hasDerivAt_id t).sub
        (((hasDerivAt_decay τ t).const_sub 1).const_mul τ))).const_mul (mp * (Pset - pf))))
    · simp
    · intro t ht _
      have h5 : ω t - mp * (Pset - pf) * (1 - τ * (- -(Real.exp (-t / τ) / τ)))
          = ω t - mp * (Pset - pf) * (1 - Real.exp (-t / τ)) := by field_simp
      rw [h5]
      exact h2 t (Ioo_subset_Icc_self ht)
  intro t ht
  exact ⟨by linarith [h1 t ht], by linarith [h2 t ht], by linarith [h3 t ht], by linarith [h4 t ht]⟩

/-- `t ↦ t - τ (1 - exp (-t/τ))` increases. -/
lemma lag_mono (hτ : 0 < τ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    s - τ * (1 - Real.exp (-s / τ)) ≤ t - τ * (1 - Real.exp (-t / τ)) := by
  have h1 : Real.exp (-s / τ) ≤ 1 := by
    rw [Real.exp_le_one_iff]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le
  have h2 : Real.exp (-t / τ) = Real.exp (-s / τ) * Real.exp (-(t - s) / τ) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : -(t - s) / τ + 1 ≤ Real.exp (-(t - s) / τ) := Real.add_one_le_exp _
  have h4 : 1 - Real.exp (-(t - s) / τ) ≤ (t - s) / τ := by
    have : -(t - s) / τ = -((t - s) / τ) := by ring
    linarith
  have h5 : 0 ≤ (t - s) / τ := div_nonneg (by linarith) hτ.le
  have h6 : τ * (Real.exp (-s / τ) * (1 - Real.exp (-(t - s) / τ))) ≤ τ * ((t - s) / τ) := by
    apply mul_le_mul_of_nonneg_left _ hτ.le
    calc Real.exp (-s / τ) * (1 - Real.exp (-(t - s) / τ))
        ≤ Real.exp (-s / τ) * ((t - s) / τ) := mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
      _ ≤ 1 * ((t - s) / τ) := mul_le_mul_of_nonneg_right h1 h5
      _ = _ := one_mul _
  have h7 : τ * ((t - s) / τ) = t - s := by field_simp
  rw [h2]
  nlinarith

lemma fault_phase (hτ : 0 < τ) (hmp : 0 < mp) (hpf : pf ≤ Pset) (hT : 0 ≤ T)
    (h : FaultRide τ mp Pset Pfault P T δ ω)
    (hb : ∀ t ∈ Ioo 0 T, δ t ∈ Icc 0 dmax → pf ≤ Pfault t (δ t) ∧ Pfault t (δ t) ≤ Pset)
    (h0 : 0 < δ 0)
    (hmax : δ 0 + mp * (Pset - pf) * (T - τ * (1 - Real.exp (-T / τ))) < dmax) :
    ∀ t ∈ Icc 0 T, 0 ≤ ω t ∧ ω t ≤ mp * (Pset - pf) * (1 - Real.exp (-t / τ)) ∧ δ 0 ≤ δ t ∧
      δ t ≤ δ 0 + mp * (Pset - pf) * (t - τ * (1 - Real.exp (-t / τ))) := by
  have hW : 0 ≤ mp * (Pset - pf) := mul_nonneg hmp.le (by linarith)
  have hmono : ∀ t ∈ Icc 0 T, δ 0 + mp * (Pset - pf) * (t - τ * (1 - Real.exp (-t / τ))) < dmax :=
    fun t ht => lt_of_le_of_lt
      (by linarith [mul_le_mul_of_nonneg_left (lag_mono hτ ht.1 ht.2) hW]) hmax
  have hstart : δ 0 < dmax := by simpa using hmono 0 ⟨le_rfl, hT⟩
  have hstay : ∀ t, 0 ≤ t → δ (min t T) ∈ Icc 0 dmax := by
    apply stay_in (O := Ioo 0 dmax) _ isClosed_Icc isOpen_Ioo Ioo_subset_Icc_self
    · simp only [min_eq_left hT]; exact ⟨h0.le, hstart.le⟩
    · intro t ht hpast
      have hm : min t T ∈ Icc 0 (min t T) := ⟨le_min ht hT, le_rfl⟩
      obtain ⟨_, _, h3, h4⟩ := fault_bounds hτ hmp h hb (min_le_right t T)
        (fun s hs => by
          have := hpast s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
          rwa [min_eq_left (hs.2.trans (min_le_right _ _))] at this) _ hm
      exact ⟨h0.trans_le h3, h4.trans_lt (hmono _ ⟨hm.1, min_le_right _ _⟩)⟩
    · exact h.cont_angle.comp (by fun_prop) fun t ht => le_min ht hT
  exact fault_bounds hτ hmp h hb le_rfl fun s hs => by
    have := hstay s hs.1
    rwa [min_eq_left hs.2] at this

end Fault

/-! ## After the fault -/

namespace PostFault

variable {τ mp Pset a : ℝ} {P Q δ ω : ℝ → ℝ}

lemma restart (h : PostFault τ mp Pset P a δ ω) {b : ℝ} (hb : a ≤ b) :
    PostFault τ mp Pset P b δ ω where
  cont_angle := h.cont_angle.mono (Ici_subset_Ici.mpr hb)
  cont_rate := h.cont_rate.mono (Ici_subset_Ici.mpr hb)
  angle := fun t ht => h.angle t (hb.trans_lt ht)
  rate := fun t ht => h.rate t (hb.trans_lt ht)

/-- Swing energy: kinetic part plus the area under `P - Pset`. It never increases. -/
lemma energy_deriv (hτ : 0 < τ) (h : PostFault τ mp Pset P a δ ω)
    (hQ : ∀ x, HasDerivAt Q (P x - Pset) x) {t : ℝ} (ht : a < t) :
    HasDerivAt (fun s => τ ^ 2 * ω s ^ 2 + 2 * τ * mp * Q (δ s)) (-(2 * τ * ω t ^ 2)) t := by
  have h1 := ((h.rate t ht).pow 2).const_mul (τ ^ 2)
  have h2 := ((hQ (δ t)).comp t (h.angle t ht)).const_mul (2 * τ * mp)
  convert h1.add h2 using 1
  field_simp
  ring

/-- `δ + τ ω` moves at rate `mp (Pset - P)`. -/
lemma lead_deriv (hτ : 0 < τ) (h : PostFault τ mp Pset P a δ ω) {t : ℝ} (ht : a < t) :
    HasDerivAt (fun s => δ s + τ * ω s) (mp * (Pset - P (δ t))) t := by
  convert (h.angle t ht).add ((h.rate t ht).const_mul τ) using 1
  field_simp

lemma cont_lead (h : PostFault τ mp Pset P a δ ω) : ContinuousOn (fun s => δ s + τ * ω s) (Ici a) :=
  h.cont_angle.add (continuousOn_const.mul h.cont_rate)

lemma cont_energy (h : PostFault τ mp Pset P a δ ω) (hQ : ∀ x, HasDerivAt Q (P x - Pset) x) :
    ContinuousOn (fun s => τ ^ 2 * ω s ^ 2 + 2 * τ * mp * Q (δ s)) (Ici a) := by
  have hQc : Continuous Q := continuous_iff_continuousAt.mpr fun x => (hQ x).continuousAt
  exact (continuousOn_const.mul (h.cont_rate.pow 2)).add
    (continuousOn_const.mul (hQc.comp_continuousOn h.cont_angle))

lemma energy_le (hτ : 0 < τ) (h : PostFault τ mp Pset P a δ ω)
    (hQ : ∀ x, HasDerivAt Q (P x - Pset) x) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) :
    τ ^ 2 * ω t ^ 2 + 2 * τ * mp * Q (δ t) ≤ τ ^ 2 * ω s ^ 2 + 2 * τ * mp * Q (δ s) :=
  le_of_no_growth_Ici ((h.restart hs).cont_energy hQ)
    (fun r hr => (h.restart hs).energy_deriv hτ hQ hr) le_rfl
    (fun r _ _ => by nlinarith [mul_nonneg hτ.le (sq_nonneg (ω r))]) t hst

/-- First swing. If the state at clearing satisfies the criterion up to the angle `e`, then the
angle stays at or below `e` until the swing energy has fallen to that of rest at `e`. -/
lemma first_swing (hτ : 0 < τ) (hmp : 0 < mp) (h : PostFault τ mp Pset P a δ ω)
    (hPc : Continuous P) (hQ : ∀ x, HasDerivAt Q (P x - Pset) x) {δ0 e : ℝ}
    (hP0 : Pset ≤ P δ0) (hgt : ∀ x ∈ Ioc δ0 e, Pset < P x) (hδ0 : δ0 ≤ δ a) (hδe : δ a ≤ e)
    (hω : 0 ≤ ω a)
    (hcrit : (τ * ω a) ^ 2 ≤ (e - δ a) ^ 2 + 2 * τ * mp * (Q e - Q (δ a))) :
    ∃ t2, a ≤ t2 ∧ (∀ t ∈ Icc a t2, δ t ∈ Icc δ0 e) ∧
      τ ^ 2 * ω t2 ^ 2 + 2 * τ * mp * Q (δ t2) ≤ 2 * τ * mp * Q e := by
  by_contra hcon
  push_neg at hcon
  have hge : ∀ x ∈ Icc δ0 e, Pset ≤ P x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h1 | h1
    · rw [← h1]; exact hP0
    · exact (hgt x ⟨h1, hx.2⟩).le
  have hτmp : 0 < 2 * τ * mp := by positivity
  have hQmono : MonotoneOn Q (Icc δ0 e) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x _ => (hQ x).continuousAt.continuousWithinAt
    · exact fun x _ => (hQ x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hQ x).deriv]
      linarith [hge x (Ioo_subset_Icc_self hx)]
  -- while the rate is not negative and the angle is at most `e`, both inequalities are strict
  have key : ∀ t, a ≤ t → (∀ s ∈ Icc a t, δ s ≤ e ∧ 0 ≤ ω s) → δ0 ≤ δ t ∧ δ t < e ∧ 0 < ω t := by
    intro t ht hpast
    have hlow : ∀ s ∈ Icc a t, δ0 ≤ δ s := by
      have := le_of_no_growth (h.cont_angle.mono Icc_subset_Ici_self).neg
        (fun s (hs : s ∈ Ioo a t) => (h.angle s hs.1).neg) le_rfl
        (fun s hs _ => by linarith [(hpast s (Ioo_subset_Icc_self hs)).2])
      intro s hs
      linarith [this s hs]
    have hrange : ∀ s ∈ Icc a t, δ s ∈ Icc δ0 e := fun s hs => ⟨hlow s hs, (hpast s hs).1⟩
    have hee : e ∈ Icc δ0 e := ⟨hδ0.trans hδe, le_rfl⟩
    have hH : ∀ s ∈ Icc a t,
        (τ ^ 2 * ω s ^ 2 + 2 * τ * mp * Q (δ s)) - (e - δ s) ^ 2 ≤ 2 * τ * mp * Q e := by
      apply le_of_no_growth (((h.cont_energy hQ).sub
          ((continuousOn_const.sub h.cont_angle).pow 2)).mono Icc_subset_Ici_self)
        (fun s hs => (h.energy_deriv hτ hQ hs.1).sub (((h.angle s hs.1).const_sub e).pow 2))
      · nlinarith
      · intro s hs hpos
        obtain ⟨h1, h2⟩ := hpast s (Ioo_subset_Icc_self hs)
        have h3 := hQmono (hrange s (Ioo_subset_Icc_self hs)) hee h1
        have h4 : (e - δ s) ^ 2 < (τ * ω s) ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_left h3 hτmp.le]
        have h5 : e - δ s < τ * ω s := lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hτ.le h2) h4
        have h6 : 0 ≤ ω s * (τ * ω s - (e - δ s)) := mul_nonneg h2 (by linarith)
        have h7 : (e - δ s) ^ (2 - 1) = e - δ s := by norm_num
        rw [h7]
        push_cast
        nlinarith
    have htt : t ∈ Icc a t := ⟨ht, le_rfl⟩
    have hK := hcon t ht hrange
    have hH1 := hH t htt
    have h3 := mul_le_mul_of_nonneg_left (hQmono (hrange t htt) hee (hrange t htt).2) hτmp.le
    refine ⟨hlow t htt, lt_of_le_of_ne (hrange t htt).2 ?_, lt_of_le_of_ne (hpast t htt).2 ?_⟩
    · intro heq; rw [heq] at hH1 hK; nlinarith
    · intro heq; rw [← heq] at hK; nlinarith
  have hstay : ∀ t, a ≤ t → (δ t, ω t) ∈ {p : ℝ × ℝ | p.1 ≤ e ∧ 0 ≤ p.2} := by
    apply stay_in (O := {p : ℝ × ℝ | p.1 < e ∧ 0 < p.2}) (h.cont_angle.prod h.cont_rate)
    · exact (isClosed_le continuous_fst continuous_const).inter
        (isClosed_le continuous_const continuous_snd)
    · exact (isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_const continuous_snd)
    · exact fun p hp => ⟨hp.1.le, hp.2.le⟩
    · exact ⟨hδe, hω⟩
    · exact fun t ht hpast => (key t ht hpast).2
  have hall : ∀ t, a ≤ t → δ0 ≤ δ t ∧ δ t < e ∧ 0 < ω t := fun t ht =>
    key t ht fun s hs => hstay s hs.1
  have hstrict : StrictMonoOn δ (Ici a) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici a) h.cont_angle
    intro t ht
    rw [interior_Ici] at ht
    rw [(h.angle t ht).deriv]
    exact (hall t (le_of_lt ht)).2.2
  have h1 : δ0 < δ (a + 1) :=
    lt_of_le_of_lt hδ0 (hstrict left_mem_Ici (show a ≤ a + 1 by linarith) (by linarith))
  obtain ⟨p, hp, hpmin⟩ := (isCompact_Icc (a := δ (a + 1)) (b := e)).exists_forall_le'
    hPc.continuousOn (fun x hx => hgt x ⟨h1.trans_le hx.1, hx.2⟩)
  have h' := h.restart (show a ≤ a + 1 by linarith)
  obtain ⟨t3, ht3, hle⟩ := eventually_le_of_decay (c := δ0 - 1) (r := mp * (p - Pset))
    (mul_pos hmp (by linarith)) h'.cont_lead (fun t ht => h'.lead_deriv hτ ht) (by
      intro t ht _
      have hat : a ≤ t := by linarith
      have := hpmin (δ t) ⟨hstrict.monotoneOn (show a ≤ a + 1 by linarith) hat ht.le,
        (hall t hat).2.1.le⟩
      nlinarith)
  have h2 := hle t3 le_rfl
  obtain ⟨h3, _, h4⟩ := hall t3 (by linarith)
  nlinarith [mul_pos hτ h4]

/-- Along a path that stays in a compact set of angles the rate tends to zero, because the swing
energy converges. -/
lemma rate_small (hτ : 0 < τ) (hmp : 0 < mp) (h : PostFault τ mp Pset P a δ ω)
    (hPc : Continuous P) (hQ : ∀ x, HasDerivAt Q (P x - Pset) x) {C : Set ℝ} (hCc : IsCompact C)
    (hδC : ∀ t, a ≤ t → δ t ∈ C) : ∀ ε > 0, ∃ N, a ≤ N ∧ ∀ t, N ≤ t → |ω t| ≤ ε := by
  have hτmp : 0 < 2 * τ * mp := by positivity
  have hQc : Continuous Q := continuous_iff_continuousAt.mpr fun x => (hQ x).continuousAt
  obtain ⟨K, hK⟩ : ∃ K : ℝ → ℝ, K = fun s => τ ^ 2 * ω s ^ 2 + 2 * τ * mp * Q (δ s) := ⟨_, rfl⟩
  have hKt : ∀ t, K t = τ ^ 2 * ω t ^ 2 + 2 * τ * mp * Q (δ t) := fun t => by rw [hK]
  have hKmono : ∀ s t, a ≤ s → s ≤ t → K t ≤ K s := fun s t hs hst => by
    rw [hKt, hKt]; exact h.energy_le hτ hQ hs hst
  have hKd : ∀ t, a < t → HasDerivAt K (-(2 * τ * ω t ^ 2)) t := fun t ht => by
    rw [hK]; exact h.energy_deriv hτ hQ ht
  have hKc : ContinuousOn K (Ici a) := by rw [hK]; exact h.cont_energy hQ
  obtain ⟨qmin, hqmin⟩ := (hCc.image hQc).bddBelow
  have hQlow : ∀ t, a ≤ t → 2 * τ * mp * qmin ≤ 2 * τ * mp * Q (δ t) := fun t ht =>
    mul_le_mul_of_nonneg_left (hqmin (mem_image_of_mem Q (hδC t ht))) hτmp.le
  obtain ⟨M, hM⟩ := hCc.exists_bound_of_continuousOn hPc.continuousOn
  -- the rate and its derivative are bounded
  obtain ⟨B, hωB⟩ : ∃ B, ∀ t, a ≤ t → |ω t| ≤ B := by
    refine ⟨(K a - 2 * τ * mp * qmin) / τ ^ 2 + 1, fun t ht => ?_⟩
    have h3 : ω t ^ 2 ≤ (K a - 2 * τ * mp * qmin) / τ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith [hKt t, hKmono a t le_rfl ht, hQlow t ht]
    rw [← sq_abs] at h3
    nlinarith [sq_nonneg (|ω t| - 1), abs_nonneg (ω t)]
  obtain ⟨D, hDpos, hrate⟩ :
      ∃ D, 0 < D ∧ ∀ t, a ≤ t → |(-ω t + mp * (Pset - P (δ t))) / τ| ≤ D := by
    have hMnn : 0 ≤ M := (norm_nonneg _).trans (hM _ (hδC a le_rfl))
    have hBnn : 0 ≤ B := (abs_nonneg _).trans (hωB a le_rfl)
    refine ⟨(B + mp * (|Pset| + M)) / τ + 1, by positivity, fun t ht => ?_⟩
    rw [abs_div, abs_of_pos hτ]
    have h1 : |Pset - P (δ t)| ≤ |Pset| + M := (abs_sub _ _).trans
      (add_le_add le_rfl (hM _ (hδC t ht)))
    have h2 : |-ω t + mp * (Pset - P (δ t))| ≤ B + mp * (|Pset| + M) := by
      refine (abs_add _ _).trans (add_le_add ?_ ?_)
      · rw [abs_neg]; exact hωB t ht
      · rw [abs_mul, abs_of_pos hmp]; exact mul_le_mul_of_nonneg_left h1 hmp.le
    have := div_le_div_of_nonneg_right h2 hτ.le
    linarith
  obtain ⟨l, hl⟩ : ∃ l, Tendsto (fun t => K (max a t)) atTop (𝓝 l) := by
    refine ⟨_, tendsto_atTop_ciInf ?_ ?_⟩
    · intro s t hst
      exact hKmono _ _ (le_max_left _ _) (max_le_max le_rfl hst)
    · refine ⟨2 * τ * mp * qmin, ?_⟩
      rintro _ ⟨t, rfl⟩
      have h1 := hQlow _ (le_max_left a t)
      have h2 : 0 ≤ τ ^ 2 * ω (max a t) ^ 2 := by positivity
      simp only [hKt]
      linarith
  intro ε hε
  obtain ⟨r, hrpos, hr⟩ : ∃ r, 0 < r ∧ D * r = ε / 2 :=
    ⟨ε / (2 * D), by positivity, by field_simp; ring⟩
  have hη : 0 < τ * r * (ε / 2) ^ 2 := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hl) _ hη
  refine ⟨max a N, le_max_left _ _, fun t ht => ?_⟩
  have hat : a ≤ t := (le_max_left _ _).trans ht
  have h1 := hN t ((le_max_right _ _).trans ht)
  have h2 := hN (t + r) (by linarith [le_max_right a N])
  rw [max_eq_right hat, Real.dist_eq] at h1
  rw [max_eq_right (by linarith : a ≤ t + r), Real.dist_eq] at h2
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope K (fun s => -(2 * τ * ω s ^ 2))
    (show t < t + r by linarith) (hKc.mono fun s hs => hat.trans hs.1)
    (fun s hs => hKd s (hat.trans_lt hs.1))
  have h4 : ω c ^ 2 < (ε / 2) ^ 2 := by
    rw [show t + r - t = r by ring, eq_div_iff hrpos.ne'] at hce
    have h5 : K t - K (t + r) < 2 * (τ * r * (ε / 2) ^ 2) := by
      linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).1]
    have h6 : 0 < 2 * τ * r := by positivity
    refine lt_of_mul_lt_mul_left ?_ h6.le
    linarith
  have h5 : |ω c| < ε / 2 := abs_lt_of_sq_lt_sq h4 (by positivity)
  obtain ⟨c2, hc2, hce2⟩ := exists_hasDerivAt_eq_slope ω
    (fun s => (-ω s + mp * (Pset - P (δ s))) / τ) hc.1
    (h.cont_rate.mono fun s hs => hat.trans hs.1)
    (fun s hs => h.rate s (hat.trans_lt hs.1))
  have h7 : |ω c - ω t| ≤ D * r := by
    rw [eq_div_iff (sub_pos.mpr hc.1).ne'] at hce2
    rw [← hce2, abs_mul, abs_of_pos (sub_pos.mpr hc.1)]
    exact mul_le_mul (hrate c2 (hat.trans hc2.1.le)) (by linarith [hc.2])
      (sub_pos.mpr hc.1).le hDpos.le
  have h9 : |ω t| ≤ |ω c| + |ω c - ω t| := by
    have := abs_sub_abs_le_abs_sub (ω t) (ω c)
    rw [abs_sub_comm (ω t)] at this
    linarith
  linarith

/-- If the inverter pushes back at every angle above `δ0` in a compact set that holds the path, the
angle is eventually at most a little above `δ0`. -/
lemma angle_le (hτ : 0 < τ) (hmp : 0 < mp) (h : PostFault τ mp Pset P a δ ω)
    (hPc : Continuous P) {C : Set ℝ} (hCc : IsCompact C) (hδC : ∀ t, a ≤ t → δ t ∈ C)
    (hω0 : ∀ ε > 0, ∃ N, a ≤ N ∧ ∀ t, N ≤ t → |ω t| ≤ ε) {δ0 : ℝ}
    (hgt : ∀ x ∈ C, δ0 < x → Pset < P x) : ∀ ε > 0, ∃ N, a ≤ N ∧ ∀ t, N ≤ t → δ t ≤ δ0 + ε := by
  intro ε hε
  obtain ⟨p, hp, hpmin⟩ := (hCc.inter_right (isClosed_Ici (a := δ0 + ε / 2))).exists_forall_le'
    hPc.continuousOn (a := Pset) (fun x hx => hgt x hx.1 (by linarith [mem_Ici.mp hx.2]))
  obtain ⟨N, haN, hN⟩ := hω0 (ε / 4 / τ) (by positivity)
  have hsmall : ∀ t, N ≤ t → |τ * ω t| ≤ ε / 4 := fun t ht => by
    rw [abs_mul, abs_of_pos hτ, mul_comm]
    exact (le_div_iff₀ hτ).mp (hN t ht)
  have h' := h.restart haN
  obtain ⟨t3, ht3, hle⟩ := eventually_le_of_decay (c := δ0 + 3 * ε / 4) (r := mp * (p - Pset))
    (mul_pos hmp (by linarith)) h'.cont_lead (fun t ht => h'.lead_deriv hτ ht) (by
      intro t ht hc
      have h1 := abs_le.mp (hsmall t ht.le)
      have h2 := hpmin (δ t) ⟨hδC t (haN.trans ht.le), by simp only [mem_Ici]; linarith⟩
      linarith [mul_le_mul_of_nonneg_left h2 hmp.le])
  refine ⟨t3, haN.trans ht3, fun t ht => ?_⟩
  have h1 := abs_le.mp (hsmall t (ht3.trans ht))
  linarith [hle t ht]

lemma le_angle (hτ : 0 < τ) (hmp : 0 < mp) (h : PostFault τ mp Pset P a δ ω)
    (hPc : Continuous P) {C : Set ℝ} (hCc : IsCompact C) (hδC : ∀ t, a ≤ t → δ t ∈ C)
    (hω0 : ∀ ε > 0, ∃ N, a ≤ N ∧ ∀ t, N ≤ t → |ω t| ≤ ε) {δ0 : ℝ}
    (hlt : ∀ x ∈ C, x < δ0 → P x < Pset) : ∀ ε > 0, ∃ N, a ≤ N ∧ ∀ t, N ≤ t → δ0 - ε ≤ δ t := by
  intro ε hε
  obtain ⟨p, hp, hpmin⟩ := (hCc.inter_right (isClosed_Iic (a := δ0 - ε / 2))).exists_forall_le'
    (f := fun x => -P x) hPc.neg.continuousOn (a := -Pset)
    (fun x hx => neg_lt_neg (hlt x hx.1 (by linarith [mem_Iic.mp hx.2])))
  obtain ⟨N, haN, hN⟩ := hω0 (ε / 4 / τ) (by positivity)
  have hsmall : ∀ t, N ≤ t → |τ * ω t| ≤ ε / 4 := fun t ht => by
    rw [abs_mul, abs_of_pos hτ, mul_comm]
    exact (le_div_iff₀ hτ).mp (hN t ht)
  have h' := h.restart haN
  obtain ⟨t3, ht3, hle⟩ := eventually_le_of_decay (c := -δ0 + 3 * ε / 4) (r := mp * (p + Pset))
    (mul_pos hmp (by linarith)) h'.cont_lead.neg (fun t ht => (h'.lead_deriv hτ ht).neg) (by
      intro t ht hc
      have h1 := abs_le.mp (hsmall t ht.le)
      have h2 := hpmin (δ t) ⟨hδC t (haN.trans ht.le), by simp only [mem_Iic]; linarith⟩
      linarith [mul_le_mul_of_nonneg_left h2 hmp.le])
  refine ⟨t3, haN.trans ht3, fun t ht => ?_⟩
  have h1 := abs_le.mp (hsmall t (ht3.trans ht))
  linarith [hle t ht]

/-- Once the swing energy is below that of rest at `du`, the inverter settles at `δ0`. -/
lemma settle (hτ : 0 < τ) (hmp : 0 < mp) (h : PostFault τ mp Pset P a δ ω)
    (hPc : Continuous P) (hQ : ∀ x, HasDerivAt Q (P x - Pset) x) {dL δ0 du : ℝ}
    (hlt : ∀ x ∈ Ioo dL δ0, P x < Pset) (hgt : ∀ x ∈ Ioo δ0 du, Pset < P x)
    (hQL : Q du ≤ Q dL) (hδ : δ a ∈ Ioo dL du)
    (hK : τ ^ 2 * ω a ^ 2 + 2 * τ * mp * Q (δ a) < 2 * τ * mp * Q du) :
    (∀ t, a ≤ t → δ t ∈ Ioo dL du) ∧ Tendsto δ atTop (𝓝 δ0) ∧ Tendsto ω atTop (𝓝 0) := by
  have hτmp : 0 < 2 * τ * mp := by positivity
  have hQc : Continuous Q := continuous_iff_continuousAt.mpr fun x => (hQ x).continuousAt
  obtain ⟨k, hk, hkdu⟩ : ∃ k, τ ^ 2 * ω a ^ 2 + 2 * τ * mp * Q (δ a) ≤ k ∧
      k < 2 * τ * mp * Q du := ⟨_, le_rfl, hK⟩
  have hkdL : k < 2 * τ * mp * Q dL :=
    hkdu.trans_le (mul_le_mul_of_nonneg_left hQL hτmp.le)
  have hpot : ∀ t, a ≤ t → 2 * τ * mp * Q (δ t) ≤ k := fun t ht => by
    have h1 := h.energy_le hτ hQ le_rfl ht
    have h2 : 0 ≤ τ ^ 2 * ω t ^ 2 := by positivity
    linarith
  have hstay : ∀ t, a ≤ t → δ t ∈ Ioo dL du := by
    apply stay_between h.cont_angle hδ
    · intro t ht heq
      have h1 := hpot t ht
      rw [heq] at h1
      linarith
    · intro t ht heq
      have h1 := hpot t ht
      rw [heq] at h1
      linarith
  -- the angle stays in a compact set that avoids both ends
  have hCc : IsCompact (Icc dL du ∩ {x | 2 * τ * mp * Q x ≤ k}) := isCompact_Icc.inter_right
    (isClosed_le (continuous_const.mul hQc) continuous_const)
  have hδC : ∀ t, a ≤ t → δ t ∈ Icc dL du ∩ {x | 2 * τ * mp * Q x ≤ k} := fun t ht =>
    ⟨Ioo_subset_Icc_self (hstay t ht), hpot t ht⟩
  have hCdL : ∀ x ∈ Icc dL du ∩ {x | 2 * τ * mp * Q x ≤ k}, dL < x := by
    rintro x ⟨hx1, hx2⟩
    refine lt_of_le_of_ne hx1.1 fun heq => ?_
    rw [mem_setOf_eq, ← heq] at hx2
    linarith
  have hCdu : ∀ x ∈ Icc dL du ∩ {x | 2 * τ * mp * Q x ≤ k}, x < du := by
    rintro x ⟨hx1, hx2⟩
    refine lt_of_le_of_ne hx1.2 fun heq => ?_
    rw [mem_setOf_eq, heq] at hx2
    linarith
  have hω0 := h.rate_small hτ hmp hPc hQ hCc hδC
  have hup := h.angle_le hτ hmp hPc hCc hδC hω0 (fun x hx hx0 => hgt x ⟨hx0, hCdu x hx⟩)
  have hdown := h.le_angle hτ hmp hPc hCc hδC hω0 (fun x hx hx0 => hlt x ⟨hCdL x hx, hx0⟩)
  refine ⟨hstay, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N1, _, h1⟩ := hup (ε / 2) (by positivity)
    obtain ⟨N2, _, h2⟩ := hdown (ε / 2) (by positivity)
    refine ⟨max N1 N2, fun t ht => ?_⟩
    have h3 := h1 t ((le_max_left _ _).trans ht)
    have h4 := h2 t ((le_max_right _ _).trans ht)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, _, h1⟩ := hω0 (ε / 2) (by positivity)
    refine ⟨N, fun t ht => ?_⟩
    rw [Real.dist_eq, sub_zero]
    linarith [h1 t ht]

end PostFault

/-! ## The clearing criterion -/

/-- **Clearing criterion.** Let `δ 0` be the operating angle and `du` an angle up to which the
inverter delivers more than its setpoint once the fault is gone. Let `dc` and `uc` bound the angle
and `τ` times the rate at clearing, where the fault delivers at least `pf` and at most the setpoint.
If `uc² < (du - dc)² + 2 τ mp · ∫ (P - Pset)` over `[dc, du]`, the angle stays below `du`, never
slips backwards past `dL`, and returns to the operating angle. -/
theorem FaultRide.resync {τ mp Pset pf T dL du dc uc : ℝ} {Pfault : ℝ → ℝ → ℝ} {P δ ω : ℝ → ℝ}
    (hτ : 0 < τ) (hmp : 0 < mp) (hT : 0 ≤ T) (hpf : pf ≤ Pset)
    (h : FaultRide τ mp Pset Pfault P T δ ω) (hPc : Continuous P)
    (hstart : 0 < δ 0) (hset : P (δ 0) = Pset) (hdL : dL < 0)
    (hlt : ∀ x ∈ Ioo dL (δ 0), P x < Pset) (hgt : ∀ x ∈ Ioo (δ 0) du, Pset < P x)
    (hleft : ∫ x in (δ 0)..du, (P x - Pset) ≤ ∫ x in dL..(δ 0), (Pset - P x))
    (hfault : ∀ t ∈ Ioo 0 T, δ t ∈ Icc 0 du → pf ≤ Pfault t (δ t) ∧ Pfault t (δ t) ≤ Pset)
    (hdc : δ 0 + mp * (Pset - pf) * (T - τ * (1 - Real.exp (-T / τ))) ≤ dc) (hdu : dc < du)
    (huc : τ * (mp * (Pset - pf)) * (1 - Real.exp (-T / τ)) ≤ uc)
    (hcrit : uc ^ 2 < (du - dc) ^ 2 + 2 * τ * mp * ∫ x in dc..du, (P x - Pset)) :
    (∀ t, 0 ≤ t → δ t ∈ Ioo dL du) ∧ Tendsto δ atTop (𝓝 (δ 0)) ∧ Tendsto ω atTop (𝓝 0) := by
  have hfc : Continuous fun x => P x - Pset := hPc.sub continuous_const
  set Q : ℝ → ℝ := fun x => ∫ y in (δ 0)..x, (P y - Pset) with hQdef
  have hQ : ∀ x, HasDerivAt Q (P x - Pset) x := fun x =>
    (hfc.integral_hasStrictDerivAt (δ 0) x).hasDerivAt
  have hQc : Continuous Q := continuous_iff_continuousAt.mpr fun x => (hQ x).continuousAt
  have harea : ∫ x in dc..du, (P x - Pset) = Q du - Q dc :=
    (intervalIntegral.integral_interval_sub_left (hfc.intervalIntegrable _ _)
      (hfc.intervalIntegrable _ _)).symm
  have hQL : Q du ≤ Q dL := by
    have h1 : Q dL = ∫ x in dL..(δ 0), (Pset - P x) := by
      simp only [hQdef]
      rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      congr 1; ext x; ring
    rw [h1]; exact hleft
  have hfl := fault_phase hτ hmp hpf hT h hfault hstart (hdc.trans_lt hdu)
  obtain ⟨hωT, hωT', hδT, hδT'⟩ := hfl T ⟨hT, le_rfl⟩
  have hδTc : δ T ≤ dc := hδT'.trans hdc
  have hωTu : τ * ω T ≤ uc := by
    refine le_trans ?_ huc
    calc τ * ω T ≤ τ * (mp * (Pset - pf) * (1 - Real.exp (-T / τ))) :=
          mul_le_mul_of_nonneg_left hωT' hτ.le
      _ = _ := by ring
  have h0u : δ 0 < du := hδT.trans_lt (hδTc.trans_lt hdu)
  have hstrict : StrictMonoOn Q (Icc (δ 0) du) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hQc.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hQ x).deriv]
    linarith [hgt x hx]
  -- the criterion still holds at some `e` just below `du`
  obtain ⟨e, he1, he2, hecrit⟩ : ∃ e, dc < e ∧ e < du ∧
      uc ^ 2 < (e - dc) ^ 2 + 2 * τ * mp * (Q e - Q dc) := by
    have hcont : Continuous fun e => (e - dc) ^ 2 + 2 * τ * mp * (Q e - Q dc) := by fun_prop
    rw [harea] at hcrit
    have h1 : ∀ᶠ e in 𝓝[<] du, uc ^ 2 < (e - dc) ^ 2 + 2 * τ * mp * (Q e - Q dc) :=
      (hcont.continuousAt.eventually (lt_mem_nhds hcrit)).filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ e in 𝓝[<] du, dc < e :=
      (eventually_gt_nhds hdu).filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ e in 𝓝[<] du, e < du := eventually_mem_nhdsWithin
    obtain ⟨e, h4, h5, h6⟩ := (h1.and (h2.and h3)).exists
    exact ⟨e, h5, h6, h4⟩
  have hpost : PostFault τ mp Pset P T δ ω :=
    { cont_angle := h.cont_angle.mono (Ici_subset_Ici.mpr hT)
      cont_rate := h.cont_rate.mono (Ici_subset_Ici.mpr hT)
      angle := fun t ht => h.angle t (hT.trans_lt ht)
      rate := h.post }
  obtain ⟨t2, ht2, hswing, hK⟩ := hpost.first_swing hτ hmp hPc hQ hset.ge
    (fun x hx => hgt x ⟨hx.1, hx.2.trans_lt he2⟩) hδT (hδTc.trans he1.le) hωT (by
      have h1 : (τ * ω T) ^ 2 ≤ uc ^ 2 := pow_le_pow_left₀ (mul_nonneg hτ.le hωT) hωTu 2
      have h2 : (e - dc) ^ 2 ≤ (e - δ T) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h3 : Q (δ T) ≤ Q dc := hstrict.monotoneOn ⟨hδT, (hδTc.trans_lt hdu).le⟩
        ⟨hδT.trans hδTc, hdu.le⟩ hδTc
      have h4 : 0 < 2 * τ * mp := by positivity
      nlinarith)
  have ht2in := hswing t2 ⟨ht2, le_rfl⟩
  obtain ⟨hall, hlim1, hlim2⟩ := (hpost.restart ht2).settle hτ hmp hPc hQ hlt hgt hQL
    ⟨hdL.trans (hstart.trans_le ht2in.1), ht2in.2.trans_lt he2⟩ (by
      have h1 : Q e < Q du := hstrict ⟨ht2in.1.trans ht2in.2, he2.le⟩ ⟨h0u.le, le_rfl⟩ he2
      have h4 : 0 < 2 * τ * mp := by positivity
      nlinarith)
  refine ⟨fun t ht => ?_, hlim1, hlim2⟩
  rcases le_total t T with htT | htT
  · obtain ⟨_, _, h3, h4⟩ := hfl t ⟨ht, htT⟩
    refine ⟨hdL.trans (hstart.trans_le h3), lt_of_le_of_lt h4 (lt_of_le_of_lt ?_ (hdc.trans_lt hdu))⟩
    have hW : 0 ≤ mp * (Pset - pf) := mul_nonneg hmp.le (by linarith)
    linarith [mul_le_mul_of_nonneg_left (lag_mono hτ ht htT) hW]
  · rcases le_total t t2 with htt | htt
    · have := hswing t ⟨htT, htt⟩
      exact ⟨hdL.trans (hstart.trans_le this.1), this.2.trans_lt he2⟩
    · exact hall t htt

end DroopMicrogrid.ClearingTime

#print axioms DroopMicrogrid.ClearingTime.FaultRide.resync
