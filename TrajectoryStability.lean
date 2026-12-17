import Mathlib.Tactic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Basic
import ProjectiveCertificate
import SecondOrderCertificate
import LossyRingCertificate
import FiveBusLossySOS
import ThreeMachineLossySOS

/-!
# Machine-Checked Forward Invariance & Asymptotic Convergence in Lean 4

Closes the ODE trust boundary for both Benchmark 1 (`DroopMicrogrid.Benchmark3Bus`)
and Benchmark 2 (`DroopMicrogrid.SecondOrder`).

Given ANY differentiable trajectory `φ = (φ₁, φ₂) : ℝ → ℝ × ℝ` solving the exact
nonlinear trigonometric ODE on `[0, ∞)` with `φ(0) ∈ Ω_c`:
  1. **Forward invariance**: `∀ t ≥ 0, φ t ∈ Ω_c` (and hence `φ t ∈ S` for all `t ≥ 0`).
  2. **Asymptotic convergence**: `Filter.Tendsto φ Filter.atTop (nhds x*)`.

**ZERO `sorry`s, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.**
-/

namespace DroopMicrogrid.TrajectoryStability

open Filter Topology

section AbstractLyapunovGeneral

variable {X : Type*} [MetricSpace X]
variable {V L Vdot : X → ℝ}
variable {x_eq : X} {c κ : ℝ} {inOmega : X → Prop}

/-- Forward invariance of `inOmega` along any differentiable ODE solution in any metric space `X`. -/
theorem forward_invariant_metric
    (hc : 0 < c)
    (h_closed : IsClosed {p : X | inOmega p})
    (h_iff : ∀ p, inOmega p ↔ 0 < L p ∧ V p ≤ c)
    (h_L_cont : Continuous L)
    (h_V_cont : ContinuousOn V {p | 0 < L p})
    (h_eq_zero : V x_eq = 0)
    (h_lie_neg : ∀ p, inOmega p → p ≠ x_eq → Vdot p < 0)
    (φ : ℝ → X)
    (h_cont : Continuous φ)
    (h_chain : ∀ t, 0 ≤ t → inOmega (φ t) → HasDerivAt (fun s => V (φ s)) (Vdot (φ t)) t)
    (h0 : inOmega (φ 0)) :
    ∀ t : ℝ, 0 ≤ t → inOmega (φ t) := by
  by_contra h_not
  push_neg at h_not
  obtain ⟨t1, ht1_nonneg, ht1_out⟩ := h_not
  let E : Set ℝ := {t : ℝ | 0 ≤ t ∧ ¬ inOmega (φ t)}
  have hE_ne : E.Nonempty := ⟨t1, ht1_nonneg, ht1_out⟩
  have hE_bdd : BddBelow E := ⟨0, fun _ ht => ht.1⟩
  let T := sInf E
  have hT_nonneg : 0 ≤ T := le_csInf hE_ne (fun _ ht => ht.1)
  have h_before : ∀ t, 0 ≤ t → t < T → inOmega (φ t) := by
    intro t ht_nn ht_lt
    by_contra h_out
    exact not_lt.mpr (csInf_le hE_bdd ⟨ht_nn, h_out⟩) ht_lt
  have hT_in : inOmega (φ T) := by
    by_cases hT0 : T = 0
    · rw [hT0]; exact h0
    · have hT_pos : 0 < T := lt_of_le_of_ne hT_nonneg (Ne.symm hT0)
      have h_mem : φ T ∈ closure (φ '' Set.Ico 0 T) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp h_cont.continuousAt ε hε
        let s := max 0 (T - δ / 2)
        have hs_lt : s < T := by
          simp only [s, max_lt_iff]
          exact ⟨hT_pos, by linarith⟩
        have hs_nn : 0 ≤ s := le_max_left _ _
        refine ⟨φ s, ⟨s, ⟨hs_nn, hs_lt⟩, rfl⟩, ?_⟩
        rw [dist_comm]
        apply hδ
        rw [Real.dist_eq]
        have h1 : T - δ / 2 ≤ s := le_max_right _ _
        rw [abs_of_nonpos (by linarith)]
        linarith
      have h_sub : φ '' Set.Ico 0 T ⊆ {p | inOmega p} := by
        rintro _ ⟨s, ⟨hs_nn, hs_lt⟩, rfl⟩
        exact h_before s hs_nn hs_lt
      exact h_closed.closure_subset_iff.mpr h_sub h_mem
  have ⟨hLT_pos, hVT_le⟩ := (h_iff (φ T)).mp hT_in
  have h_extend : ∃ δ > 0, ∀ t, T ≤ t → t < T + δ → inOmega (φ t) := by
    have hL_ev : ∀ᶠ t in 𝓝 T, 0 < L (φ t) :=
      (h_L_cont.comp h_cont).continuousAt.eventually (Ioi_mem_nhds hLT_pos)
    rcases lt_or_eq_of_le hVT_le with hVT_lt | hVT_eq
    · have hV_cont_at : ContinuousAt (fun s => V (φ s)) T :=
        (h_V_cont.continuousAt ((isOpen_lt continuous_const h_L_cont).mem_nhds hLT_pos)).comp
          h_cont.continuousAt
      have hV_ev : ∀ᶠ t in 𝓝 T, V (φ t) < c :=
        hV_cont_at.eventually (Iio_mem_nhds hVT_lt)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hL_ev.and hV_ev)
      refine ⟨δ, hδ_pos, fun t hTt ht_lt => ?_⟩
      have hdist : dist t T < δ := by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
      have ⟨hLt, hVt⟩ := hδ hdist
      exact (h_iff (φ t)).mpr ⟨hLt, le_of_lt hVt⟩
    · have hne : φ T ≠ x_eq := by
        intro heq; rw [heq, h_eq_zero] at hVT_eq; linarith
      have hderiv_neg : Vdot (φ T) < 0 := h_lie_neg (φ T) hT_in hne
      have hderiv := h_chain T hT_nonneg hT_in
      have h_slope := hderiv.tendsto_slope_zero_right
      have h_neg_slope : ∀ᶠ h in 𝓝[>] (0 : ℝ),
          h⁻¹ * (V (φ (T + h)) - V (φ T)) < 0 :=
        h_slope.eventually (Iio_mem_nhds hderiv_neg)
      rw [eventually_nhdsWithin_iff] at h_neg_slope
      obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.eventually_nhds_iff.mp h_neg_slope
      obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.eventually_nhds_iff.mp hL_ev
      refine ⟨min δ1 δ2, lt_min hδ1_pos hδ2_pos, fun t hTt ht_lt => ?_⟩
      by_cases hteq : t = T
      · rw [hteq]; exact hT_in
      · have ht_gt : T < t := lt_of_le_of_ne hTt (Ne.symm hteq)
        have hdist2 : dist t T < δ2 := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]
          exact lt_of_lt_of_le (by linarith) (min_le_right _ _)
        have hLt : 0 < L (φ t) := hδ2 hdist2
        have hdist1 : dist (t - T) 0 < δ1 := by
          rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
          exact lt_of_lt_of_le (by linarith) (min_le_left _ _)
        have hslope_t : (t - T)⁻¹ * (V (φ (T + (t - T))) - V (φ T)) < 0 :=
          hδ1 hdist1 (sub_pos.mpr ht_gt)
        have hdiff_neg : V (φ t) - V (φ T) < 0 := by
          have hinv_pos : 0 < (t - T)⁻¹ := inv_pos.mpr (sub_pos.mpr ht_gt)
          have htmp : V (φ (T + (t - T))) - V (φ T) < 0 :=
            ((mul_neg_iff.mp hslope_t).resolve_right
              (fun h => not_lt.mpr (le_of_lt hinv_pos) h.1)).2
          simpa [add_sub_cancel] using htmp
        exact (h_iff (φ t)).mpr ⟨hLt, by linarith⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := h_extend
  have hle : T + δ ≤ T := by
    apply le_csInf hE_ne
    intro t ht
    by_contra h_lt
    push_neg at h_lt
    have hTt : T ≤ t := csInf_le hE_bdd ht
    exact ht.2 (hδ t hTt h_lt)
  linarith

/-- Asymptotic convergence `φ(t) → x_eq` as `t → ∞` in any metric space `X`
    from strict Lyapunov decay on compact `Ω_c` with quadratic coercivity `κ * dist p x_eq ^ 2 ≤ V p`. -/
theorem asymptotic_convergence_metric
    (h_compact : IsCompact {p : X | inOmega p})
    (h_iff : ∀ p, inOmega p ↔ 0 < L p ∧ V p ≤ c)
    (h_V_cont : ContinuousOn V {p | 0 < L p})
    (h_Vdot_cont : ContinuousOn Vdot {p | inOmega p})
    (h_eq_zero : V x_eq = 0)
    (h_V_nonneg : ∀ p, inOmega p → 0 ≤ V p)
    (h_V_coercive : 0 < κ ∧ ∀ p, inOmega p → κ * dist p x_eq ^ 2 ≤ V p)
    (h_lie_neg : ∀ p, inOmega p → p ≠ x_eq → Vdot p < 0)
    (φ : ℝ → X)
    (h_inv : ∀ t, 0 ≤ t → inOmega (φ t))
    (h_chain : ∀ t, 0 ≤ t → inOmega (φ t) → HasDerivAt (fun s => V (φ s)) (Vdot (φ t)) t) :
    Tendsto φ atTop (nhds x_eq) := by
  let g : ℝ → ℝ := fun t => V (φ t)
  have hg_nonneg : ∀ t, 0 ≤ t → 0 ≤ g t := fun t ht => h_V_nonneg (φ t) (h_inv t ht)
  have hg_deriv : ∀ t, 0 ≤ t → HasDerivAt g (Vdot (φ t)) t :=
    fun t ht => h_chain t ht (h_inv t ht)
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hg_cont
    · intro t ht; rw [interior_Ici] at ht
      exact (hg_deriv t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      by_cases heq : φ t = x_eq
      · have hmin : IsLocalMin g t := by
          refine Filter.eventually_of_mem (Ioi_mem_nhds ht) (fun s hs => ?_)
          change g t ≤ g s
          have hgt : g t = 0 := by simp only [g, heq, h_eq_zero]
          rw [hgt]; exact hg_nonneg s (le_of_lt hs)
        exact le_of_eq hmin.deriv_eq_zero
      · rw [(hg_deriv t (le_of_lt ht)).deriv]
        exact le_of_lt (h_lie_neg (φ t) (h_inv t (le_of_lt ht)) heq)
  have hg_tendsto_zero : Tendsto g atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra h_not
    push_neg at h_not
    have h_all_ge : ∀ t, 0 ≤ t → ε ≤ g t := by
      intro t ht
      by_contra h_lt
      push_neg at h_lt
      obtain ⟨N, hN_ge, hN_dist⟩ := h_not t
      have hN_nn : 0 ≤ N := le_trans ht hN_ge
      have hgN_le : g N ≤ g t := hg_anti ht hN_nn hN_ge
      have hgN_nn : 0 ≤ g N := hg_nonneg N hN_nn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hgN_nn] at hN_dist
      linarith
    let K : Set X := {p | inOmega p ∧ ε ≤ V p}
    have hK_sub : K ⊆ {p | inOmega p} := fun _ hp => hp.1
    have hK_closed : IsClosed K := by
      have hV_cont_Om : ContinuousOn V {p | inOmega p} :=
        h_V_cont.mono (fun p hp => ((h_iff p).mp hp).1)
      have h_pre := hV_cont_Om.preimage_isClosed_of_isClosed h_compact.isClosed (isClosed_Ici (a := ε))
      simpa [K, Set.preimage, Set.mem_Ici] using h_pre
    have hK_compact : IsCompact K := h_compact.of_isClosed_subset hK_closed hK_sub
    have hK_ne : K.Nonempty := ⟨φ 0, h_inv 0 (le_refl 0), h_all_ge 0 (le_refl 0)⟩
    obtain ⟨p_max, hp_max_K, hp_max⟩ :=
      hK_compact.exists_isMaxOn hK_ne (h_Vdot_cont.mono hK_sub)
    have hp_max_ne : p_max ≠ x_eq := by
      intro heq; have := hp_max_K.2; rw [heq, h_eq_zero] at this; linarith
    have h_max_neg : Vdot p_max < 0 := h_lie_neg p_max hp_max_K.1 hp_max_ne
    let η : ℝ := -Vdot p_max
    have hη_pos : 0 < η := neg_pos.mpr h_max_neg
    let h : ℝ → ℝ := fun t => g t + η * t
    have hh_deriv : ∀ t, 0 ≤ t → HasDerivAt h (Vdot (φ t) + η) t := by
      intro t ht
      have h1 := hg_deriv t ht
      have h2 : HasDerivAt (fun s => η * s) η t := by
        simpa using (hasDerivAt_id t).const_mul η
      exact h1.add h2
    have hh_anti : AntitoneOn h (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => by rw [interior_Ici] at ht; exact (hh_deriv t (le_of_lt ht)).differentiableAt.differentiableWithinAt)
      intro t ht; rw [interior_Ici] at ht
      rw [(hh_deriv t (le_of_lt ht)).deriv]
      have hφt_K : φ t ∈ K := ⟨h_inv t (le_of_lt ht), h_all_ge t (le_of_lt ht)⟩
      have hle : Vdot (φ t) ≤ Vdot p_max := hp_max hφt_K
      dsimp only [η]; linarith
    let t_star : ℝ := (g 0 + 1) / η
    have ht_star_pos : 0 < t_star := div_pos (by linarith [hg_nonneg 0 (le_refl 0)]) hη_pos
    have h_ineq : h t_star ≤ h 0 := hh_anti Set.left_mem_Ici (le_of_lt ht_star_pos) (le_of_lt ht_star_pos)
    have h_eval : η * t_star = g 0 + 1 := mul_div_cancel₀ _ (ne_of_gt hη_pos)
    have hg_neg : g t_star ≤ -1 := by
      simp only [h, mul_zero, add_zero] at h_ineq
      linarith
    linarith [hg_nonneg t_star (le_of_lt ht_star_pos)]
  rw [Metric.tendsto_atTop] at hg_tendsto_zero ⊢
  intro ε hε
  obtain ⟨hκ_pos, h_coerc⟩ := h_V_coercive
  obtain ⟨N, hN⟩ := hg_tendsto_zero (κ * ε ^ 2) (by positivity)
  refine ⟨max N 0, fun t ht => ?_⟩
  have ht_nn : 0 ≤ t := le_trans (le_max_right N 0) ht
  have ht_N : N ≤ t := le_trans (le_max_left N 0) ht
  have hg_lt : g t < κ * ε ^ 2 := by
    have := hN t ht_N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nonneg t ht_nn)] at this
    exact this
  have hdist_sq : dist (φ t) x_eq ^ 2 < ε ^ 2 := by
    have h1 := h_coerc (φ t) (h_inv t ht_nn)
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (le_of_lt hε) hdist_sq

end AbstractLyapunovGeneral

section AbstractLyapunov

variable {V L Vdot : ℝ × ℝ → ℝ}
variable {x_eq : ℝ × ℝ} {c κ : ℝ} {inOmega : ℝ × ℝ → Prop}

/-- Forward invariance of `inOmega` along any differentiable ODE solution in any metric space `X`. -/
theorem forward_invariant_of_strict_decay
    (hc : 0 < c)
    (h_closed : IsClosed {p : ℝ × ℝ | inOmega p})
    (h_iff : ∀ p, inOmega p ↔ 0 < L p ∧ V p ≤ c)
    (h_L_cont : Continuous L)
    (h_V_cont : ContinuousOn V {p | 0 < L p})
    (h_eq_zero : V x_eq = 0)
    (h_lie_neg : ∀ p, inOmega p → p ≠ x_eq → Vdot p < 0)
    (φ : ℝ → ℝ × ℝ)
    (h_cont : Continuous φ)
    (h_chain : ∀ t, 0 ≤ t → inOmega (φ t) → HasDerivAt (fun s => V (φ s)) (Vdot (φ t)) t)
    (h0 : inOmega (φ 0)) :
    ∀ t : ℝ, 0 ≤ t → inOmega (φ t) := by
  by_contra h_not
  push_neg at h_not
  obtain ⟨t1, ht1_nonneg, ht1_out⟩ := h_not
  let E : Set ℝ := {t : ℝ | 0 ≤ t ∧ ¬ inOmega (φ t)}
  have hE_ne : E.Nonempty := ⟨t1, ht1_nonneg, ht1_out⟩
  have hE_bdd : BddBelow E := ⟨0, fun _ ht => ht.1⟩
  let T := sInf E
  have hT_nonneg : 0 ≤ T := le_csInf hE_ne (fun _ ht => ht.1)
  have h_before : ∀ t, 0 ≤ t → t < T → inOmega (φ t) := by
    intro t ht_nn ht_lt
    by_contra h_out
    exact not_lt.mpr (csInf_le hE_bdd ⟨ht_nn, h_out⟩) ht_lt
  have hT_in : inOmega (φ T) := by
    by_cases hT0 : T = 0
    · rw [hT0]; exact h0
    · have hT_pos : 0 < T := lt_of_le_of_ne hT_nonneg (Ne.symm hT0)
      have h_mem : φ T ∈ closure (φ '' Set.Ico 0 T) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp h_cont.continuousAt ε hε
        let s := max 0 (T - δ / 2)
        have hs_lt : s < T := by
          simp only [s, max_lt_iff]
          exact ⟨hT_pos, by linarith⟩
        have hs_nn : 0 ≤ s := le_max_left _ _
        refine ⟨φ s, ⟨s, ⟨hs_nn, hs_lt⟩, rfl⟩, ?_⟩
        rw [dist_comm]
        apply hδ
        rw [Real.dist_eq]
        have h1 : T - δ / 2 ≤ s := le_max_right _ _
        rw [abs_of_nonpos (by linarith)]
        linarith
      have h_sub : φ '' Set.Ico 0 T ⊆ {p | inOmega p} := by
        rintro _ ⟨s, ⟨hs_nn, hs_lt⟩, rfl⟩
        exact h_before s hs_nn hs_lt
      exact h_closed.closure_subset_iff.mpr h_sub h_mem
  have ⟨hLT_pos, hVT_le⟩ := (h_iff (φ T)).mp hT_in
  have h_extend : ∃ δ > 0, ∀ t, T ≤ t → t < T + δ → inOmega (φ t) := by
    have hL_ev : ∀ᶠ t in 𝓝 T, 0 < L (φ t) :=
      (h_L_cont.comp h_cont).continuousAt.eventually (Ioi_mem_nhds hLT_pos)
    rcases lt_or_eq_of_le hVT_le with hVT_lt | hVT_eq
    · have hV_cont_at : ContinuousAt (fun s => V (φ s)) T :=
        (h_V_cont.continuousAt ((isOpen_lt continuous_const h_L_cont).mem_nhds hLT_pos)).comp
          h_cont.continuousAt
      have hV_ev : ∀ᶠ t in 𝓝 T, V (φ t) < c :=
        hV_cont_at.eventually (Iio_mem_nhds hVT_lt)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hL_ev.and hV_ev)
      refine ⟨δ, hδ_pos, fun t hTt ht_lt => ?_⟩
      have hdist : dist t T < δ := by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
      have ⟨hLt, hVt⟩ := hδ hdist
      exact (h_iff (φ t)).mpr ⟨hLt, le_of_lt hVt⟩
    · have hne : φ T ≠ x_eq := by
        intro heq; rw [heq, h_eq_zero] at hVT_eq; linarith
      have hderiv_neg : Vdot (φ T) < 0 := h_lie_neg (φ T) hT_in hne
      have hderiv := h_chain T hT_nonneg hT_in
      have h_slope := hderiv.tendsto_slope_zero_right
      have h_neg_slope : ∀ᶠ h in 𝓝[>] (0 : ℝ),
          h⁻¹ * (V (φ (T + h)) - V (φ T)) < 0 :=
        h_slope.eventually (Iio_mem_nhds hderiv_neg)
      rw [eventually_nhdsWithin_iff] at h_neg_slope
      obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.eventually_nhds_iff.mp h_neg_slope
      obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.eventually_nhds_iff.mp hL_ev
      refine ⟨min δ1 δ2, lt_min hδ1_pos hδ2_pos, fun t hTt ht_lt => ?_⟩
      by_cases hteq : t = T
      · rw [hteq]; exact hT_in
      · have ht_gt : T < t := lt_of_le_of_ne hTt (Ne.symm hteq)
        have hdist2 : dist t T < δ2 := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]
          exact lt_of_lt_of_le (by linarith) (min_le_right _ _)
        have hLt : 0 < L (φ t) := hδ2 hdist2
        have hdist1 : dist (t - T) 0 < δ1 := by
          rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
          exact lt_of_lt_of_le (by linarith) (min_le_left _ _)
        have hslope_t : (t - T)⁻¹ * (V (φ (T + (t - T))) - V (φ T)) < 0 :=
          hδ1 hdist1 (sub_pos.mpr ht_gt)
        have hdiff_neg : V (φ t) - V (φ T) < 0 := by
          have hinv_pos : 0 < (t - T)⁻¹ := inv_pos.mpr (sub_pos.mpr ht_gt)
          have htmp : V (φ (T + (t - T))) - V (φ T) < 0 :=
            ((mul_neg_iff.mp hslope_t).resolve_right
              (fun h => not_lt.mpr (le_of_lt hinv_pos) h.1)).2
          simpa [add_sub_cancel] using htmp
        exact (h_iff (φ t)).mpr ⟨hLt, by linarith⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := h_extend
  have hle : T + δ ≤ T := by
    apply le_csInf hE_ne
    intro t ht
    by_contra h_lt
    push_neg at h_lt
    have hTt : T ≤ t := csInf_le hE_bdd ht
    exact ht.2 (hδ t hTt h_lt)
  linarith


/-- Asymptotic convergence `φ(t) → x_eq` as `t → ∞` from strict Lyapunov decay on compact `Ω_c`. -/
theorem asymptotic_convergence_of_strict_decay
    (h_compact : IsCompact {p : ℝ × ℝ | inOmega p})
    (h_iff : ∀ p, inOmega p ↔ 0 < L p ∧ V p ≤ c)
    (h_V_cont : ContinuousOn V {p | 0 < L p})
    (h_Vdot_cont : ContinuousOn Vdot {p | inOmega p})
    (h_eq_zero : V x_eq = 0)
    (h_V_nonneg : ∀ p, inOmega p → 0 ≤ V p)
    (h_V_coercive : 0 < κ ∧ ∀ p, inOmega p → κ * ((p.1 - x_eq.1) ^ 2 + (p.2 - x_eq.2) ^ 2) ≤ V p)
    (h_lie_neg : ∀ p, inOmega p → p ≠ x_eq → Vdot p < 0)
    (φ : ℝ → ℝ × ℝ)
    (h_inv : ∀ t, 0 ≤ t → inOmega (φ t))
    (h_chain : ∀ t, 0 ≤ t → inOmega (φ t) → HasDerivAt (fun s => V (φ s)) (Vdot (φ t)) t) :
    Tendsto φ atTop (nhds x_eq) := by
  let g : ℝ → ℝ := fun t => V (φ t)
  have hg_nonneg : ∀ t, 0 ≤ t → 0 ≤ g t := fun t ht => h_V_nonneg (φ t) (h_inv t ht)
  have hg_deriv : ∀ t, 0 ≤ t → HasDerivAt g (Vdot (φ t)) t :=
    fun t ht => h_chain t ht (h_inv t ht)
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hg_cont
    · intro t ht; rw [interior_Ici] at ht
      exact (hg_deriv t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      by_cases heq : φ t = x_eq
      · have hmin : IsLocalMin g t := by
          refine Filter.eventually_of_mem (Ioi_mem_nhds ht) (fun s hs => ?_)
          change g t ≤ g s
          have hgt : g t = 0 := by simp only [g, heq, h_eq_zero]
          rw [hgt]; exact hg_nonneg s (le_of_lt hs)
        exact le_of_eq hmin.deriv_eq_zero
      · rw [(hg_deriv t (le_of_lt ht)).deriv]
        exact le_of_lt (h_lie_neg (φ t) (h_inv t (le_of_lt ht)) heq)
  have hg_tendsto_zero : Tendsto g atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra h_not
    push_neg at h_not
    have h_all_ge : ∀ t, 0 ≤ t → ε ≤ g t := by
      intro t ht
      by_contra h_lt
      push_neg at h_lt
      obtain ⟨N, hN_ge, hN_dist⟩ := h_not t
      have hN_nn : 0 ≤ N := le_trans ht hN_ge
      have hgN_le : g N ≤ g t := hg_anti ht hN_nn hN_ge
      have hgN_nn : 0 ≤ g N := hg_nonneg N hN_nn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hgN_nn] at hN_dist
      linarith
    let K : Set (ℝ × ℝ) := {p | inOmega p ∧ ε ≤ V p}
    have hK_sub : K ⊆ {p | inOmega p} := fun _ hp => hp.1
    have hK_closed : IsClosed K := by
      have hV_cont_Om : ContinuousOn V {p | inOmega p} :=
        h_V_cont.mono (fun p hp => ((h_iff p).mp hp).1)
      have h_pre := hV_cont_Om.preimage_isClosed_of_isClosed h_compact.isClosed (isClosed_Ici (a := ε))
      simpa [K, Set.preimage, Set.mem_Ici] using h_pre
    have hK_compact : IsCompact K := h_compact.of_isClosed_subset hK_closed hK_sub
    have hK_ne : K.Nonempty := ⟨φ 0, h_inv 0 (le_refl 0), h_all_ge 0 (le_refl 0)⟩
    obtain ⟨p_max, hp_max_K, hp_max⟩ :=
      hK_compact.exists_isMaxOn hK_ne (h_Vdot_cont.mono hK_sub)
    have hp_max_ne : p_max ≠ x_eq := by
      intro heq; have := hp_max_K.2; rw [heq, h_eq_zero] at this; linarith
    have h_max_neg : Vdot p_max < 0 := h_lie_neg p_max hp_max_K.1 hp_max_ne
    let η : ℝ := -Vdot p_max
    have hη_pos : 0 < η := neg_pos.mpr h_max_neg
    let h : ℝ → ℝ := fun t => g t + η * t
    have hh_deriv : ∀ t, 0 ≤ t → HasDerivAt h (Vdot (φ t) + η) t := by
      intro t ht
      have h1 := hg_deriv t ht
      have h2 : HasDerivAt (fun s => η * s) η t := by
        simpa using (hasDerivAt_id t).const_mul η
      exact h1.add h2
    have hh_anti : AntitoneOn h (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => by rw [interior_Ici] at ht; exact (hh_deriv t (le_of_lt ht)).differentiableAt.differentiableWithinAt)
      intro t ht; rw [interior_Ici] at ht
      rw [(hh_deriv t (le_of_lt ht)).deriv]
      have hφt_K : φ t ∈ K := ⟨h_inv t (le_of_lt ht), h_all_ge t (le_of_lt ht)⟩
      have hle : Vdot (φ t) ≤ Vdot p_max := hp_max hφt_K
      dsimp only [η]; linarith
    let t_star : ℝ := (g 0 + 1) / η
    have ht_star_pos : 0 < t_star := div_pos (by linarith [hg_nonneg 0 (le_refl 0)]) hη_pos
    have h_ineq : h t_star ≤ h 0 := hh_anti Set.left_mem_Ici (le_of_lt ht_star_pos) (le_of_lt ht_star_pos)
    have h_eval : η * t_star = g 0 + 1 := mul_div_cancel₀ _ (ne_of_gt hη_pos)
    have hg_neg : g t_star ≤ -1 := by
      simp only [h, mul_zero, add_zero] at h_ineq
      linarith
    linarith [hg_nonneg t_star (le_of_lt ht_star_pos)]
  rw [Metric.tendsto_atTop] at hg_tendsto_zero ⊢
  intro ε hε
  obtain ⟨hκ_pos, h_coerc⟩ := h_V_coercive
  obtain ⟨N, hN⟩ := hg_tendsto_zero (κ * ε ^ 2) (by positivity)
  refine ⟨max N 0, fun t ht => ?_⟩
  have ht_nn : 0 ≤ t := le_trans (le_max_right N 0) ht
  have ht_N : N ≤ t := le_trans (le_max_left N 0) ht
  have hg_lt : g t < κ * ε ^ 2 := by
    have := hN t ht_N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nonneg t ht_nn)] at this
    exact this
  have hsq_lt : ((φ t).1 - x_eq.1) ^ 2 + ((φ t).2 - x_eq.2) ^ 2 < ε ^ 2 := by
    have h1 := h_coerc (φ t) (h_inv t ht_nn)
    nlinarith
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  constructor
  · have h1 : ((φ t).1 - x_eq.1) ^ 2 < ε ^ 2 := by nlinarith [sq_nonneg ((φ t).2 - x_eq.2)]
    exact abs_lt_of_sq_lt_sq h1 (le_of_lt hε)
  · have h2 : ((φ t).2 - x_eq.2) ^ 2 < ε ^ 2 := by nlinarith [sq_nonneg ((φ t).1 - x_eq.1)]
    exact abs_lt_of_sq_lt_sq h2 (le_of_lt hε)

end AbstractLyapunov

/-! ### Instantiation 1: Benchmark 1 (3-Bus First-Order Droop Ring) -/

section Benchmark1Traj

open DroopMicrogrid DroopMicrogrid.Benchmark3Bus

private lemma bench1_hasDerivAt_comp {φ : ℝ → ℝ × ℝ} {t : ℝ}
    (hL : 0 < denomL (φ t).1 (φ t).2)
    (h1 : HasDerivAt (fun s => (φ s).1) (f1 benchmarkParams (φ t).1 (φ t).2) t)
    (h2 : HasDerivAt (fun s => (φ s).2) (f2 benchmarkParams (φ t).1 (φ t).2) t) :
    HasDerivAt (fun s => V_proj (φ s).1 (φ s).2)
      (dVdu1 (φ t).1 (φ t).2 * f1 benchmarkParams (φ t).1 (φ t).2 +
       dVdu2 (φ t).1 (φ t).2 * f2 benchmarkParams (φ t).1 (φ t).2) t := by
  have hN : HasDerivAt (fun s => quadN (φ s).1 (φ s).2)
      (((3 / 2 : ℝ) * ((φ t).1 - u1s) - (7 / 10 : ℝ) * ((φ t).2 - u2s)) *
        f1 benchmarkParams (φ t).1 (φ t).2 +
       (-(7 / 10 : ℝ) * ((φ t).1 - u1s) + 3 * ((φ t).2 - u2s)) *
        f2 benchmarkParams (φ t).1 (φ t).2) t := by
    unfold quadN
    have hd1 := h1.sub_const u1s
    have hd2 := h2.sub_const u2s
    have ha := (hd1.pow 2).const_mul (3 / 4 : ℝ)
    have hb := (hd1.const_mul (7 / 10 : ℝ)).mul hd2
    have hc := (hd2.pow 2).const_mul (3 / 2 : ℝ)
    convert (ha.sub hb).add hc using 1; norm_num; ring
  have hD : HasDerivAt (fun s => denomL (φ s).1 (φ s).2)
      (-3 * f1 benchmarkParams (φ t).1 (φ t).2 +
       (1 / 10 : ℝ) * f2 benchmarkParams (φ t).1 (φ t).2) t := by
    unfold denomL
    have hd1 := (h1.sub_const u1s).const_mul (3 : ℝ)
    have hd2 := (h2.sub_const u2s).const_mul (1 / 10 : ℝ)
    convert ((hasDerivAt_const t (1 : ℝ)).sub hd1).add hd2 using 1; ring
  unfold V_proj dVdu1 dVdu2
  convert hN.div hD (ne_of_gt hL) using 1; ring

private lemma bench1_coercive (p : ℝ × ℝ) (h : inOmega p.1 p.2) :
    (1 / 20 : ℝ) * ((p.1 - u1s) ^ 2 + (p.2 - u2s) ^ 2) ≤ V_proj p.1 p.2 := by
  have hSafe := omega_subset_safe h
  unfold inSafePolytope benchmarkParams at hSafe; dsimp at hSafe
  have h1 := abs_le.mp hSafe.1
  have h2 := abs_le.mp hSafe.2.1
  have hL_pos : 0 < denomL p.1 p.2 := by
    have := denom_pos_on_safe (omega_subset_safe h); linarith
  have hL_le : denomL p.1 p.2 ≤ 8 := by
    unfold denomL u1s u2s gmax at *; linarith
  have hQ_ge : (1 / 2 : ℝ) * ((p.1 - u1s) ^ 2 + (p.2 - u2s) ^ 2) ≤ quadN p.1 p.2 := by
    have : quadN p.1 p.2 - (1 / 2 : ℝ) * ((p.1 - u1s) ^ 2 + (p.2 - u2s) ^ 2) =
        (1 / 4 : ℝ) * ((p.1 - u1s) - (7 / 5 : ℝ) * (p.2 - u2s)) ^ 2 +
        (51 / 100 : ℝ) * (p.2 - u2s) ^ 2 := by unfold quadN; ring
    nlinarith [sq_nonneg ((p.1 - u1s) - (7 / 5 : ℝ) * (p.2 - u2s)), sq_nonneg (p.2 - u2s)]
  unfold V_proj
  rw [le_div_iff₀ hL_pos]
  nlinarith [sq_nonneg (p.1 - u1s), sq_nonneg (p.2 - u2s)]

private lemma bench1_omega_closed : IsClosed {p : ℝ × ℝ | inOmega p.1 p.2} := by
  have hc1 : Continuous (fun p : ℝ × ℝ => quadN p.1 p.2) := by unfold quadN; fun_prop
  have hc2 : Continuous (fun p : ℝ × ℝ => c_val * denomL p.1 p.2) := by unfold denomL; fun_prop
  exact isClosed_le hc1 hc2

private lemma bench1_omega_compact : IsCompact {p : ℝ × ℝ | inOmega p.1 p.2} := by
  have hbox : IsCompact (Set.Icc (-gmax) gmax ×ˢ Set.Icc (-gmax) gmax) :=
    isCompact_Icc.prod isCompact_Icc
  refine hbox.of_isClosed_subset bench1_omega_closed (fun p hp => ?_)
  have hSafe := omega_subset_safe hp
  unfold inSafePolytope benchmarkParams at hSafe; dsimp at hSafe
  exact ⟨abs_le.mp hSafe.1, abs_le.mp hSafe.2.1⟩

/-- **Benchmark 1 Forward Invariance & Asymptotic Convergence (Lean 4 Kernel-Verified)**:
    Any ODE solution `φ` of the 3-bus droop ring starting in `Ω_c` remains in `Ω_c ⊆ S`
    for all `t ≥ 0` and converges asymptotically to `u* = (9/10, 1/5)`. -/
private lemma bench1_V_cont :
    ContinuousOn (fun p : ℝ × ℝ => V_proj p.1 p.2) {p | 0 < denomL p.1 p.2} := by
  have hN : Continuous (fun p : ℝ × ℝ => quadN p.1 p.2) := by unfold quadN; fun_prop
  have hL : Continuous (fun p : ℝ × ℝ => denomL p.1 p.2) := by unfold denomL; fun_prop
  exact hN.continuousOn.div hL.continuousOn (fun p hp => ne_of_gt hp)

private lemma bench1_Vdp_cont :
    ContinuousOn
      (fun p : ℝ × ℝ => dVdu1 p.1 p.2 * f1 benchmarkParams p.1 p.2 +
                        dVdu2 p.1 p.2 * f2 benchmarkParams p.1 p.2)
      {p | inOmega p.1 p.2} := by
  have hL : Continuous (fun p : ℝ × ℝ => denomL p.1 p.2) := by unfold denomL; fun_prop
  have hN : Continuous (fun p : ℝ × ℝ => quadN p.1 p.2) := by unfold quadN; fun_prop
  have hL2 : Continuous (fun p : ℝ × ℝ => (denomL p.1 p.2) ^ 2) := hL.pow 2
  have hL_ne : ∀ p ∈ {p : ℝ × ℝ | inOmega p.1 p.2}, (denomL p.1 p.2) ^ 2 ≠ 0 := fun p hp =>
    pow_ne_zero 2 (ne_of_gt ((omega_iff_sublevel p.1 p.2).mp hp).1)
  have hf1 : Continuous (fun p : ℝ × ℝ => f1 benchmarkParams p.1 p.2) := by unfold f1; fun_prop
  have hf2 : Continuous (fun p : ℝ × ℝ => f2 benchmarkParams p.1 p.2) := by unfold f2; fun_prop
  have hd1 : ContinuousOn (fun p : ℝ × ℝ => dVdu1 p.1 p.2) {p | inOmega p.1 p.2} := by
    unfold dVdu1
    have hnum : Continuous (fun p : ℝ × ℝ =>
        denomL p.1 p.2 * ((3 / 2 : ℝ) * (p.1 - u1s) - (7 / 10 : ℝ) * (p.2 - u2s)) +
        3 * quadN p.1 p.2) := (hL.mul (by fun_prop)).add (continuous_const.mul hN)
    exact hnum.continuousOn.div hL2.continuousOn hL_ne
  have hd2 : ContinuousOn (fun p : ℝ × ℝ => dVdu2 p.1 p.2) {p | inOmega p.1 p.2} := by
    unfold dVdu2
    have hnum : Continuous (fun p : ℝ × ℝ =>
        denomL p.1 p.2 * (-(7 / 10 : ℝ) * (p.1 - u1s) + 3 * (p.2 - u2s)) -
        (1 / 10 : ℝ) * quadN p.1 p.2) := (hL.mul (by fun_prop)).sub (continuous_const.mul hN)
    exact hnum.continuousOn.div hL2.continuousOn hL_ne
  exact (hd1.mul hf1.continuousOn).add (hd2.mul hf2.continuousOn)

theorem benchmark1_roa_theorem
    (φ : ℝ → ℝ × ℝ)
    (h_cont : Continuous φ)
    (h_ode1 : ∀ t, 0 ≤ t → inOmega (φ t).1 (φ t).2 → HasDerivAt (fun s => (φ s).1) (f1 benchmarkParams (φ t).1 (φ t).2) t)
    (h_ode2 : ∀ t, 0 ≤ t → inOmega (φ t).1 (φ t).2 → HasDerivAt (fun s => (φ s).2) (f2 benchmarkParams (φ t).1 (φ t).2) t)
    (h0 : inOmega (φ 0).1 (φ 0).2) :
    (∀ t, 0 ≤ t → inOmega (φ t).1 (φ t).2 ∧ inSafePolytope benchmarkParams (φ t).1 (φ t).2) ∧
    Tendsto φ atTop (nhds (u1s, u2s)) := by
  have hL_cont : Continuous (fun p : ℝ × ℝ => denomL p.1 p.2) := by unfold denomL; fun_prop
  have h_lie : ∀ p : ℝ × ℝ, inOmega p.1 p.2 → p ≠ (u1s, u2s) →
      dVdu1 p.1 p.2 * f1 benchmarkParams p.1 p.2 + dVdu2 p.1 p.2 * f2 benchmarkParams p.1 p.2 < 0 := by
    intro p hp hne
    have hne' : p.1 ≠ u1s ∨ p.2 ≠ u2s := by
      by_contra h; push_neg at h; exact hne (Prod.ext h.1 h.2)
    rw [lie_eq_vdotNum_div]
    have hL : (0 : ℝ) < denomL p.1 p.2 := ((omega_iff_sublevel p.1 p.2).mp hp).1
    exact div_neg_of_neg_of_pos (lie_deriv_neg hp hne') (sq_pos_of_pos hL)
  have h_chain : ∀ t, 0 ≤ t → inOmega (φ t).1 (φ t).2 →
      HasDerivAt (fun s => V_proj (φ s).1 (φ s).2)
        (dVdu1 (φ t).1 (φ t).2 * f1 benchmarkParams (φ t).1 (φ t).2 +
         dVdu2 (φ t).1 (φ t).2 * f2 benchmarkParams (φ t).1 (φ t).2) t :=
    fun t ht hΩ => bench1_hasDerivAt_comp ((omega_iff_sublevel _ _).mp hΩ).1 (h_ode1 t ht hΩ) (h_ode2 t ht hΩ)
  have h_inv : ∀ t, 0 ≤ t → inOmega (φ t).1 (φ t).2 :=
    forward_invariant_of_strict_decay
      (V := fun p => V_proj p.1 p.2)
      (L := fun p => denomL p.1 p.2)
      (Vdot := fun p => dVdu1 p.1 p.2 * f1 benchmarkParams p.1 p.2 + dVdu2 p.1 p.2 * f2 benchmarkParams p.1 p.2)
      (inOmega := fun p => inOmega p.1 p.2)
      (x_eq := (u1s, u2s))
      (c := c_val)
      (by norm_num [c_val]) bench1_omega_closed
      (fun p => omega_iff_sublevel p.1 p.2) hL_cont bench1_V_cont V_eq_zero h_lie φ h_cont h_chain h0
  have h_V_nn : ∀ p : ℝ × ℝ, inOmega p.1 p.2 → 0 ≤ V_proj p.1 p.2 := by
    intro p hp
    by_cases heq : p = (u1s, u2s)
    · rw [heq]; exact le_of_eq V_eq_zero.symm
    · have hne' : p.1 ≠ u1s ∨ p.2 ≠ u2s := by
        by_contra h; push_neg at h; exact heq (Prod.ext h.1 h.2)
      exact le_of_lt (V_pos_on_omega hp hne')
  have h_conv : Tendsto φ atTop (nhds (u1s, u2s)) :=
    asymptotic_convergence_of_strict_decay
      (V := fun p => V_proj p.1 p.2)
      (L := fun p => denomL p.1 p.2)
      (Vdot := fun p => dVdu1 p.1 p.2 * f1 benchmarkParams p.1 p.2 + dVdu2 p.1 p.2 * f2 benchmarkParams p.1 p.2)
      (inOmega := fun p => inOmega p.1 p.2)
      (x_eq := (u1s, u2s))
      (c := c_val)
      (κ := (1 / 20 : ℝ))
      bench1_omega_compact
      (fun p => omega_iff_sublevel p.1 p.2) bench1_V_cont bench1_Vdp_cont V_eq_zero h_V_nn
      ⟨by norm_num, bench1_coercive⟩ h_lie φ h_inv h_chain
  exact ⟨fun t ht => ⟨h_inv t ht, omega_subset_safe (h_inv t ht)⟩, h_conv⟩

end Benchmark1Traj

/-! ### Instantiation 2: Benchmark 2 (2-Bus Second-Order Virtual-Inertia Inverter) -/

section Benchmark2Traj

open DroopMicrogrid.SecondOrder

private lemma bench2_hasDerivAt_comp {φ : ℝ → ℝ × ℝ} {t : ℝ}
    (hL : 0 < denomL2 (φ t).1 (φ t).2)
    (h1 : HasDerivAt (fun s => (φ s).1) (f1_2nd (φ t).1 (φ t).2) t)
    (h2 : HasDerivAt (fun s => (φ s).2) (f2_2nd (φ t).1 (φ t).2) t) :
    HasDerivAt (fun s => V2 (φ s).1 (φ s).2)
      (dV2d1 (φ t).1 (φ t).2 * f1_2nd (φ t).1 (φ t).2 +
       dV2d2 (φ t).1 (φ t).2 * f2_2nd (φ t).1 (φ t).2) t := by
  have hN : HasDerivAt (fun s => quadN2 (φ s).1 (φ s).2)
      ((2 * ((φ t).1 - ds) + (7 / 10 : ℝ) * (φ t).2) * f1_2nd (φ t).1 (φ t).2 +
       ((7 / 10 : ℝ) * ((φ t).1 - ds) + (19 / 5 : ℝ) * (φ t).2) * f2_2nd (φ t).1 (φ t).2) t := by
    unfold quadN2
    have hd1 := h1.sub_const ds
    have ha := hd1.pow 2
    have hb := (hd1.const_mul (7 / 10 : ℝ)).mul h2
    have hc := (h2.pow 2).const_mul (19 / 10 : ℝ)
    convert (ha.add hb).add hc using 1; norm_num; ring
  have hD : HasDerivAt (fun s => denomL2 (φ s).1 (φ s).2)
      (-(31 / 10 : ℝ) * f1_2nd (φ t).1 (φ t).2 - (1 / 2 : ℝ) * f2_2nd (φ t).1 (φ t).2) t := by
    unfold denomL2
    have hd1 := (h1.sub_const ds).const_mul (31 / 10 : ℝ)
    have hd2 := h2.const_mul (1 / 2 : ℝ)
    convert ((hasDerivAt_const t (1 : ℝ)).sub hd1).sub hd2 using 1; ring
  unfold V2 dV2d1 dV2d2
  convert hN.div hD (ne_of_gt hL) using 1; ring

private lemma bench2_coercive (p : ℝ × ℝ) (h : inOmega2 p.1 p.2) :
    (1 / 20 : ℝ) * ((p.1 - ds) ^ 2 + (p.2 - 0) ^ 2) ≤ V2 p.1 p.2 := by
  have hSafe := omega2_subset_safe h
  have h1 := abs_le.mp hSafe.1
  have h2 := abs_le.mp hSafe.2
  have hL_pos : 0 < denomL2 p.1 p.2 := by have := omega2_denom_ge h; linarith only [this]
  have hL_le : denomL2 p.1 p.2 ≤ 9 := by
    unfold denomL2 ds gmax2 at *; linarith
  have hQ_ge : (1 / 2 : ℝ) * ((p.1 - ds) ^ 2 + p.2 ^ 2) ≤ quadN2 p.1 p.2 := by
    have : quadN2 p.1 p.2 - (1 / 2 : ℝ) * ((p.1 - ds) ^ 2 + p.2 ^ 2) =
        (1 / 2 : ℝ) * ((p.1 - ds) + (7 / 10 : ℝ) * p.2) ^ 2 +
        (231 / 200 : ℝ) * p.2 ^ 2 := by unfold quadN2; ring
    nlinarith [sq_nonneg ((p.1 - ds) + (7 / 10 : ℝ) * p.2), sq_nonneg p.2]
  unfold V2
  rw [le_div_iff₀ hL_pos]
  simp only [sub_zero]
  nlinarith [sq_nonneg (p.1 - ds), sq_nonneg p.2]

private lemma bench2_omega_closed : IsClosed {p : ℝ × ℝ | inOmega2 p.1 p.2} := by
  have hc1 : Continuous (fun p : ℝ × ℝ => quadN2 p.1 p.2) := by unfold quadN2; fun_prop
  have hc2 : Continuous (fun p : ℝ × ℝ => c2_val * denomL2 p.1 p.2) := by unfold denomL2; fun_prop
  exact isClosed_le hc1 hc2

private lemma bench2_omega_compact : IsCompact {p : ℝ × ℝ | inOmega2 p.1 p.2} := by
  have hbox : IsCompact (Set.Icc (-gmax2) gmax2 ×ˢ Set.Icc (-gmax2) gmax2) :=
    isCompact_Icc.prod isCompact_Icc
  refine hbox.of_isClosed_subset bench2_omega_closed (fun p hp => ?_)
  have hSafe := omega2_subset_safe hp
  exact ⟨abs_le.mp hSafe.1, abs_le.mp hSafe.2⟩

/-- **Benchmark 2 Forward Invariance & Asymptotic Convergence (Lean 4 Kernel-Verified)**:
    Any ODE solution `φ = (δ, ω)` of the second-order virtual-inertia inverter starting
    in `Ω_{c2}` remains in `Ω_{c2} ⊆ S` for all `t ≥ 0` and converges asymptotically to
    `(δ*, ω*) = (9/10, 0)`. -/
private lemma bench2_V_cont :
    ContinuousOn (fun p : ℝ × ℝ => V2 p.1 p.2) {p | 0 < denomL2 p.1 p.2} := by
  have hN : Continuous (fun p : ℝ × ℝ => quadN2 p.1 p.2) := by unfold quadN2; fun_prop
  have hL : Continuous (fun p : ℝ × ℝ => denomL2 p.1 p.2) := by unfold denomL2; fun_prop
  exact hN.continuousOn.div hL.continuousOn (fun p hp => ne_of_gt hp)

private lemma bench2_Vdp_cont :
    ContinuousOn
      (fun p : ℝ × ℝ => dV2d1 p.1 p.2 * f1_2nd p.1 p.2 + dV2d2 p.1 p.2 * f2_2nd p.1 p.2)
      {p | inOmega2 p.1 p.2} := by
  have hL : Continuous (fun p : ℝ × ℝ => denomL2 p.1 p.2) := by unfold denomL2; fun_prop
  have hN : Continuous (fun p : ℝ × ℝ => quadN2 p.1 p.2) := by unfold quadN2; fun_prop
  have hL2 : Continuous (fun p : ℝ × ℝ => (denomL2 p.1 p.2) ^ 2) := hL.pow 2
  have hL_ne : ∀ p ∈ {p : ℝ × ℝ | inOmega2 p.1 p.2}, (denomL2 p.1 p.2) ^ 2 ≠ 0 := fun p hp =>
    pow_ne_zero 2 (ne_of_gt ((omega2_iff_sublevel p.1 p.2).mp hp).1)
  have hf1 : Continuous (fun p : ℝ × ℝ => f1_2nd p.1 p.2) := by unfold f1_2nd; fun_prop
  have hf2 : Continuous (fun p : ℝ × ℝ => f2_2nd p.1 p.2) := by unfold f2_2nd; fun_prop
  have hd1 : ContinuousOn (fun p : ℝ × ℝ => dV2d1 p.1 p.2) {p | inOmega2 p.1 p.2} := by
    unfold dV2d1
    have hnum : Continuous (fun p : ℝ × ℝ =>
        denomL2 p.1 p.2 * (2 * (p.1 - ds) + (7 / 10 : ℝ) * p.2) +
        (31 / 10 : ℝ) * quadN2 p.1 p.2) := (hL.mul (by fun_prop)).add (continuous_const.mul hN)
    exact hnum.continuousOn.div hL2.continuousOn hL_ne
  have hd2 : ContinuousOn (fun p : ℝ × ℝ => dV2d2 p.1 p.2) {p | inOmega2 p.1 p.2} := by
    unfold dV2d2
    have hnum : Continuous (fun p : ℝ × ℝ =>
        denomL2 p.1 p.2 * ((7 / 10 : ℝ) * (p.1 - ds) + (19 / 5 : ℝ) * p.2) +
        (1 / 2 : ℝ) * quadN2 p.1 p.2) := (hL.mul (by fun_prop)).add (continuous_const.mul hN)
    exact hnum.continuousOn.div hL2.continuousOn hL_ne
  exact (hd1.mul hf1.continuousOn).add (hd2.mul hf2.continuousOn)

theorem benchmark2_roa_theorem
    (φ : ℝ → ℝ × ℝ)
    (h_cont : Continuous φ)
    (h_ode1 : ∀ t, 0 ≤ t → inOmega2 (φ t).1 (φ t).2 → HasDerivAt (fun s => (φ s).1) (f1_2nd (φ t).1 (φ t).2) t)
    (h_ode2 : ∀ t, 0 ≤ t → inOmega2 (φ t).1 (φ t).2 → HasDerivAt (fun s => (φ s).2) (f2_2nd (φ t).1 (φ t).2) t)
    (h0 : inOmega2 (φ 0).1 (φ 0).2) :
    (∀ t, 0 ≤ t → inOmega2 (φ t).1 (φ t).2 ∧ inSafeBox2 (φ t).1 (φ t).2) ∧
    Tendsto φ atTop (nhds (ds, 0)) := by
  have hL_cont : Continuous (fun p : ℝ × ℝ => denomL2 p.1 p.2) := by unfold denomL2; fun_prop
  have h_lie : ∀ p : ℝ × ℝ, inOmega2 p.1 p.2 → p ≠ (ds, 0) →
      dV2d1 p.1 p.2 * f1_2nd p.1 p.2 + dV2d2 p.1 p.2 * f2_2nd p.1 p.2 < 0 := by
    intro p hp hne
    have hne' : p.1 ≠ ds ∨ p.2 ≠ 0 := by
      by_contra h; push_neg at h; exact hne (Prod.ext h.1 h.2)
    rw [lie2_eq_vdotNum_div]
    have hL : (0 : ℝ) < denomL2 p.1 p.2 := ((omega2_iff_sublevel p.1 p.2).mp hp).1
    exact div_neg_of_neg_of_pos (lie_deriv_neg_2nd hp hne') (sq_pos_of_pos hL)
  have h_chain : ∀ t, 0 ≤ t → inOmega2 (φ t).1 (φ t).2 →
      HasDerivAt (fun s => V2 (φ s).1 (φ s).2)
        (dV2d1 (φ t).1 (φ t).2 * f1_2nd (φ t).1 (φ t).2 +
         dV2d2 (φ t).1 (φ t).2 * f2_2nd (φ t).1 (φ t).2) t :=
    fun t ht hΩ => bench2_hasDerivAt_comp ((omega2_iff_sublevel _ _).mp hΩ).1 (h_ode1 t ht hΩ) (h_ode2 t ht hΩ)
  have h_inv : ∀ t, 0 ≤ t → inOmega2 (φ t).1 (φ t).2 :=
    forward_invariant_of_strict_decay
      (V := fun p => V2 p.1 p.2)
      (L := fun p => denomL2 p.1 p.2)
      (Vdot := fun p => dV2d1 p.1 p.2 * f1_2nd p.1 p.2 + dV2d2 p.1 p.2 * f2_2nd p.1 p.2)
      (inOmega := fun p => inOmega2 p.1 p.2)
      (x_eq := (ds, 0))
      (c := c2_val)
      (by norm_num [c2_val]) bench2_omega_closed
      (fun p => omega2_iff_sublevel p.1 p.2) hL_cont bench2_V_cont V2_eq_zero h_lie φ h_cont h_chain h0
  have h_V_nn : ∀ p : ℝ × ℝ, inOmega2 p.1 p.2 → 0 ≤ V2 p.1 p.2 := by
    intro p hp
    by_cases heq : p = (ds, 0)
    · rw [heq]; exact le_of_eq V2_eq_zero.symm
    · have hne' : p.1 ≠ ds ∨ p.2 ≠ 0 := by
        by_contra h; push_neg at h; exact heq (Prod.ext h.1 h.2)
      exact le_of_lt (V2_pos_on_omega hp hne')
  have h_conv : Tendsto φ atTop (nhds (ds, 0)) :=
    asymptotic_convergence_of_strict_decay
      (V := fun p => V2 p.1 p.2)
      (L := fun p => denomL2 p.1 p.2)
      (Vdot := fun p => dV2d1 p.1 p.2 * f1_2nd p.1 p.2 + dV2d2 p.1 p.2 * f2_2nd p.1 p.2)
      (inOmega := fun p => inOmega2 p.1 p.2)
      (x_eq := (ds, 0))
      (c := c2_val)
      (κ := (1 / 20 : ℝ))
      bench2_omega_compact
      (fun p => omega2_iff_sublevel p.1 p.2) bench2_V_cont bench2_Vdp_cont V2_eq_zero h_V_nn
      ⟨by norm_num, bench2_coercive⟩ h_lie φ h_inv h_chain
  exact ⟨fun t ht => ⟨h_inv t ht, omega2_subset_safe (h_inv t ht)⟩, h_conv⟩

end Benchmark2Traj

/-! ### Instantiation 3: Benchmark 3 (3-Bus Lossy Heterogeneous Distribution Microgrid Ring) -/

section Benchmark3Traj

open DroopMicrogrid.LossyRing

private lemma bench3_hasDerivAt_comp {φ : ℝ → ℝ × ℝ} {t : ℝ}
    (hL : 0 < denomL3 (φ t).1 (φ t).2)
    (h1 : HasDerivAt (fun s => (φ s).1) (f1_lossy (φ t).1 (φ t).2) t)
    (h2 : HasDerivAt (fun s => (φ s).2) (f2_lossy (φ t).1 (φ t).2) t) :
    HasDerivAt (fun s => V3 (φ s).1 (φ s).2)
      (dV3du1 (φ t).1 (φ t).2 * f1_lossy (φ t).1 (φ t).2 +
       dV3du2 (φ t).1 (φ t).2 * f2_lossy (φ t).1 (φ t).2) t := by
  have hN : HasDerivAt (fun s => quadN3 (φ s).1 (φ s).2)
      ((2 * ((φ t).1 - u1s) - ((φ t).2 - u2s)) * f1_lossy (φ t).1 (φ t).2 +
       (-((φ t).1 - u1s) + (12 / 5 : ℝ) * ((φ t).2 - u2s)) * f2_lossy (φ t).1 (φ t).2) t := by
    unfold quadN3
    have hd1 := h1.sub_const u1s
    have hd2 := h2.sub_const u2s
    convert ((hd1.pow 2).sub (hd1.mul hd2)).add ((hd2.pow 2).const_mul (6 / 5 : ℝ)) using 1
    norm_num; ring
  have hD : HasDerivAt (fun s => denomL3 (φ s).1 (φ s).2)
      (-(7 / 2 : ℝ) * f1_lossy (φ t).1 (φ t).2 + (9 / 10 : ℝ) * f2_lossy (φ t).1 (φ t).2) t := by
    unfold denomL3
    have hd1 := (h1.sub_const u1s).const_mul (7 / 2 : ℝ)
    have hd2 := (h2.sub_const u2s).const_mul (9 / 10 : ℝ)
    convert ((hasDerivAt_const t (1 : ℝ)).sub hd1).add hd2 using 1; ring
  unfold V3 dV3du1 dV3du2
  convert hN.div hD (ne_of_gt hL) using 1; ring

private lemma bench3_coercive (p : ℝ × ℝ) (h : inOmega3 p.1 p.2) :
    (1 / 20 : ℝ) * ((p.1 - u1s) ^ 2 + (p.2 - u2s) ^ 2) ≤ V3 p.1 p.2 := by
  have hSafe := omega3_subset_safe h
  have h1 := abs_le.mp hSafe.1
  have h2 := abs_le.mp hSafe.2.1
  have hL_pos : 0 < denomL3 p.1 p.2 := by have := omega3_denom_ge h; linarith
  have hL_le : denomL3 p.1 p.2 ≤ 10 := by
    unfold denomL3 u1s u2s gmax3 at *; linarith
  have hQ_ge : (1 / 2 : ℝ) * ((p.1 - u1s) ^ 2 + (p.2 - u2s) ^ 2) ≤ quadN3 p.1 p.2 := by
    have : quadN3 p.1 p.2 - (1 / 2 : ℝ) * ((p.1 - u1s) ^ 2 + (p.2 - u2s) ^ 2) =
        (1 / 2 : ℝ) * ((p.1 - u1s) - (p.2 - u2s)) ^ 2 + (1 / 5 : ℝ) * (p.2 - u2s) ^ 2 := by
      unfold quadN3; ring
    nlinarith [sq_nonneg ((p.1 - u1s) - (p.2 - u2s)), sq_nonneg (p.2 - u2s)]
  unfold V3
  rw [le_div_iff₀ hL_pos]
  nlinarith [sq_nonneg (p.1 - u1s), sq_nonneg (p.2 - u2s)]

private lemma bench3_omega_closed : IsClosed {p : ℝ × ℝ | inOmega3 p.1 p.2} := by
  have hc1 : Continuous (fun p : ℝ × ℝ => quadN3 p.1 p.2) := by unfold quadN3; fun_prop
  have hc2 : Continuous (fun p : ℝ × ℝ => c3_val * denomL3 p.1 p.2) := by unfold denomL3; fun_prop
  exact isClosed_le hc1 hc2

private lemma bench3_omega_compact : IsCompact {p : ℝ × ℝ | inOmega3 p.1 p.2} := by
  have hbox : IsCompact (Set.Icc (-gmax3) gmax3 ×ˢ Set.Icc (-gmax3) gmax3) :=
    isCompact_Icc.prod isCompact_Icc
  refine hbox.of_isClosed_subset bench3_omega_closed (fun p hp => ?_)
  have hSafe := omega3_subset_safe hp
  exact ⟨abs_le.mp hSafe.1, abs_le.mp hSafe.2.1⟩

private lemma bench3_V_cont :
    ContinuousOn (fun p : ℝ × ℝ => V3 p.1 p.2) {p | 0 < denomL3 p.1 p.2} := by
  have hN : Continuous (fun p : ℝ × ℝ => quadN3 p.1 p.2) := by unfold quadN3; fun_prop
  have hL : Continuous (fun p : ℝ × ℝ => denomL3 p.1 p.2) := by unfold denomL3; fun_prop
  exact hN.continuousOn.div hL.continuousOn (fun p hp => ne_of_gt hp)

private lemma bench3_Vdp_cont :
    ContinuousOn
      (fun p : ℝ × ℝ => dV3du1 p.1 p.2 * f1_lossy p.1 p.2 + dV3du2 p.1 p.2 * f2_lossy p.1 p.2)
      {p | inOmega3 p.1 p.2} := by
  have hL : Continuous (fun p : ℝ × ℝ => denomL3 p.1 p.2) := by unfold denomL3; fun_prop
  have hN : Continuous (fun p : ℝ × ℝ => quadN3 p.1 p.2) := by unfold quadN3; fun_prop
  have hL2 : Continuous (fun p : ℝ × ℝ => (denomL3 p.1 p.2) ^ 2) := hL.pow 2
  have hL_ne : ∀ p ∈ {p : ℝ × ℝ | inOmega3 p.1 p.2}, (denomL3 p.1 p.2) ^ 2 ≠ 0 := fun p hp =>
    pow_ne_zero 2 (ne_of_gt ((omega3_iff_sublevel p.1 p.2).mp hp).1)
  have hf1 : Continuous (fun p : ℝ × ℝ => f1_lossy p.1 p.2) := by unfold f1_lossy; fun_prop
  have hf2 : Continuous (fun p : ℝ × ℝ => f2_lossy p.1 p.2) := by unfold f2_lossy; fun_prop
  have hd1 : ContinuousOn (fun p : ℝ × ℝ => dV3du1 p.1 p.2) {p | inOmega3 p.1 p.2} := by
    unfold dV3du1
    have hnum : Continuous (fun p : ℝ × ℝ =>
        denomL3 p.1 p.2 * (2 * (p.1 - u1s) - (p.2 - u2s)) + (7 / 2 : ℝ) * quadN3 p.1 p.2) :=
      (hL.mul (by fun_prop)).add (continuous_const.mul hN)
    exact hnum.continuousOn.div hL2.continuousOn hL_ne
  have hd2 : ContinuousOn (fun p : ℝ × ℝ => dV3du2 p.1 p.2) {p | inOmega3 p.1 p.2} := by
    unfold dV3du2
    have hnum : Continuous (fun p : ℝ × ℝ =>
        denomL3 p.1 p.2 * (-(p.1 - u1s) + (12 / 5 : ℝ) * (p.2 - u2s)) - (9 / 10 : ℝ) * quadN3 p.1 p.2) :=
      (hL.mul (by fun_prop)).sub (continuous_const.mul hN)
    exact hnum.continuousOn.div hL2.continuousOn hL_ne
  exact (hd1.mul hf1.continuousOn).add (hd2.mul hf2.continuousOn)

/-- **Benchmark 3 Forward Invariance & Asymptotic Convergence (Lean 4 Kernel-Verified)**:
    Any ODE solution `φ` of the 3-bus lossy heterogeneous microgrid ring (`B = 1, G = 2/5, D = (1, 1/2, 2)`)
    starting in `Ω_{c3}` remains in `Ω_{c3} ⊆ S` for all `t ≥ 0` and converges asymptotically to `u* = (9/10, 1/5)`. -/
theorem benchmark3_roa_theorem
    (φ : ℝ → ℝ × ℝ)
    (h_cont : Continuous φ)
    (h_ode1 : ∀ t, 0 ≤ t → inOmega3 (φ t).1 (φ t).2 → HasDerivAt (fun s => (φ s).1) (f1_lossy (φ t).1 (φ t).2) t)
    (h_ode2 : ∀ t, 0 ≤ t → inOmega3 (φ t).1 (φ t).2 → HasDerivAt (fun s => (φ s).2) (f2_lossy (φ t).1 (φ t).2) t)
    (h0 : inOmega3 (φ 0).1 (φ 0).2) :
    (∀ t, 0 ≤ t → inOmega3 (φ t).1 (φ t).2 ∧ inSafe3 (φ t).1 (φ t).2) ∧
    Tendsto φ atTop (nhds (u1s, u2s)) := by
  have hL_cont : Continuous (fun p : ℝ × ℝ => denomL3 p.1 p.2) := by unfold denomL3; fun_prop
  have h_lie : ∀ p : ℝ × ℝ, inOmega3 p.1 p.2 → p ≠ (u1s, u2s) →
      dV3du1 p.1 p.2 * f1_lossy p.1 p.2 + dV3du2 p.1 p.2 * f2_lossy p.1 p.2 < 0 := by
    intro p hp hne
    have hne' : p.1 ≠ u1s ∨ p.2 ≠ u2s := by
      by_contra h; push_neg at h; exact hne (Prod.ext h.1 h.2)
    rw [lie3_eq_vdotNum_div]
    have hL : (0 : ℝ) < denomL3 p.1 p.2 := ((omega3_iff_sublevel p.1 p.2).mp hp).1
    exact div_neg_of_neg_of_pos (lie_deriv_neg_lossy hp hne') (sq_pos_of_pos hL)
  have h_chain : ∀ t, 0 ≤ t → inOmega3 (φ t).1 (φ t).2 →
      HasDerivAt (fun s => V3 (φ s).1 (φ s).2)
        (dV3du1 (φ t).1 (φ t).2 * f1_lossy (φ t).1 (φ t).2 +
         dV3du2 (φ t).1 (φ t).2 * f2_lossy (φ t).1 (φ t).2) t :=
    fun t ht hΩ => bench3_hasDerivAt_comp ((omega3_iff_sublevel _ _).mp hΩ).1 (h_ode1 t ht hΩ) (h_ode2 t ht hΩ)
  have h_inv : ∀ t, 0 ≤ t → inOmega3 (φ t).1 (φ t).2 :=
    forward_invariant_of_strict_decay
      (V := fun p => V3 p.1 p.2)
      (L := fun p => denomL3 p.1 p.2)
      (Vdot := fun p => dV3du1 p.1 p.2 * f1_lossy p.1 p.2 + dV3du2 p.1 p.2 * f2_lossy p.1 p.2)
      (inOmega := fun p => inOmega3 p.1 p.2)
      (x_eq := (u1s, u2s))
      (c := c3_val)
      (by norm_num [c3_val]) bench3_omega_closed
      (fun p => omega3_iff_sublevel p.1 p.2) hL_cont bench3_V_cont V3_eq_zero h_lie φ h_cont h_chain h0
  have h_V_nn : ∀ p : ℝ × ℝ, inOmega3 p.1 p.2 → 0 ≤ V3 p.1 p.2 := by
    intro p hp
    by_cases heq : p = (u1s, u2s)
    · rw [heq]; exact le_of_eq V3_eq_zero.symm
    · have hne' : p.1 ≠ u1s ∨ p.2 ≠ u2s := by
        by_contra h; push_neg at h; exact heq (Prod.ext h.1 h.2)
      exact le_of_lt (V3_pos_on_omega hp hne')
  have h_conv : Tendsto φ atTop (nhds (u1s, u2s)) :=
    asymptotic_convergence_of_strict_decay
      (V := fun p => V3 p.1 p.2)
      (L := fun p => denomL3 p.1 p.2)
      (Vdot := fun p => dV3du1 p.1 p.2 * f1_lossy p.1 p.2 + dV3du2 p.1 p.2 * f2_lossy p.1 p.2)
      (inOmega := fun p => inOmega3 p.1 p.2)
      (x_eq := (u1s, u2s))
      (c := c3_val)
      (κ := (1 / 20 : ℝ))
      bench3_omega_compact
      (fun p => omega3_iff_sublevel p.1 p.2) bench3_V_cont bench3_Vdp_cont V3_eq_zero h_V_nn
      ⟨by norm_num, bench3_coercive⟩ h_lie φ h_inv h_chain
  exact ⟨fun t ht => ⟨h_inv t ht, omega3_subset_safe (h_inv t ht)⟩, h_conv⟩

end Benchmark3Traj


/-! ### Instantiation 4: Benchmark 4 (4D Lossy 5-Bus Heterogeneous Ring, Pure Degree-6 SOS) -/

section Benchmark4Traj

open DroopMicrogrid.FiveBusLossySOS

abbrev R4 := ℝ × ℝ × ℝ × ℝ

private noncomputable def uStar4Pt : R4 := (uStar1, uStar2, uStar3, uStar4)

private lemma bench4_V_eq_zero : V4 uStar1 uStar2 uStar3 uStar4 = 0 := by
  unfold V4 N4 L4; ring

private lemma bench4_hasDerivAt_comp {φ : ℝ → R4} {t : ℝ}
    (hL : 0 < L4 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2)
    (h1 : HasDerivAt (fun s => (φ s).1) (f4_1 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2) t)
    (h2 : HasDerivAt (fun s => (φ s).2.1) (f4_2 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2) t)
    (h3 : HasDerivAt (fun s => (φ s).2.2.1) (f4_3 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2) t)
    (h4 : HasDerivAt (fun s => (φ s).2.2.2) (f4_4 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2) t) :
    HasDerivAt (fun s => V4 (φ s).1 (φ s).2.1 (φ s).2.2.1 (φ s).2.2.2)
      (Vdot4 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2) t := by
  set p := φ t
  have hd1 := h1.sub_const uStar1
  have hd2 := h2.sub_const uStar2
  have hd3 := h3.sub_const uStar3
  have hd4 := h4.sub_const uStar4
  have hN : HasDerivAt (fun s => N4 (φ s).1 (φ s).2.1 (φ s).2.2.1 (φ s).2.2.2)
      ((3 * (p.1 - uStar1) - (p.2.1 - uStar2)) * f4_1 p.1 p.2.1 p.2.2.1 p.2.2.2 +
       (-(p.1 - uStar1) + (7 / 5 : ℝ) * (p.2.1 - uStar2) - (2 / 5 : ℝ) * (p.2.2.1 - uStar3)) * f4_2 p.1 p.2.1 p.2.2.1 p.2.2.2 +
       (-(2 / 5 : ℝ) * (p.2.1 - uStar2) + (4 / 5 : ℝ) * (p.2.2.1 - uStar3) - (2 / 5 : ℝ) * (p.2.2.2 - uStar4)) * f4_3 p.1 p.2.1 p.2.2.1 p.2.2.2 +
       (-(2 / 5 : ℝ) * (p.2.2.1 - uStar3) + (4 / 5 : ℝ) * (p.2.2.2 - uStar4)) * f4_4 p.1 p.2.1 p.2.2.1 p.2.2.2) t := by
    unfold N4
    have ha := hd1.pow 2
    have hb := ((hd1.sub hd2).pow 2).const_mul (1 / 2 : ℝ)
    have hc := ((hd2.sub hd3).pow 2).const_mul (1 / 5 : ℝ)
    have hd := ((hd3.sub hd4).pow 2).const_mul (1 / 5 : ℝ)
    have he := (hd4.pow 2).const_mul (1 / 5 : ℝ)
    convert (((ha.add hb).add hc).add hd).add he using 1; norm_num; ring
  have hD : HasDerivAt (fun s => L4 (φ s).1 (φ s).2.1 (φ s).2.2.1 (φ s).2.2.2)
      (-(9 / 2 : ℝ) * f4_1 p.1 p.2.1 p.2.2.1 p.2.2.2 +
       (1 / 2 : ℝ) * f4_4 p.1 p.2.1 p.2.2.1 p.2.2.2) t := by
    unfold L4
    have ha := hd1.const_mul (9 / 2 : ℝ)
    have hb := hd4.const_mul (1 / 2 : ℝ)
    convert ((hasDerivAt_const t (1 : ℝ)).sub ha).add hb using 1; ring
  unfold V4 Vdot4 dV4_du1 dV4_du2 dV4_du3 dV4_du4 g4_1 g4_2 g4_3 g4_4
  convert hN.div hD (ne_of_gt hL) using 1; ring

private lemma bench4_coercive (p : R4) (h : inOmega4 p.1 p.2.1 p.2.2.1 p.2.2.2) :
    (1 / 600 : ℝ) * dist p uStar4Pt ^ 2 ≤ V4 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hSafe := omega4_subset_safe p.1 p.2.1 p.2.2.1 p.2.2.2 h
  have h1 := abs_le.mp hSafe.1
  have h4 := abs_le.mp hSafe.2.2.2.2
  have hL_pos : 0 < L4 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    have := omega4_denom_ge p.1 p.2.1 p.2.2.1 p.2.2.2 h; linarith
  have hL_le : L4 p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ 12 := by
    unfold L4 uStar1 uStar4 gmax at *; linarith
  set z1 := p.1 - uStar1
  set z2 := p.2.1 - uStar2
  set z3 := p.2.2.1 - uStar3
  set z4 := p.2.2.2 - uStar4
  have hN_ge : (1 / 50 : ℝ) * (z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2) ≤
      N4 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    have hdiff : N4 p.1 p.2.1 p.2.2.1 p.2.2.2 - (1 / 50 : ℝ) * (z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2) =
        (47 / 50 : ℝ) * z1 ^ 2 + (23 / 50 : ℝ) * (z1 - z2) ^ 2 + (1 / 5 : ℝ) * (z2 - z3) ^ 2 +
        (8 / 50 : ℝ) * (z3 - z4) ^ 2 + (7 / 50 : ℝ) * z4 ^ 2 +
        (1 / 50 : ℝ) * (2 * z1 - z2) ^ 2 + (1 / 50 : ℝ) * (2 * z4 - z3) ^ 2 := by
      unfold N4; ring
    have hnn : 0 ≤ (47 / 50 : ℝ) * z1 ^ 2 + (23 / 50 : ℝ) * (z1 - z2) ^ 2 + (1 / 5 : ℝ) * (z2 - z3) ^ 2 +
        (8 / 50 : ℝ) * (z3 - z4) ^ 2 + (7 / 50 : ℝ) * z4 ^ 2 +
        (1 / 50 : ℝ) * (2 * z1 - z2) ^ 2 + (1 / 50 : ℝ) * (2 * z4 - z3) ^ 2 := by positivity
    linarith only [hdiff, hnn]
  have hdist_le : dist p uStar4Pt ^ 2 ≤ z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2 := by
    have hmax : dist p uStar4Pt = max |z1| (max |z2| (max |z3| |z4|)) := by
      simp only [uStar4Pt, Prod.dist_eq, Real.dist_eq, z1, z2, z3, z4]
    rw [hmax]
    have h1 : |z1| ^ 2 ≤ z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2 := by
      rw [sq_abs]; linarith only [sq_nonneg z2, sq_nonneg z3, sq_nonneg z4]
    have h2 : |z2| ^ 2 ≤ z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2 := by
      rw [sq_abs]; linarith only [sq_nonneg z1, sq_nonneg z3, sq_nonneg z4]
    have h3 : |z3| ^ 2 ≤ z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2 := by
      rw [sq_abs]; linarith only [sq_nonneg z1, sq_nonneg z2, sq_nonneg z4]
    have h4 : |z4| ^ 2 ≤ z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2 := by
      rw [sq_abs]; linarith only [sq_nonneg z1, sq_nonneg z2, sq_nonneg z3]
    rcases max_choice |z1| (max |z2| (max |z3| |z4|)) with ha | ha
    · rw [ha]; exact h1
    · rw [ha]
      rcases max_choice |z2| (max |z3| |z4|) with hb | hb
      · rw [hb]; exact h2
      · rw [hb]
        rcases max_choice |z3| |z4| with hc | hc
        · rw [hc]; exact h3
        · rw [hc]; exact h4
  unfold V4
  rw [le_div_iff₀ hL_pos]
  have h1 : (1 / 600 : ℝ) * dist p uStar4Pt ^ 2 * L4 p.1 p.2.1 p.2.2.1 p.2.2.2 ≤
      (1 / 600 : ℝ) * (z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2) * 12 := by
    have ha : (1 / 600 : ℝ) * dist p uStar4Pt ^ 2 ≤ (1 / 600 : ℝ) * (z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2) :=
      mul_le_mul_of_nonneg_left hdist_le (by norm_num)
    exact mul_le_mul ha hL_le (le_of_lt hL_pos) (by positivity)
  have h2 : (1 / 600 : ℝ) * (z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2) * 12 = (1 / 50 : ℝ) * (z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2) := by ring
  exact le_trans h1 (h2 ▸ hN_ge)

private lemma bench4_omega_closed : IsClosed {p : R4 | inOmega4 p.1 p.2.1 p.2.2.1 p.2.2.2} := by
  have hc : Continuous (fun p : R4 => E4 p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    unfold E4 L4 N4; fun_prop
  exact isClosed_le continuous_const hc

private lemma bench4_omega_compact : IsCompact {p : R4 | inOmega4 p.1 p.2.1 p.2.2.1 p.2.2.2} := by
  have hI : IsCompact (Set.Icc (-3 * gmax) (3 * gmax)) := isCompact_Icc
  have hbox : IsCompact (Set.Icc (-3 * gmax) (3 * gmax) ×ˢ
      (Set.Icc (-3 * gmax) (3 * gmax) ×ˢ
      (Set.Icc (-3 * gmax) (3 * gmax) ×ˢ Set.Icc (-3 * gmax) (3 * gmax)))) :=
    hI.prod (hI.prod (hI.prod hI))
  refine hbox.of_isClosed_subset bench4_omega_closed (fun p hp => ?_)
  have hSafe := omega4_subset_safe p.1 p.2.1 p.2.2.1 p.2.2.2 hp
  have h1 := abs_le.mp hSafe.1
  have h12 := abs_le.mp hSafe.2.1
  have h23 := abs_le.mp hSafe.2.2.1
  have h34 := abs_le.mp hSafe.2.2.2.1
  have h4 := abs_le.mp hSafe.2.2.2.2
  have hg : 0 < gmax := by unfold gmax; norm_num
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma bench4_V_cont :
    ContinuousOn (fun p : R4 => V4 p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p : R4 | 0 < L4 p.1 p.2.1 p.2.2.1 p.2.2.2} := by
  have hN : Continuous (fun p : R4 => N4 p.1 p.2.1 p.2.2.1 p.2.2.2) := by unfold N4; fun_prop
  have hL : Continuous (fun p : R4 => L4 p.1 p.2.1 p.2.2.1 p.2.2.2) := by unfold L4; fun_prop
  exact hN.continuousOn.div hL.continuousOn (fun p hp => ne_of_gt hp)

private lemma bench4_Vdot_cont :
    ContinuousOn (fun p : R4 => Vdot4 p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p : R4 | inOmega4 p.1 p.2.1 p.2.2.1 p.2.2.2} := by
  have hL : Continuous (fun p : R4 => L4 p.1 p.2.1 p.2.2.1 p.2.2.2) := by unfold L4; fun_prop
  have hL2 : Continuous (fun p : R4 => (L4 p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2) := hL.pow 2
  have hL_ne : ∀ p ∈ {p : R4 | inOmega4 p.1 p.2.1 p.2.2.1 p.2.2.2},
      (L4 p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 ≠ 0 := fun p hp =>
    pow_ne_zero 2 (ne_of_gt ((omega4_iff_sublevel p.1 p.2.1 p.2.2.1 p.2.2.2).mp hp).1)
  have hf1 : Continuous (fun p : R4 => f4_1 p.1 p.2.1 p.2.2.1 p.2.2.2) := by unfold f4_1; fun_prop
  have hf2 : Continuous (fun p : R4 => f4_2 p.1 p.2.1 p.2.2.1 p.2.2.2) := by unfold f4_2; fun_prop
  have hf3 : Continuous (fun p : R4 => f4_3 p.1 p.2.1 p.2.2.1 p.2.2.2) := by unfold f4_3; fun_prop
  have hf4 : Continuous (fun p : R4 => f4_4 p.1 p.2.1 p.2.2.1 p.2.2.2) := by unfold f4_4; fun_prop
  have hg1 : Continuous (fun p : R4 => g4_1 p.1 p.2.1 p.2.2.1 p.2.2.2) := by unfold g4_1 L4 N4; fun_prop
  have hg2 : Continuous (fun p : R4 => g4_2 p.1 p.2.1 p.2.2.1 p.2.2.2) := by unfold g4_2 L4; fun_prop
  have hg3 : Continuous (fun p : R4 => g4_3 p.1 p.2.1 p.2.2.1 p.2.2.2) := by unfold g4_3 L4; fun_prop
  have hg4 : Continuous (fun p : R4 => g4_4 p.1 p.2.1 p.2.2.1 p.2.2.2) := by unfold g4_4 L4 N4; fun_prop
  unfold Vdot4 dV4_du1 dV4_du2 dV4_du3 dV4_du4
  exact ((((hg1.continuousOn.div hL2.continuousOn hL_ne).mul hf1.continuousOn).add
          ((hg2.continuousOn.div hL2.continuousOn hL_ne).mul hf2.continuousOn)).add
          ((hg3.continuousOn.div hL2.continuousOn hL_ne).mul hf3.continuousOn)).add
         ((hg4.continuousOn.div hL2.continuousOn hL_ne).mul hf4.continuousOn)

/-- **Benchmark 4 Forward Invariance & Asymptotic Convergence (Lean 4 Kernel-Verified, 4D Pure SOS)**:
    Any differentiable 4D ODE solution `φ` of the 5-bus lossy heterogeneous microgrid ring
    (`B = 1, G = 2/5, D = (1, 1, 1, 1, 2)`) starting in `Ω_{c₄}` remains in `Ω_{c₄} ⊆ S`
    for all `t ≥ 0` and converges asymptotically to `u* = (9/10, 2/5, 1/10, -1/5)`. -/
theorem benchmark4_roa_theorem
    (φ : ℝ → R4)
    (h_cont : Continuous φ)
    (h_ode1 : ∀ t, 0 ≤ t → inOmega4 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2 →
      HasDerivAt (fun s => (φ s).1) (f4_1 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2) t)
    (h_ode2 : ∀ t, 0 ≤ t → inOmega4 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2 →
      HasDerivAt (fun s => (φ s).2.1) (f4_2 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2) t)
    (h_ode3 : ∀ t, 0 ≤ t → inOmega4 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2 →
      HasDerivAt (fun s => (φ s).2.2.1) (f4_3 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2) t)
    (h_ode4 : ∀ t, 0 ≤ t → inOmega4 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2 →
      HasDerivAt (fun s => (φ s).2.2.2) (f4_4 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2) t)
    (h0 : inOmega4 (φ 0).1 (φ 0).2.1 (φ 0).2.2.1 (φ 0).2.2.2) :
    (∀ t, 0 ≤ t → inOmega4 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2 ∧
                  inSafe4 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2) ∧
    Tendsto φ atTop (nhds (uStar1, uStar2, uStar3, uStar4)) := by
  have hL_cont : Continuous (fun p : R4 => L4 p.1 p.2.1 p.2.2.1 p.2.2.2) := by unfold L4; fun_prop
  have h_lie : ∀ p : R4, inOmega4 p.1 p.2.1 p.2.2.1 p.2.2.2 → p ≠ uStar4Pt →
      Vdot4 p.1 p.2.1 p.2.2.1 p.2.2.2 < 0 := fun p hp hne =>
    lie_deriv_neg_5bus_sos p.1 p.2.1 p.2.2.1 p.2.2.2 hp hne
  have h_chain : ∀ t, 0 ≤ t → inOmega4 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2 →
      HasDerivAt (fun s => V4 (φ s).1 (φ s).2.1 (φ s).2.2.1 (φ s).2.2.2)
        (Vdot4 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2) t :=
    fun t ht hΩ => bench4_hasDerivAt_comp ((omega4_iff_sublevel _ _ _ _).mp hΩ).1
      (h_ode1 t ht hΩ) (h_ode2 t ht hΩ) (h_ode3 t ht hΩ) (h_ode4 t ht hΩ)
  have h_inv : ∀ t, 0 ≤ t → inOmega4 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2 :=
    forward_invariant_metric
      (V := fun p : R4 => V4 p.1 p.2.1 p.2.2.1 p.2.2.2)
      (L := fun p : R4 => L4 p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Vdot := fun p : R4 => Vdot4 p.1 p.2.1 p.2.2.1 p.2.2.2)
      (inOmega := fun p : R4 => inOmega4 p.1 p.2.1 p.2.2.1 p.2.2.2)
      (x_eq := uStar4Pt)
      (c := c4)
      (by norm_num [c4]) bench4_omega_closed
      (fun p => omega4_iff_sublevel p.1 p.2.1 p.2.2.1 p.2.2.2)
      hL_cont bench4_V_cont bench4_V_eq_zero h_lie φ h_cont h_chain h0
  have h_V_nn : ∀ p : R4, inOmega4 p.1 p.2.1 p.2.2.1 p.2.2.2 →
      0 ≤ V4 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    intro p hp
    have hL : 0 < L4 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
      ((omega4_iff_sublevel p.1 p.2.1 p.2.2.1 p.2.2.2).mp hp).1
    have hN : 0 ≤ N4 p.1 p.2.1 p.2.2.1 p.2.2.2 := by unfold N4; positivity
    exact div_nonneg hN (le_of_lt hL)
  have h_conv : Tendsto φ atTop (nhds uStar4Pt) :=
    asymptotic_convergence_metric
      (V := fun p : R4 => V4 p.1 p.2.1 p.2.2.1 p.2.2.2)
      (L := fun p : R4 => L4 p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Vdot := fun p : R4 => Vdot4 p.1 p.2.1 p.2.2.1 p.2.2.2)
      (inOmega := fun p : R4 => inOmega4 p.1 p.2.1 p.2.2.1 p.2.2.2)
      (x_eq := uStar4Pt)
      (c := c4)
      (κ := (1 / 600 : ℝ))
      bench4_omega_compact
      (fun p => omega4_iff_sublevel p.1 p.2.1 p.2.2.1 p.2.2.2)
      bench4_V_cont bench4_Vdot_cont bench4_V_eq_zero h_V_nn
      ⟨by norm_num, bench4_coercive⟩ h_lie φ h_inv h_chain
  exact ⟨fun t ht => ⟨h_inv t ht, omega4_subset_safe _ _ _ _ (h_inv t ht)⟩, h_conv⟩

end Benchmark4Traj

#print axioms DroopMicrogrid.TrajectoryStability.benchmark1_roa_theorem
#print axioms DroopMicrogrid.TrajectoryStability.benchmark2_roa_theorem
#print axioms DroopMicrogrid.TrajectoryStability.benchmark3_roa_theorem

/-! ### Instantiation 5: Benchmark 5 (4D Kron-Reduced 3-Machine Lossy 2nd-Order Microgrid, Pure Degree-6 SOS) -/

section Benchmark5Traj

open DroopMicrogrid.ThreeMachineLossySOS

private noncomputable def uStar5Pt : R4 := (uStar1, uStar2, 0, 0)

private lemma bench5_V_eq_zero : V5 uStar1 uStar2 0 0 = 0 := by
  unfold V5 N5 L5; ring

private lemma bench5_hasDerivAt_comp {φ : ℝ → R4} {t : ℝ}
    (hL : 0 < L5 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2)
    (h1 : HasDerivAt (fun s => (φ s).1) (f5_1 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2) t)
    (h2 : HasDerivAt (fun s => (φ s).2.1) (f5_2 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2) t)
    (h3 : HasDerivAt (fun s => (φ s).2.2.1) (f5_3 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2) t)
    (h4 : HasDerivAt (fun s => (φ s).2.2.2) (f5_4 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2) t) :
    HasDerivAt (fun s => V5 (φ s).1 (φ s).2.1 (φ s).2.2.1 (φ s).2.2.2)
      (Vdot5 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2) t := by
  set p := φ t
  have hd1 := h1.sub_const uStar1
  have hd2 := h2.sub_const uStar2
  have hN : HasDerivAt (fun s => N5 (φ s).1 (φ s).2.1 (φ s).2.2.1 (φ s).2.2.2)
      ((2 * (p.1 - uStar1) - (3 / 5 : ℝ) * (p.2.1 - uStar2) + (1 / 2 : ℝ) * p.2.2.1) * f5_1 p.1 p.2.1 p.2.2.1 p.2.2.2 +
       (-(3 / 5 : ℝ) * (p.1 - uStar1) + (11 / 5 : ℝ) * (p.2.1 - uStar2) + (2 / 5 : ℝ) * p.2.2.2) * f5_2 p.1 p.2.1 p.2.2.1 p.2.2.2 +
       ((1 / 2 : ℝ) * (p.1 - uStar1) + p.2.2.1) * f5_3 p.1 p.2.1 p.2.2.1 p.2.2.2 +
       ((2 / 5 : ℝ) * (p.2.1 - uStar2) + (4 / 5 : ℝ) * p.2.2.2) * f5_4 p.1 p.2.1 p.2.2.1 p.2.2.2) t := by
    unfold N5
    have ha := hd1.pow 2
    have hb := (hd1.const_mul (3 / 5 : ℝ)).mul hd2
    have hc := (hd2.pow 2).const_mul (11 / 10 : ℝ)
    have hd := (hd1.const_mul (1 / 2 : ℝ)).mul h3
    have he := (h3.pow 2).const_mul (1 / 2 : ℝ)
    have hf := (hd2.const_mul (2 / 5 : ℝ)).mul h4
    have hg := (h4.pow 2).const_mul (2 / 5 : ℝ)
    convert (((((ha.sub hb).add hc).add hd).add he).add hf).add hg using 1; ring
  have hD : HasDerivAt (fun s => L5 (φ s).1 (φ s).2.1 (φ s).2.2.1 (φ s).2.2.2)
      (-3 * f5_1 p.1 p.2.1 p.2.2.1 p.2.2.2 +
       (3 / 10 : ℝ) * f5_2 p.1 p.2.1 p.2.2.1 p.2.2.2 -
       (1 / 5 : ℝ) * f5_3 p.1 p.2.1 p.2.2.1 p.2.2.2) t := by
    unfold L5
    have ha := hd1.const_mul (3 : ℝ)
    have hb := hd2.const_mul (3 / 10 : ℝ)
    have hc := h3.const_mul (1 / 5 : ℝ)
    convert (((hasDerivAt_const t (1 : ℝ)).sub ha).add hb).sub hc using 1; ring
  unfold V5 Vdot5 dV5_du1 dV5_du2 dV5_dw1 dV5_dw2 g5_1 g5_2 g5_3 g5_4
  convert hN.div hD (ne_of_gt hL) using 1; ring

private lemma bench5_coercive (p : R4) (h : inOmega5 p.1 p.2.1 p.2.2.1 p.2.2.2) :
    (1 / 100 : ℝ) * dist p uStar5Pt ^ 2 ≤ V5 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hSafe := omega5_subset_safe p.1 p.2.1 p.2.2.1 p.2.2.2 h
  have h1 := abs_le.mp hSafe.1
  have h2 := abs_le.mp hSafe.2.2.1
  have h3 := abs_le.mp hSafe.2.2.2.1
  have hL_pos : 0 < L5 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    have := omega5_denom_ge p.1 p.2.1 p.2.2.1 p.2.2.2 h; linarith
  have hL_le : L5 p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ 10 := by
    unfold L5 uStar1 uStar2 gmax at *; linarith
  set z1 := p.1 - uStar1
  set z2 := p.2.1 - uStar2
  set w1 := p.2.2.1
  set w2 := p.2.2.2
  have hN_ge : (1 / 10 : ℝ) * (z1 ^ 2 + z2 ^ 2 + w1 ^ 2 + w2 ^ 2) ≤
      N5 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    have hdiff : N5 p.1 p.2.1 p.2.2.1 p.2.2.2 - (1 / 10 : ℝ) * (z1 ^ 2 + z2 ^ 2 + w1 ^ 2 + w2 ^ 2) =
        (3 / 10 : ℝ) * (z1 - z2) ^ 2 + (1 / 4 : ℝ) * (z1 + w1) ^ 2 + (1 / 5 : ℝ) * (z2 + w2) ^ 2 +
        (7 / 20 : ℝ) * z1 ^ 2 + (1 / 2 : ℝ) * z2 ^ 2 + (3 / 20 : ℝ) * w1 ^ 2 + (1 / 10 : ℝ) * w2 ^ 2 := by
      unfold N5; ring
    have hnn : 0 ≤ (3 / 10 : ℝ) * (z1 - z2) ^ 2 + (1 / 4 : ℝ) * (z1 + w1) ^ 2 + (1 / 5 : ℝ) * (z2 + w2) ^ 2 +
        (7 / 20 : ℝ) * z1 ^ 2 + (1 / 2 : ℝ) * z2 ^ 2 + (3 / 20 : ℝ) * w1 ^ 2 + (1 / 10 : ℝ) * w2 ^ 2 := by positivity
    linarith only [hdiff, hnn]
  have hdist_le : dist p uStar5Pt ^ 2 ≤ z1 ^ 2 + z2 ^ 2 + w1 ^ 2 + w2 ^ 2 := by
    have hmax : dist p uStar5Pt = max |z1| (max |z2| (max |w1| |w2|)) := by
      simp only [uStar5Pt, Prod.dist_eq, Real.dist_eq, sub_zero, z1, z2, w1, w2]
    rw [hmax]
    have ha1 : |z1| ^ 2 ≤ z1 ^ 2 + z2 ^ 2 + w1 ^ 2 + w2 ^ 2 := by
      rw [sq_abs]; linarith only [sq_nonneg z2, sq_nonneg w1, sq_nonneg w2]
    have ha2 : |z2| ^ 2 ≤ z1 ^ 2 + z2 ^ 2 + w1 ^ 2 + w2 ^ 2 := by
      rw [sq_abs]; linarith only [sq_nonneg z1, sq_nonneg w1, sq_nonneg w2]
    have ha3 : |w1| ^ 2 ≤ z1 ^ 2 + z2 ^ 2 + w1 ^ 2 + w2 ^ 2 := by
      rw [sq_abs]; linarith only [sq_nonneg z1, sq_nonneg z2, sq_nonneg w2]
    have ha4 : |w2| ^ 2 ≤ z1 ^ 2 + z2 ^ 2 + w1 ^ 2 + w2 ^ 2 := by
      rw [sq_abs]; linarith only [sq_nonneg z1, sq_nonneg z2, sq_nonneg w1]
    rcases max_choice |z1| (max |z2| (max |w1| |w2|)) with ha | ha
    · rw [ha]; exact ha1
    · rw [ha]
      rcases max_choice |z2| (max |w1| |w2|) with hb | hb
      · rw [hb]; exact ha2
      · rw [hb]
        rcases max_choice |w1| |w2| with hc | hc
        · rw [hc]; exact ha3
        · rw [hc]; exact ha4
  unfold V5
  rw [le_div_iff₀ hL_pos]
  have hmul : (1 / 100 : ℝ) * dist p uStar5Pt ^ 2 * L5 p.1 p.2.1 p.2.2.1 p.2.2.2 ≤
      (1 / 100 : ℝ) * (z1 ^ 2 + z2 ^ 2 + w1 ^ 2 + w2 ^ 2) * 10 := by
    have ha : (1 / 100 : ℝ) * dist p uStar5Pt ^ 2 ≤ (1 / 100 : ℝ) * (z1 ^ 2 + z2 ^ 2 + w1 ^ 2 + w2 ^ 2) :=
      mul_le_mul_of_nonneg_left hdist_le (by norm_num)
    exact mul_le_mul ha hL_le (le_of_lt hL_pos) (by positivity)
  have h2eq : (1 / 100 : ℝ) * (z1 ^ 2 + z2 ^ 2 + w1 ^ 2 + w2 ^ 2) * 10 =
      (1 / 10 : ℝ) * (z1 ^ 2 + z2 ^ 2 + w1 ^ 2 + w2 ^ 2) := by ring
  exact le_trans hmul (h2eq ▸ hN_ge)

private lemma bench5_omega_closed : IsClosed {p : R4 | inOmega5 p.1 p.2.1 p.2.2.1 p.2.2.2} := by
  have hc : Continuous (fun p : R4 => E5 p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    unfold E5 L5 N5; fun_prop
  exact isClosed_le continuous_const hc

private lemma bench5_omega_compact : IsCompact {p : R4 | inOmega5 p.1 p.2.1 p.2.2.1 p.2.2.2} := by
  have hI : IsCompact (Set.Icc (-gmax) gmax) := isCompact_Icc
  have hbox : IsCompact (Set.Icc (-gmax) gmax ×ˢ
      (Set.Icc (-gmax) gmax ×ˢ (Set.Icc (-gmax) gmax ×ˢ Set.Icc (-gmax) gmax))) :=
    hI.prod (hI.prod (hI.prod hI))
  refine hbox.of_isClosed_subset bench5_omega_closed (fun p hp => ?_)
  have hSafe := omega5_subset_safe p.1 p.2.1 p.2.2.1 p.2.2.2 hp
  exact ⟨abs_le.mp hSafe.1, abs_le.mp hSafe.2.2.1, abs_le.mp hSafe.2.2.2.1, abs_le.mp hSafe.2.2.2.2⟩

private lemma bench5_V_cont :
    ContinuousOn (fun p : R4 => V5 p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p : R4 | 0 < L5 p.1 p.2.1 p.2.2.1 p.2.2.2} := by
  have hN : Continuous (fun p : R4 => N5 p.1 p.2.1 p.2.2.1 p.2.2.2) := by unfold N5; fun_prop
  have hL : Continuous (fun p : R4 => L5 p.1 p.2.1 p.2.2.1 p.2.2.2) := by unfold L5; fun_prop
  exact hN.continuousOn.div hL.continuousOn (fun p hp => ne_of_gt hp)

private lemma bench5_Vdot_cont :
    ContinuousOn (fun p : R4 => Vdot5 p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p : R4 | inOmega5 p.1 p.2.1 p.2.2.1 p.2.2.2} := by
  have hL : Continuous (fun p : R4 => L5 p.1 p.2.1 p.2.2.1 p.2.2.2) := by unfold L5; fun_prop
  have hL2 : Continuous (fun p : R4 => (L5 p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2) := hL.pow 2
  have hL_ne : ∀ p ∈ {p : R4 | inOmega5 p.1 p.2.1 p.2.2.1 p.2.2.2},
      (L5 p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 ≠ 0 := fun p hp =>
    pow_ne_zero 2 (ne_of_gt ((omega5_iff_sublevel p.1 p.2.1 p.2.2.1 p.2.2.2).mp hp).1)
  have hf1 : Continuous (fun p : R4 => f5_1 p.1 p.2.1 p.2.2.1 p.2.2.2) := by unfold f5_1; fun_prop
  have hf2 : Continuous (fun p : R4 => f5_2 p.1 p.2.1 p.2.2.1 p.2.2.2) := by unfold f5_2; fun_prop
  have hf3 : Continuous (fun p : R4 => f5_3 p.1 p.2.1 p.2.2.1 p.2.2.2) := by unfold f5_3; fun_prop
  have hf4 : Continuous (fun p : R4 => f5_4 p.1 p.2.1 p.2.2.1 p.2.2.2) := by unfold f5_4; fun_prop
  have hg1 : Continuous (fun p : R4 => g5_1 p.1 p.2.1 p.2.2.1 p.2.2.2) := by unfold g5_1 L5 N5; fun_prop
  have hg2 : Continuous (fun p : R4 => g5_2 p.1 p.2.1 p.2.2.1 p.2.2.2) := by unfold g5_2 L5 N5; fun_prop
  have hg3 : Continuous (fun p : R4 => g5_3 p.1 p.2.1 p.2.2.1 p.2.2.2) := by unfold g5_3 L5 N5; fun_prop
  have hg4 : Continuous (fun p : R4 => g5_4 p.1 p.2.1 p.2.2.1 p.2.2.2) := by unfold g5_4 L5; fun_prop
  unfold Vdot5 dV5_du1 dV5_du2 dV5_dw1 dV5_dw2
  exact ((((hg1.continuousOn.div hL2.continuousOn hL_ne).mul hf1.continuousOn).add
          ((hg2.continuousOn.div hL2.continuousOn hL_ne).mul hf2.continuousOn)).add
          ((hg3.continuousOn.div hL2.continuousOn hL_ne).mul hf3.continuousOn)).add
         ((hg4.continuousOn.div hL2.continuousOn hL_ne).mul hf4.continuousOn)

/-- **Benchmark 5 Forward Invariance & Asymptotic Convergence (Lean 4 Kernel-Verified, 4D 3-Machine Lossy 2nd-Order)**:
    Any differentiable 4D ODE solution `φ` of the Kron-reduced 3-machine lossy second-order network
    (`M = (1, 1, 2), D = (2, 2, 4), B = 1, G = 2/5, R/X = 0.4`) starting in `Ω_{c₅}` remains in
    `Ω_{c₅} ⊆ S` for all `t ≥ 0` and converges asymptotically to `x* = (9/10, 1/5, 0, 0)`. -/
theorem benchmark5_roa_theorem
    (φ : ℝ → R4)
    (h_cont : Continuous φ)
    (h_ode1 : ∀ t, 0 ≤ t → inOmega5 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2 →
      HasDerivAt (fun s => (φ s).1) (f5_1 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2) t)
    (h_ode2 : ∀ t, 0 ≤ t → inOmega5 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2 →
      HasDerivAt (fun s => (φ s).2.1) (f5_2 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2) t)
    (h_ode3 : ∀ t, 0 ≤ t → inOmega5 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2 →
      HasDerivAt (fun s => (φ s).2.2.1) (f5_3 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2) t)
    (h_ode4 : ∀ t, 0 ≤ t → inOmega5 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2 →
      HasDerivAt (fun s => (φ s).2.2.2) (f5_4 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2) t)
    (h0 : inOmega5 (φ 0).1 (φ 0).2.1 (φ 0).2.2.1 (φ 0).2.2.2) :
    (∀ t, 0 ≤ t → inOmega5 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2 ∧
                  inSafe5 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2) ∧
    Tendsto φ atTop (nhds (uStar1, uStar2, 0, 0)) := by
  have hL_cont : Continuous (fun p : R4 => L5 p.1 p.2.1 p.2.2.1 p.2.2.2) := by unfold L5; fun_prop
  have h_lie : ∀ p : R4, inOmega5 p.1 p.2.1 p.2.2.1 p.2.2.2 → p ≠ uStar5Pt →
      Vdot5 p.1 p.2.1 p.2.2.1 p.2.2.2 < 0 := fun p hp hne =>
    lie_deriv_neg_3machine_sos p.1 p.2.1 p.2.2.1 p.2.2.2 hp hne
  have h_chain : ∀ t, 0 ≤ t → inOmega5 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2 →
      HasDerivAt (fun s => V5 (φ s).1 (φ s).2.1 (φ s).2.2.1 (φ s).2.2.2)
        (Vdot5 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2) t :=
    fun t ht hΩ => bench5_hasDerivAt_comp ((omega5_iff_sublevel _ _ _ _).mp hΩ).1
      (h_ode1 t ht hΩ) (h_ode2 t ht hΩ) (h_ode3 t ht hΩ) (h_ode4 t ht hΩ)
  have h_inv : ∀ t, 0 ≤ t → inOmega5 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2 :=
    forward_invariant_metric
      (V := fun p : R4 => V5 p.1 p.2.1 p.2.2.1 p.2.2.2)
      (L := fun p : R4 => L5 p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Vdot := fun p : R4 => Vdot5 p.1 p.2.1 p.2.2.1 p.2.2.2)
      (inOmega := fun p : R4 => inOmega5 p.1 p.2.1 p.2.2.1 p.2.2.2)
      (x_eq := uStar5Pt)
      (c := c5)
      (by norm_num [c5]) bench5_omega_closed
      (fun p => omega5_iff_sublevel p.1 p.2.1 p.2.2.1 p.2.2.2)
      hL_cont bench5_V_cont bench5_V_eq_zero h_lie φ h_cont h_chain h0
  have h_V_nn : ∀ p : R4, inOmega5 p.1 p.2.1 p.2.2.1 p.2.2.2 →
      0 ≤ V5 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    intro p hp
    have hL : 0 < L5 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
      ((omega5_iff_sublevel p.1 p.2.1 p.2.2.1 p.2.2.2).mp hp).1
    have hN : 0 ≤ N5 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
      have hdiff : N5 p.1 p.2.1 p.2.2.1 p.2.2.2 =
          (3 / 10 : ℝ) * ((p.1 - uStar1) - (p.2.1 - uStar2)) ^ 2 +
          (1 / 4 : ℝ) * ((p.1 - uStar1) + p.2.2.1) ^ 2 +
          (1 / 5 : ℝ) * ((p.2.1 - uStar2) + p.2.2.2) ^ 2 +
          (9 / 20 : ℝ) * (p.1 - uStar1) ^ 2 + (3 / 5 : ℝ) * (p.2.1 - uStar2) ^ 2 +
          (1 / 4 : ℝ) * p.2.2.1 ^ 2 + (1 / 5 : ℝ) * p.2.2.2 ^ 2 := by unfold N5; ring
      rw [hdiff]; positivity
    exact div_nonneg hN (le_of_lt hL)
  have h_conv : Tendsto φ atTop (nhds uStar5Pt) :=
    asymptotic_convergence_metric
      (V := fun p : R4 => V5 p.1 p.2.1 p.2.2.1 p.2.2.2)
      (L := fun p : R4 => L5 p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Vdot := fun p : R4 => Vdot5 p.1 p.2.1 p.2.2.1 p.2.2.2)
      (inOmega := fun p : R4 => inOmega5 p.1 p.2.1 p.2.2.1 p.2.2.2)
      (x_eq := uStar5Pt)
      (c := c5)
      (κ := (1 / 100 : ℝ))
      bench5_omega_compact
      (fun p => omega5_iff_sublevel p.1 p.2.1 p.2.2.1 p.2.2.2)
      bench5_V_cont bench5_Vdot_cont bench5_V_eq_zero h_V_nn
      ⟨by norm_num, bench5_coercive⟩ h_lie φ h_inv h_chain
  exact ⟨fun t ht => ⟨h_inv t ht, omega5_subset_safe _ _ _ _ (h_inv t ht)⟩, h_conv⟩

end Benchmark5Traj

#print axioms DroopMicrogrid.TrajectoryStability.benchmark4_roa_theorem
#print axioms DroopMicrogrid.TrajectoryStability.benchmark5_roa_theorem

end DroopMicrogrid.TrajectoryStability
