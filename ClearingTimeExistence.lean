import LimitedInverter
import TrajectoryExistence

/-!
# The clearing-time theorem is about motions that exist

`Limiter.Survives` speaks about every path that obeys the model. Here such a path is constructed for
a fault that leaves no voltage, for a limiter that acts as an added resistance and for one that acts
as an added reactance.
-/

namespace DroopMicrogrid.ClearingTime

open Set Filter Topology
open scoped NNReal

/-- Bounded and Lipschitz. -/
def BddLip (f : ℝ → ℝ) : Prop := ∃ C K : ℝ, (∀ x, |f x| ≤ C) ∧ ∀ x y, |f x - f y| ≤ K * |x - y|

namespace BddLip

variable {f g : ℝ → ℝ}

lemma const (c : ℝ) : BddLip fun _ => c := ⟨|c|, 0, fun _ => le_rfl, fun _ _ => by simp⟩

lemma of_deriv {f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) (h1 : ∀ x, |f x| ≤ 1)
    (h2 : ∀ x, |f' x| ≤ 1) : BddLip f := ⟨1, 1, h1, fun x y => by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
    (fun z _ => (h z).hasDerivWithinAt) (fun z _ => h2 z) convex_univ (mem_univ y) (mem_univ x)
  simpa using this⟩

lemma cos : BddLip Real.cos := of_deriv Real.hasDerivAt_cos Real.abs_cos_le_one fun x => by
  rw [abs_neg]; exact Real.abs_sin_le_one x

lemma sin : BddLip Real.sin := of_deriv Real.hasDerivAt_sin Real.abs_sin_le_one Real.abs_cos_le_one

lemma add (hf : BddLip f) (hg : BddLip g) : BddLip fun x => f x + g x := by
  obtain ⟨C, K, h1, h2⟩ := hf
  obtain ⟨C', K', h3, h4⟩ := hg
  refine ⟨C + C', K + K', fun x => (abs_add _ _).trans (add_le_add (h1 x) (h3 x)), fun x y => ?_⟩
  have h5 : f x + g x - (f y + g y) = (f x - f y) + (g x - g y) := by ring
  rw [h5, add_mul]
  exact (abs_add _ _).trans (add_le_add (h2 x y) (h4 x y))

lemma mul (hf : BddLip f) (hg : BddLip g) : BddLip fun x => f x * g x := by
  obtain ⟨C, K, h1, h2⟩ := hf
  obtain ⟨C', K', h3, h4⟩ := hg
  have hC : 0 ≤ C := (abs_nonneg _).trans (h1 0)
  have hC' : 0 ≤ C' := (abs_nonneg _).trans (h3 0)
  refine ⟨C * C', C * K' + C' * K, fun x => ?_, fun x y => ?_⟩
  · rw [abs_mul]; exact mul_le_mul (h1 x) (h3 x) (abs_nonneg _) hC
  · have h5 : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
    rw [h5]
    refine (abs_add _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h6 := mul_le_mul (h1 x) (h4 x y) (abs_nonneg _) hC
    have h7 := mul_le_mul (h3 y) (h2 x y) (abs_nonneg _) hC'
    linarith

/-- The root of a bounded Lipschitz function that stays above a positive number. -/
lemma sqrt_max (hf : BddLip f) {a : ℝ} (ha : 0 < a) : BddLip fun x => √(max (a ^ 2) (f x)) := by
  obtain ⟨C, K, h1, h2⟩ := hf
  have hlow : ∀ x, a ≤ √(max (a ^ 2) (f x)) := fun x => Real.le_sqrt_of_sq_le (le_max_left _ _)
  have hsq : ∀ x, √(max (a ^ 2) (f x)) ^ 2 = max (a ^ 2) (f x) := fun x =>
    Real.sq_sqrt ((sq_nonneg a).trans (le_max_left _ _))
  refine ⟨a + C + 1, K / a, fun x => ?_, fun x y => ?_⟩
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have hC : 0 ≤ C := (abs_nonneg _).trans (h1 x)
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, max_le (by nlinarith) ?_⟩
    have := (le_abs_self _).trans (h1 x)
    nlinarith
  · have h3 : |max (a ^ 2) (f x) - max (a ^ 2) (f y)| ≤ |f x - f y| := by
      rw [max_comm _ (f x), max_comm _ (f y)]; exact abs_max_sub_max_le_abs _ _ _
    have h4 : |√(max (a ^ 2) (f x)) - √(max (a ^ 2) (f y))| *
        (√(max (a ^ 2) (f x)) + √(max (a ^ 2) (f y))) = |max (a ^ 2) (f x) - max (a ^ 2) (f y)| := by
      conv_rhs => rw [← hsq x, ← hsq y]
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
        mul_comm]
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    have h5 : a ≤ √(max (a ^ 2) (f x)) + √(max (a ^ 2) (f y)) := by
      linarith [hlow x, hlow y, ha]
    calc |√(max (a ^ 2) (f x)) - √(max (a ^ 2) (f y))| * a
        ≤ _ := mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
      _ ≤ K * |x - y| := by rw [h4]; exact h3.trans (h2 x y)

lemma inv (hf : BddLip f) {a : ℝ} (ha : 0 < a) (hlow : ∀ x, a ≤ f x) : BddLip fun x => (f x)⁻¹ := by
  obtain ⟨C, K, _, h2⟩ := hf
  have hpos : ∀ x, 0 < f x := fun x => ha.trans_le (hlow x)
  refine ⟨a⁻¹, K / a ^ 2, fun x => ?_, fun x y => ?_⟩
  · rw [abs_of_pos (inv_pos.mpr (hpos x))]
    exact inv_anti₀ ha (hlow x)
  · have h3 : (f x)⁻¹ - (f y)⁻¹ = (f y - f x) / (f x * f y) := by
      have := (hpos x).ne'; have := (hpos y).ne'; field_simp
    rw [h3, abs_div, abs_of_pos (mul_pos (hpos x) (hpos y)), abs_sub_comm]
    have h4 : a ^ 2 ≤ f x * f y := by
      rw [sq]; exact mul_le_mul (hlow x) (hlow y) ha.le (hpos x).le
    have h5 := div_le_div₀ ((abs_nonneg _).trans (h2 x y)) (h2 x y) (by positivity) h4
    calc _ ≤ _ := h5
      _ = _ := by ring

end BddLip

lemma drop2_bddLip (V : ℝ) : BddLip (drop2 V) := by
  have h : drop2 V = fun δ => (1 + V ^ 2) + (-(2 * V)) * Real.cos δ := by
    funext δ; unfold drop2; ring
  rw [h]
  exact (BddLip.const _).add ((BddLip.const _).mul BddLip.cos)

namespace Limiter

variable {R X Imax : ℝ}

lemma power_bddLip (L : Limiter R X Imax) (hX : 0 < X) (hr : BddLip (L.r 1)) (hx : BddLip (L.x 1)) :
    BddLip (L.power 1) := by
  have h : L.power 1 = fun δ => ((Real.cos δ + (-1)) * L.r 1 δ + Real.sin δ * L.x 1 δ +
      R * drop2 1 δ) * (L.r 1 δ * L.r 1 δ + L.x 1 δ * L.x 1 δ)⁻¹ := by
    funext δ; rw [power_split, current_re, current_normSq]; ring
  rw [h]
  have hz : BddLip fun δ => L.r 1 δ * L.r 1 δ + L.x 1 δ * L.x 1 δ := (hr.mul hr).add (hx.mul hx)
  refine ((((BddLip.cos.add (BddLip.const _)).mul hr).add (BddLip.sin.mul hx)).add
    ((BddLip.const R).mul (drop2_bddLip 1))).mul (hz.inv (a := X ^ 2) (by positivity) fun δ => ?_)
  nlinarith [L.x_ge 1 δ, mul_self_nonneg (L.r 1 δ)]

/-- With no voltage left, the delivered power does not depend on the angle. -/
lemma power_zero (L : Limiter R X Imax) (hI : 0 < Imax) (δ δ' : ℝ) :
    L.power 0 δ = L.power 0 δ' := by
  have hd : ∀ y, drop2 0 y = 1 := fun y => by unfold drop2; ring
  have hz : ∀ y, L.r 0 y ^ 2 + L.x 0 y ^ 2 =
      if (1 : ℝ) ≤ Imax ^ 2 * (R ^ 2 + X ^ 2) then R ^ 2 + X ^ 2 else 1 / Imax ^ 2 := by
    intro y
    split_ifs with h
    · obtain ⟨h1, h2⟩ := L.idle 0 y (by rw [hd]; exact h)
      rw [h1, h2]
    · have := L.acts 0 y (by rw [hd]; exact not_le.mp h)
      rw [hd] at this
      rw [eq_div_iff (by positivity)]; linarith
  rw [power_split, power_split, current_normSq, current_normSq, hd, hd, hz, hz]
  ring

/-- For every start and every duration there is a motion through a fault that leaves no voltage. -/
theorem exists_faultRide (L : Limiter R X Imax) (hI : 0 < Imax)
    (hP : BddLip (L.power 1)) {τ mp Pset T : ℝ} (hτ : 0 < τ) (hmp : 0 < mp) (hT : 0 ≤ T) (δ0 : ℝ) :
    ∃ δ ω : ℝ → ℝ, δ 0 = δ0 ∧ FaultRide τ mp Pset (fun _ y => L.power 0 y) (L.power 1) T δ ω := by
  obtain ⟨C, K, hC, hK⟩ := hP
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hK0 : 0 ≤ K := by
    have := (abs_nonneg _).trans (hK 1 0)
    simpa using this
  -- the fault, in closed form
  set W : ℝ := mp * (Pset - L.power 0 0) with hW
  set ωf : ℝ → ℝ := fun t => W * (1 - Real.exp (-t / τ)) with hωf
  set δf : ℝ → ℝ := fun t => δ0 + W * (t - τ * (1 - Real.exp (-t / τ))) with hδf
  have hdω : ∀ t, HasDerivAt ωf ((-ωf t + mp * (Pset - L.power 0 (δf t))) / τ) t := by
    intro t
    convert ((hasDerivAt_decay τ t).const_sub 1).const_mul W using 1
    rw [L.power_zero hI (δf t) 0]
    simp only [hωf]
    field_simp
    ring
  have hdδ : ∀ t, HasDerivAt δf (ωf t) t := by
    intro t
    convert (((hasDerivAt_id t).sub (((hasDerivAt_decay τ t).const_sub 1).const_mul τ)).const_mul
      W).const_add δ0 using 1
    simp only [hωf]
    field_simp
  -- after the fault, with the rate clamped to a range it never leaves
  set B : ℝ := |ωf T| + mp * (|Pset| + C) with hB
  have hB0 : 0 ≤ B := by positivity
  have hdrive : ∀ y, |mp * (Pset - L.power 1 y)| ≤ mp * (|Pset| + C) := fun y => by
    rw [abs_mul, abs_of_pos hmp]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add le_rfl (hC y))) hmp.le
  set F : ℝ × ℝ → ℝ × ℝ := fun p => (TrajectoryExistence.clampR B p.2,
    (-TrajectoryExistence.clampR B p.2 + mp * (Pset - L.power 1 p.1)) / τ) with hF
  have hclip : ∀ x y : ℝ, |TrajectoryExistence.clampR B x - TrajectoryExistence.clampR B y|
      ≤ |x - y| := fun x y => by
    simpa [Real.dist_eq] using (TrajectoryExistence.clampR_lipschitz B).dist_le_mul x y
  have hclB : ∀ x, |TrajectoryExistence.clampR B x| ≤ B := fun x =>
    abs_le.mpr (TrajectoryExistence.clampR_mem hB0 x)
  have hFlip : LipschitzWith (Real.toNNReal (1 + (1 + mp * K) / τ)) F := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    have h1 : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
    have h2 : |p.2 - q.2| ≤ dist p q := by
      rw [Prod.dist_eq, Real.dist_eq p.2]; exact le_max_right _ _
    have hd := dist_nonneg (x := p) (y := q)
    have hcoef : 0 ≤ (1 + mp * K) / τ := by positivity
    rw [Real.coe_toNNReal _ (by positivity)]
    rw [Prod.dist_eq]
    apply max_le
    · rw [Real.dist_eq]
      calc _ ≤ |p.2 - q.2| := hclip _ _
        _ ≤ dist p q := h2
        _ ≤ _ := by nlinarith
    · rw [Real.dist_eq]
      have h3 : (F p).2 - (F q).2 = ((TrajectoryExistence.clampR B q.2 -
          TrajectoryExistence.clampR B p.2) + mp * (L.power 1 q.1 - L.power 1 p.1)) / τ := by
        simp only [hF]; ring
      rw [h3, abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
      have h4 := hclip q.2 p.2
      have h5 := hK q.1 p.1
      rw [abs_sub_comm] at h1 h2
      have h6 : |mp * (L.power 1 q.1 - L.power 1 p.1)| ≤ mp * (K * dist p q) := by
        rw [abs_mul, abs_of_pos hmp]
        exact mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left h1 hK0)) hmp.le
      have h7 : (1 + (1 + mp * K) / τ) * dist p q * τ = τ * dist p q + (1 + mp * K) * dist p q := by
        field_simp
        ring
      rw [h7]
      have h8 : 0 ≤ τ * dist p q := by positivity
      have := (abs_add (TrajectoryExistence.clampR B q.2 - TrajectoryExistence.clampR B p.2)
        (mp * (L.power 1 q.1 - L.power 1 p.1))).trans (add_le_add (h4.trans h2) h6)
      linarith
  have hFb : ∀ p, ‖F p‖ ≤ B + (B + mp * (|Pset| + C)) / τ := by
    intro p
    have h0 : 0 ≤ (B + mp * (|Pset| + C)) / τ := by positivity
    rw [Prod.norm_def]
    apply max_le
    · rw [Real.norm_eq_abs]; linarith [hclB p.2]
    · rw [Real.norm_eq_abs]
      simp only [hF]
      rw [abs_div, abs_of_pos hτ]
      have h1 := (abs_add (-TrajectoryExistence.clampR B p.2) (mp * (Pset - L.power 1 p.1))).trans
        (add_le_add ((abs_neg _).trans_le (hclB p.2)) (hdrive p.1))
      linarith [div_le_div_of_nonneg_right h1 hτ.le]
  obtain ⟨ψ, hψ0, hψ⟩ := TrajectoryExistence.exists_global_solution hFlip (by positivity) hFb
    (δf T, ωf T)
  have hψc : ContinuousOn ψ (Ici 0) := fun t ht =>
    (hψ t (by linarith [mem_Ici.mp ht])).continuousAt.continuousWithinAt
  have h2c : ContinuousOn (fun t => (ψ t).2) (Ici 0) := continuous_snd.comp_continuousOn hψc
  have hd2 : ∀ t, 0 < t → HasDerivAt (fun s => (ψ s).2) (F (ψ t)).2 t := fun t ht =>
    (hψ t (by linarith)).snd
  have hstart : |(ψ 0).2| ≤ B := by
    rw [hψ0]
    have : 0 ≤ mp * (|Pset| + C) := by positivity
    simp only [hB]; linarith
  have hBdrive : mp * (|Pset| + C) ≤ B := by simp only [hB]; linarith [abs_nonneg (ωf T)]
  have hup : ∀ t, 0 ≤ t → (ψ t).2 ≤ B := by
    apply le_of_no_growth_Ici h2c hd2 (abs_le.mp hstart).2
    intro t _ hgt
    have h1 : TrajectoryExistence.clampR B (ψ t).2 = B := by
      unfold TrajectoryExistence.clampR
      rw [min_eq_left hgt.le, max_eq_right (by linarith)]
    simp only [hF, h1]
    exact div_nonpos_of_nonpos_of_nonneg
      (by linarith [(abs_le.mp (hdrive (ψ t).1)).2]) hτ.le
  have hdown : ∀ t, 0 ≤ t → -(ψ t).2 ≤ B := by
    apply le_of_no_growth_Ici h2c.neg (fun t ht => (hd2 t ht).neg) (by linarith [(abs_le.mp hstart).1])
    intro t _ hgt
    have h1 : TrajectoryExistence.clampR B (ψ t).2 = -B := by
      unfold TrajectoryExistence.clampR
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    simp only [hF, h1]
    have : 0 ≤ (- -B + mp * (Pset - L.power 1 (ψ t).1)) / τ :=
      div_nonneg (by linarith [(abs_le.mp (hdrive (ψ t).1)).1]) hτ.le
    linarith
  have hclamp : ∀ t, 0 ≤ t → TrajectoryExistence.clampR B (ψ t).2 = (ψ t).2 := fun t ht =>
    TrajectoryExistence.clampR_eq (abs_le.mpr ⟨by linarith [hdown t ht], hup t ht⟩)
  -- glue the two parts
  have hψm : Continuous fun t : ℝ => ψ (max 0 (t - T)) :=
    hψc.comp_continuous (by fun_prop) fun t => mem_Ici.mpr (le_max_left _ _)
  have hδfc : Continuous δf := continuous_iff_continuousAt.mpr fun t => (hdδ t).continuousAt
  have hωfc : Continuous ωf := continuous_iff_continuousAt.mpr fun t => (hdω t).continuousAt
  set δ : ℝ → ℝ := fun t => if t ≤ T then δf t else (ψ (max 0 (t - T))).1 with hδ
  set ω : ℝ → ℝ := fun t => if t ≤ T then ωf t else (ψ (max 0 (t - T))).2 with hω
  have hδc : Continuous δ := hδfc.if_le (continuous_fst.comp hψm) continuous_id continuous_const
    (fun t ht => by subst ht; simp [hψ0])
  have hωc : Continuous ω := hωfc.if_le (continuous_snd.comp hψm) continuous_id continuous_const
    (fun t ht => by subst ht; simp [hψ0])
  have hbefore : ∀ t, t < T → δ =ᶠ[𝓝 t] δf ∧ ω =ᶠ[𝓝 t] ωf := fun t ht =>
    ⟨(eventually_lt_nhds ht).mono fun s hs => if_pos hs.le,
      (eventually_lt_nhds ht).mono fun s hs => if_pos hs.le⟩
  have hafter : ∀ t, T < t → δ =ᶠ[𝓝 t] (fun s => (ψ (s - T)).1) ∧
      ω =ᶠ[𝓝 t] (fun s => (ψ (s - T)).2) := fun t ht =>
    ⟨(eventually_gt_nhds ht).mono fun s hs => by
        simp only [hδ, if_neg (not_le.mpr hs), max_eq_right (sub_nonneg.mpr (le_of_lt hs))],
      (eventually_gt_nhds ht).mono fun s hs => by
        simp only [hω, if_neg (not_le.mpr hs), max_eq_right (sub_nonneg.mpr (le_of_lt hs))]⟩
  have hshift : ∀ t, T ≤ t → HasDerivAt (fun s => ψ (s - T)) (F (ψ (t - T))) t := fun t ht => by
    have h1 := hψ (t - T) (by linarith)
    simpa using h1.scomp t ((hasDerivAt_id t).sub_const T)
  refine ⟨δ, ω, ?_, ?_⟩
  · simp [hδ, hT, hδf]
  · refine ⟨hδc.continuousOn, hωc.continuousOn, ?_, ?_, ?_, ?_⟩
    · intro t _
      rcases lt_trichotomy t T with h | h | h
      · rw [(hbefore t h).2.eq_of_nhds]
        exact (hdδ t).congr_of_eventuallyEq (hbefore t h).1
      · -- at clearing the two parts meet with the same slope
        subst h
        have hωT : ω t = ωf t := if_pos le_rfl
        have hl : HasDerivWithinAt δ (ω t) (Iic t) t := by
          rw [hωT]
          exact (hdδ t).hasDerivWithinAt.congr (fun s hs => if_pos hs) (if_pos le_rfl)
        have hr : HasDerivWithinAt δ (ω t) (Ici t) t := by
          have h1 : HasDerivAt (fun s => (ψ (s - t)).1) (ω t) t := by
            have h2 := (hshift t le_rfl).fst
            simp only [hF, sub_self] at h2
            rw [hclamp 0 le_rfl, hψ0] at h2
            rw [hωT]; exact h2
          have h3 : ∀ s ∈ Ici t, δ s = (ψ (s - t)).1 := fun s hs => by
            rcases eq_or_lt_of_le (mem_Ici.mp hs) with h4 | h4
            · subst h4; simp [hδ, hψ0]
            · simp only [hδ, if_neg (not_le.mpr h4), max_eq_right (sub_nonneg.mpr (le_of_lt h4))]
          exact h1.hasDerivWithinAt.congr h3 (h3 t left_mem_Ici)
        have := hl.union hr
        rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
      · rw [(hafter t h).2.eq_of_nhds]
        have h1 : HasDerivAt (fun s => (ψ (s - T)).1) (F (ψ (t - T))).1 t := (hshift t h.le).fst
        simp only [hF] at h1
        rw [hclamp (t - T) (by linarith)] at h1
        exact h1.congr_of_eventuallyEq (hafter t h).1
    · intro t _ h
      rw [(hbefore t h).2.eq_of_nhds, (hbefore t h).1.eq_of_nhds]
      exact ((hdω t).congr_of_eventuallyEq (hbefore t h).2).hasDerivWithinAt
    · intro t h
      rw [(hafter t h).2.eq_of_nhds, (hafter t h).1.eq_of_nhds]
      have h1 : HasDerivAt (fun s => (ψ (s - T)).2) (F (ψ (t - T))).2 t := (hshift t h.le).snd
      simp only [hF] at h1
      rw [hclamp (t - T) (by linarith)] at h1
      exact h1.congr_of_eventuallyEq (hafter t h).2
    · simp [hω, hT, hωf]

end Limiter

lemma limitTerm_bddLip (Imax c : ℝ) : BddLip fun δ => drop2 1 δ / Imax ^ 2 - c := by
  have h : (fun δ => drop2 1 δ / Imax ^ 2 - c) = fun δ => (Imax ^ 2)⁻¹ * drop2 1 δ + (-c) := by
    funext δ; ring
  rw [h]
  exact ((BddLip.const _).mul (drop2_bddLip 1)).add (BddLip.const _)

/-- A motion exists for the circular limit, on a grid with some resistance. -/
theorem addedResistance_ride {R X Imax τ mp Pset T : ℝ} (hR : 0 < R) (hX : 0 < X) (hI : 0 < Imax)
    (hτ : 0 < τ) (hmp : 0 < mp) (hT : 0 ≤ T) (δ0 : ℝ) :
    let L := addedResistance (X := X) hR.le hI
    ∃ δ ω : ℝ → ℝ, δ 0 = δ0 ∧ FaultRide τ mp Pset (fun _ y => L.power 0 y) (L.power 1) T δ ω :=
  Limiter.exists_faultRide _ hI (Limiter.power_bddLip _ hX
    ((limitTerm_bddLip Imax (X ^ 2)).sqrt_max hR) (BddLip.const X)) hτ hmp hT δ0

/-- A motion exists for the virtual reactance. -/
theorem addedReactance_ride {R X Imax τ mp Pset T : ℝ} (hX : 0 < X) (hI : 0 < Imax)
    (hτ : 0 < τ) (hmp : 0 < mp) (hT : 0 ≤ T) (δ0 : ℝ) :
    let L := addedReactance (R := R) hX.le hI
    ∃ δ ω : ℝ → ℝ, δ 0 = δ0 ∧ FaultRide τ mp Pset (fun _ y => L.power 0 y) (L.power 1) T δ ω :=
  Limiter.exists_faultRide _ hI (Limiter.power_bddLip _ hX (BddLip.const R)
    ((limitTerm_bddLip Imax (R ^ 2)).sqrt_max hX)) hτ hmp hT δ0

end DroopMicrogrid.ClearingTime

#print axioms DroopMicrogrid.ClearingTime.addedResistance_ride
#print axioms DroopMicrogrid.ClearingTime.addedReactance_ride
