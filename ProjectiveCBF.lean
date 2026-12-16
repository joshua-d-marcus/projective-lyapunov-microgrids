import Mathlib.Tactic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Online Projective Control Barrier Function (CBF) Safety Filter (Ext 3, v5.0)

Proves in Lean 4 that the closed-form 1-line projection onto the projective CBF
half-space `aᵀ u + b ≥ 0` (where `E(x) = c L(x) - N(x) ≥ 0`) is:
  1. **Feasible (`cbf_closed_form_filter_valid`)**: satisfies `aᵀ u_safe + b ≥ 0`
     whenever `a ≠ 0` (or `0 ≤ aᵀ u_nom + b`).
  2. **Minimum-Norm Optimal (`cbf_closed_form_min_norm`)**: `‖u_safe - u_nom‖² ≤ ‖u - u_nom‖²`
     for every safe control `u` satisfying `aᵀ u + b ≥ 0`.
  3. **Forward Invariant (`cbf_barrier_forward_invariant`)**: any differentiable trajectory
     whose barrier `E(φ t)` satisfies `d/dt E(φ t) ≥ -α E(φ t)` stays in `E ≥ 0` for all `t ≥ 0`.

**ZERO `sorry`s, ZERO `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.**
-/

namespace DroopMicrogrid.ProjectiveCBF

open Filter

section ClosedFormProjection

private def dot {m : ℕ} (a b : Fin m → ℝ) : ℝ := ∑ i : Fin m, a i * b i
private def normSq {m : ℕ} (a : Fin m → ℝ) : ℝ := ∑ i : Fin m, (a i) ^ 2

noncomputable def cbfFilter {m : ℕ} (a u_nom : Fin m → ℝ) (b : ℝ) : Fin m → ℝ :=
  let margin := dot a u_nom + b
  if 0 ≤ margin then u_nom
  else
    let a2 := normSq a
    if a2 = 0 then u_nom
    else fun i => u_nom i - (margin / a2) * a i

private lemma dot_sub_left {m : ℕ} (a u v : Fin m → ℝ) :
    dot a (fun i => u i - v i) = dot a u - dot a v := by
  unfold dot; simp only [mul_sub, Finset.sum_sub_distrib]

private lemma dot_smul_right {m : ℕ} (a b : Fin m → ℝ) (s : ℝ) :
    dot a (fun i => s * b i) = s * dot a b := by
  unfold dot
  simp_rw [← mul_assoc, mul_comm (a _) s, mul_assoc, ← Finset.mul_sum]

private lemma dot_self_eq_normSq {m : ℕ} (a : Fin m → ℝ) :
    dot a a = normSq a := by
  unfold dot normSq; simp only [sq]

/-- **Closed-Form CBF Filter Feasibility**:
    Whenever `a ≠ 0` (so `‖a‖² > 0`) or the nominal control is already safe,
    `u_safe = cbfFilter a u_nom b` satisfies `aᵀ u_safe + b ≥ 0`. -/
theorem cbf_closed_form_filter_valid {m : ℕ} (a u_nom : Fin m → ℝ) (b : ℝ)
    (h_nz : a ≠ 0 ∨ 0 ≤ (∑ i : Fin m, a i * u_nom i) + b) :
    0 ≤ (∑ i : Fin m, a i * cbfFilter a u_nom b i) + b := by
  change 0 ≤ dot a (cbfFilter a u_nom b) + b
  unfold cbfFilter; dsimp only
  split_ifs with h_safe h_zero
  · exact h_safe
  · exfalso
    rcases h_nz with ha | hs
    · apply ha; ext i
      have hsq : (a i) ^ 2 ≤ normSq a :=
        Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
      have ha0 : (a i) ^ 2 ≤ 0 := by linarith
      exact sq_eq_zero_iff.mp (le_antisymm ha0 (sq_nonneg (a i)))
    · exact h_safe hs
  · have ha2_pos : 0 < normSq a := by
      have hnn : 0 ≤ normSq a := Finset.sum_nonneg (fun j _ => sq_nonneg (a j))
      exact lt_of_le_of_ne hnn (Ne.symm h_zero)
    have hd : dot a (fun i => u_nom i - (dot a u_nom + b) / normSq a * a i) =
        dot a u_nom - (dot a u_nom + b) / normSq a * normSq a := by
      rw [dot_sub_left, dot_smul_right, dot_self_eq_normSq]
    rw [hd]
    have hmul : (dot a u_nom + b) / normSq a * normSq a = dot a u_nom + b :=
      div_mul_cancel₀ _ (ne_of_gt ha2_pos)
    linarith

/-- **Closed-Form CBF Filter Minimum-Norm Optimality**:
    For every safe control `u` satisfying `aᵀ u + b ≥ 0`, the closed-form projection
    `u_safe = cbfFilter a u_nom b` minimizes `‖u - u_nom‖²`. -/
theorem cbf_closed_form_min_norm {m : ℕ} (a u_nom u : Fin m → ℝ) (b : ℝ)
    (hu : 0 ≤ (∑ i : Fin m, a i * u i) + b) :
    (∑ i : Fin m, (cbfFilter a u_nom b i - u_nom i) ^ 2) ≤
      (∑ i : Fin m, (u i - u_nom i) ^ 2) := by
  unfold cbfFilter; dsimp only
  split_ifs with h_safe h_zero
  · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    exact Finset.sum_nonneg (fun (i : Fin m) _ => sq_nonneg (u i - u_nom i))
  · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    exact Finset.sum_nonneg (fun (i : Fin m) _ => sq_nonneg (u i - u_nom i))
  · have ha2_pos : 0 < normSq a :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun j _ => sq_nonneg (a j))) (Ne.symm h_zero)
    set s := (dot a u_nom + b) / normSq a
    have hs_neg : s < 0 := div_neg_of_neg_of_pos (lt_of_not_ge h_safe) ha2_pos
    have h_lhs : (∑ i : Fin m, (u_nom i - s * a i - u_nom i) ^ 2) = s ^ 2 * normSq a := by
      have h1 : ∀ i : Fin m, (u_nom i - s * a i - u_nom i) ^ 2 = s ^ 2 * (a i) ^ 2 := by
        intro i; ring
      simp_rw [h1, ← Finset.mul_sum]; rfl
    rw [h_lhs]
    -- 0 ≤ ∑ ((u_i - u_nom_i) + s * a_i)^2 = ‖u - u_nom‖^2 + 2*s*aᵀ(u - u_nom) + s^2 * ‖a‖^2
    have h_sq_nn : 0 ≤ ∑ i : Fin m, ((u i - u_nom i) + s * a i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have h_exp : (∑ i : Fin m, ((u i - u_nom i) + s * a i) ^ 2) =
        (∑ i : Fin m, (u i - u_nom i) ^ 2) + 2 * s * (dot a u - dot a u_nom) + s ^ 2 * normSq a := by
      have h1 : ∀ i : Fin m, ((u i - u_nom i) + s * a i) ^ 2 =
          (u i - u_nom i) ^ 2 + 2 * s * (a i * u i - a i * u_nom i) + s ^ 2 * (a i) ^ 2 := by
        intro i; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      rfl
    have h_dot_diff : s * (dot a u - dot a u_nom) ≤ -s ^ 2 * normSq a := by
      have hu' : 0 ≤ dot a u + b := hu
      have hd : -(dot a u_nom + b) ≤ dot a u - dot a u_nom := by linarith
      have hs_mul : s * (dot a u - dot a u_nom) ≤ s * (-(dot a u_nom + b)) :=
        mul_le_mul_of_nonpos_left hd (le_of_lt hs_neg)
      have heq : s * (-(dot a u_nom + b)) = -s ^ 2 * normSq a := by
        dsimp only [s]; field_simp [ne_of_gt ha2_pos]; ring
      linarith
    linarith

end ClosedFormProjection

section BarrierForwardInvariance

/-- **Projective CBF Forward Invariance Theorem**:
    For any differentiable barrier evaluation `g(t) = E(φ t)` satisfying `g(0) ≥ 0` and
    `g'(t) ≥ -α * g(t)` for all `t ≥ 0`, we have `g(t) ≥ exp(-α * t) * g(0) ≥ 0` for all `t ≥ 0`.
    Hence `φ(t) ∈ Ω_c ⊆ S` for all `t ≥ 0`. -/
theorem cbf_barrier_forward_invariant
    (g gdot : ℝ → ℝ) (α : ℝ)
    (hg0 : 0 ≤ g 0)
    (h_deriv : ∀ t, 0 ≤ t → HasDerivAt g (gdot t) t)
    (h_cbf : ∀ t, 0 ≤ t → -α * g t ≤ gdot t) :
    ∀ t, 0 ≤ t → 0 ≤ g t := by
  let h : ℝ → ℝ := fun t => Real.exp (α * t) * g t
  have hh_deriv : ∀ t, 0 ≤ t → HasDerivAt h (Real.exp (α * t) * (gdot t + α * g t)) t := by
    intro t ht
    have he : HasDerivAt (fun s => Real.exp (α * s)) (Real.exp (α * t) * α) t := by
      simpa using (Real.hasDerivAt_exp (α * t)).comp t ((hasDerivAt_id t).const_mul α)
    convert he.mul (h_deriv t ht) using 1; ring
  have hh_cont : ContinuousOn h (Set.Ici 0) :=
    fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt
  have hh_mono : MonotoneOn h (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hh_cont
    · intro t ht; rw [interior_Ici] at ht
      exact (hh_deriv t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      have hdt := (hh_deriv t (le_of_lt ht)).deriv
      rw [hdt]
      exact mul_nonneg (Real.exp_pos _).le (by linarith [h_cbf t (le_of_lt ht)])
  intro t ht
  have hle : h 0 ≤ h t := hh_mono (Set.left_mem_Ici) ht ht
  have h0_nn : 0 ≤ h 0 := by simp [h, hg0]
  have h_nn : 0 ≤ Real.exp (α * t) * g t := le_trans h0_nn hle
  exact nonneg_of_mul_nonneg_right h_nn (Real.exp_pos (α * t))

end BarrierForwardInvariance

#print axioms cbf_closed_form_filter_valid
#print axioms cbf_closed_form_min_norm
#print axioms cbf_barrier_forward_invariant

end DroopMicrogrid.ProjectiveCBF
