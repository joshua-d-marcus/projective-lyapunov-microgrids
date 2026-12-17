import Mathlib.Tactic
import ProjectiveCBF

/-!
# The projective CBF filter on a concrete grid-forming inverter model (issue #10)

`ProjectiveCBF.lean` proves generic facts about the closed-form filter `cbfFilter` and a generic
barrier invariance lemma. This module applies them to the model simulated in
`scripts/projective_cbf_sim.py`:

    dz/dt = ω,
    dω/dt = -2 ω - (sin(4/5 + z) - sin(4/5)) - (2/5) (cos(4/5) - cos(4/5 + z)) + u,

(M = 1, D = 2, B = 1, G = 2/5, equilibrium angle u* = 4/5, control u entering the frequency
equation), with the barrier `E = c L - N`, `N = e^T Q e`, `L = 1 - 3 z`,
`Q = [[47/20, 9/20], [9/20, 21/20]]`, `c = 6/25` and class-K gain `α = 5/2`, all as in that script.

PROVED (`cbf_inverter_safe`): if the state follows the model with `u(t) = cbfFilter a b u_nom(t)`,
where `a = ∂E/∂ω` and `b = ∇E · f + α E` are evaluated at the current state, for ANY nominal
control `u_nom`, and starts in `Ω_c = {E ≥ 0}`, then it stays in `Ω_c` for all `t ≥ 0`, and hence
`|u* + z| ≤ 6/5` and `|ω| ≤ 6/5` (the safe box of the script).

The solution is a hypothesis (existence is not proved; the filter is discontinuous where `a = 0`).
Where `a = 0` the filter cannot act; there the proof uses that `b ≥ 0` on the part of the line
`a = 0` with `E ≥ -1/100`, so the barrier condition holds on a neighbourhood of `Ω_c`.

Zero `sorry`, zero `native_decide`; axioms audited by `#print axioms` below.
-/

namespace DroopMicrogrid.ProjectiveCBFInverter

open DroopMicrogrid.ProjectiveCBF

/-! ### Model, barrier and filter -/

/-- Uncontrolled frequency dynamics (drift). -/
noncomputable def f_om (z ω : ℝ) : ℝ :=
  -2 * ω - (Real.sin (4 / 5 + z) - Real.sin (4 / 5)) - (2 / 5 : ℝ) * (Real.cos (4 / 5) - Real.cos (4 / 5 + z))

/-- Barrier `E = c L - N`. -/
noncomputable def E (z ω : ℝ) : ℝ :=
  (6 / 25 : ℝ) * (1 - 3 * z) - ((47 / 20 : ℝ) * z ^ 2 + (9 / 10 : ℝ) * z * ω + (21 / 20 : ℝ) * ω ^ 2)

/-- `∂E/∂z`. -/
noncomputable def Ez (z ω : ℝ) : ℝ := -(18 / 25 : ℝ) - (47 / 10 : ℝ) * z - (9 / 10 : ℝ) * ω

/-- `∂E/∂ω`, the coefficient `a` of the control in `dE/dt`. -/
noncomputable def Eω (z ω : ℝ) : ℝ := -(9 / 10 : ℝ) * z - (21 / 10 : ℝ) * ω

/-- `b = ∇E · f + α E` with `α = 5/2`. -/
noncomputable def bcoef (z ω : ℝ) : ℝ := Ez z ω * ω + Eω z ω * f_om z ω + (5 / 2 : ℝ) * E z ω

/-- The filtered control: `cbfFilter` of `ProjectiveCBF` with one input channel. -/
noncomputable def uSafe (z ω un : ℝ) : ℝ :=
  cbfFilter (m := 1) (fun _ => Eω z ω) (fun _ => un) (bcoef z ω) 0

/-! ### The filter keeps `a u + b ≥ 0` near `Ω_c` -/

/-- On the line `a = 0` (where the filter cannot act), `b ≥ 0` whenever `E ≥ -1/100`. -/
lemma bcoef_nonneg_of_a_zero (z ω : ℝ) (ha : Eω z ω = 0) (hE : -(1 / 100 : ℝ) ≤ E z ω) :
    0 ≤ bcoef z ω := by
  have hω : ω = -(3 / 7 : ℝ) * z := by unfold Eω at ha; linarith
  have hb : bcoef z ω = -(3473 / 980 : ℝ) * z ^ 2 - (261 / 175 : ℝ) * z + 3 / 5 := by
    unfold bcoef; rw [ha]; unfold Ez E; rw [hω]; ring
  have hE1 : E z ω = -(151 / 70 : ℝ) * z ^ 2 - (18 / 25 : ℝ) * z + 6 / 25 := by
    unfold E; rw [hω]; ring
  rw [hE1] at hE
  rw [hb]
  -- b - (17/10) (E + 1/100) = (151/1225) z^2 - (234/875) z + 7/40 > 0
  nlinarith [sq_nonneg (z - (819 / 755 : ℝ))]

lemma filter_margin (z ω un : ℝ) (hE : -(1 / 100 : ℝ) ≤ E z ω) :
    0 ≤ Eω z ω * uSafe z ω un + bcoef z ω := by
  by_cases ha : Eω z ω = 0
  · rw [ha, zero_mul, zero_add]; exact bcoef_nonneg_of_a_zero z ω ha hE
  · have hv := cbf_closed_form_filter_valid (m := 1) (fun _ => Eω z ω) (fun _ => un) (bcoef z ω)
      (Or.inl (fun h => ha (congrFun h 0)))
    rw [Fin.sum_univ_one] at hv
    exact hv

/-! ### A local barrier invariance lemma -/

/-- If `g(0) ≥ 0` and `g' ≥ -α g` holds wherever `g ≥ -δ` (for some `δ > 0`), then `g ≥ 0`
for all `t ≥ 0`. -/
theorem barrier_local_invariant (g gdot : ℝ → ℝ) (α δ : ℝ) (hδ : 0 < δ)
    (hg0 : 0 ≤ g 0)
    (h_deriv : ∀ t, 0 ≤ t → HasDerivAt g (gdot t) t)
    (h_cbf : ∀ t, 0 ≤ t → -δ ≤ g t → -α * g t ≤ gdot t) :
    ∀ t, 0 ≤ t → 0 ≤ g t := by
  intro t1 ht1
  by_contra hneg
  push_neg at hneg
  have hcont : ContinuousOn g (Set.Icc 0 t1) :=
    fun s hs => (h_deriv s hs.1).continuousAt.continuousWithinAt
  -- Last time in [0, t1] at which g ≥ 0.
  let A : Set ℝ := {s | s ∈ Set.Icc 0 t1 ∧ 0 ≤ g s}
  have hA_ne : A.Nonempty := ⟨0, ⟨le_refl 0, ht1⟩, hg0⟩
  have hA_bdd : BddAbove A := ⟨t1, fun s hs => hs.1.2⟩
  have hA_closed : IsClosed A := by
    have := hcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0 : ℝ)))
    simpa [A, Set.preimage, Set.inter_def] using this
  let T := sSup A
  have hT_mem : T ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have hT_lt : T < t1 := lt_of_le_of_ne hT_mem.1.2 (fun h => by
    have := hT_mem.2; rw [h] at this; linarith)
  have hT_nn : 0 ≤ T := hT_mem.1.1
  have hgT : 0 ≤ g T := hT_mem.2
  -- After T (up to t1) g is negative.
  have h_after : ∀ s, T < s → s ≤ t1 → g s < 0 := by
    intro s hTs hs1
    by_contra hge; push_neg at hge
    have : s ≤ T := le_csSup hA_bdd ⟨⟨le_trans hT_nn hTs.le, hs1⟩, hge⟩
    linarith
  -- Near T, g ≥ -δ.
  have hcT : ContinuousAt g T := (h_deriv T hT_nn).continuousAt
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp hcT δ hδ
  set s1 := min t1 (T + ε / 2) with hs1_def
  have hTs1 : T < s1 := lt_min hT_lt (by linarith)
  have hs1_le : s1 ≤ t1 := min_le_left _ _
  have h_near : ∀ s, T ≤ s → s ≤ s1 → -δ ≤ g s := by
    intro s hTs hss1
    have hd : dist s T < ε := by
      rw [Real.dist_eq, abs_lt]; constructor
      · linarith
      · have : s1 ≤ T + ε / 2 := min_le_right _ _
        linarith
    have := hball hd
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.1]
  -- h(t) = exp(α t) g(t) is nondecreasing on [T, s1].
  let h : ℝ → ℝ := fun t => Real.exp (α * t) * g t
  have hh_deriv : ∀ t, 0 ≤ t → HasDerivAt h (Real.exp (α * t) * (gdot t + α * g t)) t := by
    intro t ht
    have he : HasDerivAt (fun s => Real.exp (α * s)) (Real.exp (α * t) * α) t := by
      simpa using (Real.hasDerivAt_exp (α * t)).comp t ((hasDerivAt_id t).const_mul α)
    convert he.mul (h_deriv t ht) using 1; ring
  have hh_mono : MonotoneOn h (Set.Icc T s1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc T s1)
    · exact fun t ht => (hh_deriv t (le_trans hT_nn ht.1)).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Icc] at ht
      exact (hh_deriv t (le_trans hT_nn ht.1.le)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [(hh_deriv t (le_trans hT_nn ht.1.le)).deriv]
      have hc := h_cbf t (le_trans hT_nn ht.1.le) (h_near t ht.1.le ht.2.le)
      exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have hle : h T ≤ h s1 := hh_mono ⟨le_refl T, hTs1.le⟩ ⟨hTs1.le, le_refl s1⟩ hTs1.le
  have hhT : 0 ≤ h T := mul_nonneg (Real.exp_pos _).le hgT
  have hs1_neg : g s1 < 0 := h_after s1 hTs1 hs1_le
  have : h s1 < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hs1_neg
  linarith

/-! ### Safe box from the barrier -/

theorem omega_subset_box (z ω : ℝ) (hE : 0 ≤ E z ω) :
    |4 / 5 + z| ≤ 6 / 5 ∧ |ω| ≤ 6 / 5 := by
  have hzhi : z ≤ 2 / 5 := by
    have hP : 0 ≤ (17 / 50 : ℝ) * ((1 : ℝ) + (-41 / 34 : ℝ) * (z)) ^ 2 +
        (633 / 6800 : ℝ) * (z + (255 / 211 : ℝ) * (ω)) ^ 2 + (267 / 2110 : ℝ) * (ω) ^ 2 := by positivity
    have hid : (2 / 5 - z) - (1 / 4 : ℝ) * E z ω = (17 / 50 : ℝ) * ((1 : ℝ) + (-41 / 34 : ℝ) * (z)) ^ 2 +
        (633 / 6800 : ℝ) * (z + (255 / 211 : ℝ) * (ω)) ^ 2 + (267 / 2110 : ℝ) * (ω) ^ 2 := by
      unfold E; ring
    nlinarith
  have hzlo : -2 ≤ z := by
    have hP : 0 ≤ (247 / 125 : ℝ) * ((1 : ℝ) + (67 / 247 : ℝ) * (z)) ^ 2 +
        (22133 / 247000 : ℝ) * (z + (11115 / 22133 : ℝ) * (ω)) ^ 2 + (182379 / 2213300 : ℝ) * (ω) ^ 2 := by
      positivity
    have hid : (2 + z) - (1 / 10 : ℝ) * E z ω = (247 / 125 : ℝ) * ((1 : ℝ) + (67 / 247 : ℝ) * (z)) ^ 2 +
        (22133 / 247000 : ℝ) * (z + (11115 / 22133 : ℝ) * (ω)) ^ 2 + (182379 / 2213300 : ℝ) * (ω) ^ 2 := by
      unfold E; ring
    nlinarith
  have hohi : ω ≤ 6 / 5 := by
    have hP : 0 ≤ (57 / 50 : ℝ) * ((1 : ℝ) + (3 / 38 : ℝ) * (z) + (-25 / 57 : ℝ) * (ω)) ^ 2 +
        (4411 / 7600 : ℝ) * (z + (105 / 401 : ℝ) * (ω)) ^ 2 + (41 / 12030 : ℝ) * (ω) ^ 2 := by positivity
    have hid : (6 / 5 - ω) - (1 / 4 : ℝ) * E z ω = (57 / 50 : ℝ) * ((1 : ℝ) + (3 / 38 : ℝ) * (z) + (-25 / 57 : ℝ) * (ω)) ^ 2 +
        (4411 / 7600 : ℝ) * (z + (105 / 401 : ℝ) * (ω)) ^ 2 + (41 / 12030 : ℝ) * (ω) ^ 2 := by
      unfold E; ring
    nlinarith
  have holo : -(6 / 5) ≤ ω := by
    have hP : 0 ≤ (57 / 50 : ℝ) * ((1 : ℝ) + (3 / 38 : ℝ) * (z) + (25 / 57 : ℝ) * (ω)) ^ 2 +
        (4411 / 7600 : ℝ) * (z + (555 / 4411 : ℝ) * (ω)) ^ 2 + (4501 / 132330 : ℝ) * (ω) ^ 2 := by positivity
    have hid : (6 / 5 + ω) - (1 / 4 : ℝ) * E z ω = (57 / 50 : ℝ) * ((1 : ℝ) + (3 / 38 : ℝ) * (z) + (25 / 57 : ℝ) * (ω)) ^ 2 +
        (4411 / 7600 : ℝ) * (z + (555 / 4411 : ℝ) * (ω)) ^ 2 + (4501 / 132330 : ℝ) * (ω) ^ 2 := by
      unfold E; ring
    nlinarith
  constructor
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

/-! ### Closed-loop safety -/

/-- **CBF safety on the inverter model.** For any nominal control `u_nom`, every solution of the
closed loop with the filtered control that starts in `Ω_c` stays in `Ω_c`, and so inside the
safe box `|u* + z| ≤ 6/5`, `|ω| ≤ 6/5`, for all `t ≥ 0`. -/
theorem cbf_inverter_safe (u_nom : ℝ → ℝ) (z ω : ℝ → ℝ)
    (hz : ∀ t, 0 ≤ t → HasDerivAt z (ω t) t)
    (hω : ∀ t, 0 ≤ t → HasDerivAt ω (f_om (z t) (ω t) + uSafe (z t) (ω t) (u_nom t)) t)
    (h0 : 0 ≤ E (z 0) (ω 0)) :
    ∀ t, 0 ≤ t → 0 ≤ E (z t) (ω t) ∧ |4 / 5 + z t| ≤ 6 / 5 ∧ |ω t| ≤ 6 / 5 := by
  let g : ℝ → ℝ := fun t => E (z t) (ω t)
  let gdot : ℝ → ℝ := fun t =>
    Ez (z t) (ω t) * ω t + Eω (z t) (ω t) * (f_om (z t) (ω t) + uSafe (z t) (ω t) (u_nom t))
  have h_deriv : ∀ t, 0 ≤ t → HasDerivAt g (gdot t) t := by
    intro t ht
    have h1 := hz t ht
    have h2 := hω t ht
    have := (((hasDerivAt_const t (6 / 25 : ℝ)).mul ((hasDerivAt_const t (1 : ℝ)).sub (h1.const_mul (3 : ℝ)))).sub
      ((((h1.pow 2).const_mul (47 / 20 : ℝ)).add ((h1.mul h2).const_mul (9 / 10 : ℝ))).add
        ((h2.pow 2).const_mul (21 / 20 : ℝ))))
    convert this using 1
    · funext s; simp only [g, E]; ring
    · simp only [gdot, Ez, Eω]; ring
  have h_cbf : ∀ t, 0 ≤ t → -(1 / 100 : ℝ) ≤ g t → -(5 / 2 : ℝ) * g t ≤ gdot t := by
    intro t _ hg
    have hm := filter_margin (z t) (ω t) (u_nom t) hg
    simp only [g, gdot]
    unfold bcoef at hm
    nlinarith [hm]
  have hinv := barrier_local_invariant g gdot (5 / 2) (1 / 100) (by norm_num) h0 h_deriv h_cbf
  intro t ht
  exact ⟨hinv t ht, omega_subset_box (z t) (ω t) (hinv t ht)⟩

#print axioms bcoef_nonneg_of_a_zero
#print axioms filter_margin
#print axioms barrier_local_invariant
#print axioms omega_subset_box
#print axioms cbf_inverter_safe

end DroopMicrogrid.ProjectiveCBFInverter
