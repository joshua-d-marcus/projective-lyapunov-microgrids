import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Existence of solutions for the smooth benchmarks

`exists_global_solution`: a bounded, globally Lipschitz autonomous field has a solution through
any initial point, defined and differentiable on `(-1, ∞)` (Picard–Lindelöf on `[-1, n+1]` for
every `n`, glued by Gronwall uniqueness).

`exists_solution_in_omega`: for a `C¹` field and a set `Ω` contained in a compact convex set
with a Lipschitz retraction fixing `Ω`, any invariance theorem that only uses the ODE at times
when the path is in `Ω` yields a solution of the original field from every point of `Ω`,
staying in `Ω` for all `t ≥ 0`.
-/

open Set Filter Topology Metric NNReal

namespace DroopMicrogrid.TrajectoryExistence

variable {d : ℕ}
local notation "Rd" => (Fin d → ℝ)

/-- Global existence for a bounded, globally Lipschitz autonomous field, on `(-1, ∞)`. -/
theorem exists_global_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E → E} {K : ℝ≥0} {C : ℝ}
    (hF : LipschitzWith K F) (hC : 0 ≤ C) (hb : ∀ x, ‖F x‖ ≤ C) (x₀ : E) :
    ∃ ψ : ℝ → E, ψ 0 = x₀ ∧ ∀ t, -1 < t → HasDerivAt ψ (F (ψ t)) t := by
  have hpl : ∀ n : ℕ, IsPicardLindelof (fun _ => F) (-1) 0 ((n : ℝ) + 1) x₀ K
      (C * ((n : ℝ) + 2)) C := fun n =>
    { ht₀ := ⟨by norm_num, by positivity⟩
      hR := by positivity
      lipschitz := fun _ _ => hF.lipschitzOnWith
      cont := fun _ _ => continuousOn_const
      norm_le := fun _ _ x _ => hb x
      C_mul_le_R := by
        apply mul_le_mul_of_nonneg_left _ hC
        have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
        apply max_le <;> linarith }
  choose g hg0 hg using fun n => (hpl n).exists_forall_hasDerivWithinAt_Icc_eq x₀
  -- derivative at interior points
  have hgd : ∀ n : ℕ, ∀ t ∈ Ioo (-1 : ℝ) ((n : ℝ) + 1), HasDerivAt (g n) (F (g n t)) t :=
    fun n t ht => (hg n t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hgc : ∀ n : ℕ, ContinuousOn (g n) (Icc (-1 : ℝ) ((n : ℝ) + 1)) :=
    fun n t ht => (hg n t ht).continuousWithinAt
  -- forward agreement on [0, min n m + 1]
  have hagree : ∀ n m : ℕ, n ≤ m → EqOn (g n) (g m) (Icc 0 ((n : ℝ) + 1)) := by
    intro n m hnm
    have hnm' : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnm 1
    have hsub : ∀ k : ℕ, (n : ℝ) + 1 ≤ (k : ℝ) + 1 →
        ∀ t ∈ Ico (0 : ℝ) ((n : ℝ) + 1), HasDerivWithinAt (g k) (F (g k t)) (Ici t) t := by
      intro k hk t ht
      exact ((hg k t ⟨by linarith [ht.1], by linarith [ht.2]⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    refine ODE_solution_unique (v := fun _ => F) (fun _ => hF)
      ((hgc n).mono (Icc_subset_Icc (by norm_num) le_rfl)) (hsub n le_rfl)
      ((hgc m).mono (Icc_subset_Icc (by norm_num) hnm')) (hsub m hnm') ?_
    rw [hg0, hg0]
  let ψ : ℝ → E := fun t => g ⌈t⌉₊ t
  refine ⟨ψ, by simp [ψ, hg0], fun t ht => ?_⟩
  set n := ⌈t⌉₊ with hn
  have htn : t ≤ (n : ℝ) := Nat.le_ceil t
  have hev : ψ =ᶠ[𝓝 t] g n := by
    have hmem : Ioo (-1 : ℝ) ((n : ℝ) + 1) ∈ 𝓝 t := Ioo_mem_nhds ht (by linarith)
    rcases le_or_lt t 0 with ht0 | ht0
    · have hn0 : n = 0 := Nat.ceil_eq_zero.mpr ht0
      filter_upwards [hmem] with s hs
      show g ⌈s⌉₊ s = g n s
      rcases le_or_lt s 0 with hs0 | hs0
      · rw [Nat.ceil_eq_zero.mpr hs0, hn0]
      · rw [hn0] at hs ⊢
        exact (hagree 0 _ (Nat.zero_le _) ⟨hs0.le, by simpa using hs.2.le⟩).symm
    · filter_upwards [hmem, Ioi_mem_nhds ht0] with s hs hs0
      show g ⌈s⌉₊ s = g n s
      have hs0' : (0 : ℝ) < s := hs0
      rcases le_total ⌈s⌉₊ n with hk | hk
      · exact hagree _ _ hk ⟨hs0'.le, by linarith [Nat.le_ceil s]⟩
      · exact (hagree _ _ hk ⟨hs0'.le, by linarith [hs.2]⟩).symm
  exact (hgd n t ⟨ht, by linarith⟩).congr_of_eventuallyEq hev

/-- A Lipschitz retraction `r` of `E` onto a compact convex set `S` (`r` maps into `S` and
fixes `S` pointwise). Boxes in `ℝ`, products and `Fin d → ℝ` have one (coordinate clamps). -/
structure BoxRetract (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  S : Set E
  r : E → E
  K : ℝ≥0
  compact : IsCompact S
  convex : Convex ℝ S
  lip : LipschitzWith K r
  mem : ∀ x, r x ∈ S
  fix : ∀ x ∈ S, r x = x

/-- Scalar clamp onto `[-B, B]`. -/
def clampR (B x : ℝ) : ℝ := max (-B) (min B x)

theorem clampR_mem {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : clampR B x ∈ Icc (-B) B :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clampR_eq {B x : ℝ} (hx : |x| ≤ B) : clampR B x = x := by
  have h := abs_le.mp hx
  simp only [clampR, min_eq_right h.2, max_eq_right h.1]

theorem clampR_lipschitz (B : ℝ) : LipschitzWith 1 (clampR B) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  simp only [clampR, Real.dist_eq]
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  have hm := abs_min_sub_min_le_max B x B y
  simp only [sub_self, abs_zero] at hm ⊢
  exact max_le (abs_nonneg _) (hm.trans (max_le (abs_nonneg _) le_rfl))

/-- Coordinatewise clamp onto the box `[-B, B]^d`. -/
def clampBox (B : ℝ) (e : Rd) : Rd := fun i => max (-B) (min B (e i))

theorem clampBox_mem {B : ℝ} (hB : 0 ≤ B) (e : Rd) :
    clampBox B e ∈ (Icc (fun _ => -B) (fun _ => B) : Set Rd) :=
  ⟨fun i => le_max_left _ _, fun i => max_le (by linarith) (min_le_left _ _)⟩

theorem clampBox_eq {B : ℝ} {e : Rd} (he : ∀ i, |e i| ≤ B) : clampBox B e = e := by
  funext i
  have h := abs_le.mp (he i)
  simp only [clampBox, min_eq_right h.2, max_eq_right h.1]

theorem clampBox_lipschitz (B : ℝ) : LipschitzWith 1 (clampBox (d := d) B) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  have h1 := dist_le_pi_dist x y i
  simp only [clampBox, Real.dist_eq] at h1 ⊢
  refine le_trans ?_ h1
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  have hm := abs_min_sub_min_le_max B (x i) B (y i)
  simp only [sub_self, abs_zero] at hm ⊢
  exact max_le (abs_nonneg _) (hm.trans (max_le (abs_nonneg _) le_rfl))

/-- The clamp retraction of `ℝ` onto `[-B, B]`. -/
noncomputable def BoxRetract.real (B : ℝ) (hB : 0 ≤ B) : BoxRetract ℝ where
  S := Icc (-B) B
  r := clampR B
  K := 1
  compact := isCompact_Icc
  convex := convex_Icc _ _
  lip := clampR_lipschitz B
  mem := clampR_mem hB
  fix := fun _ hx => clampR_eq (abs_le.mpr hx)

/-- Product of two retractions. -/
noncomputable def BoxRetract.prod {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (R₁ : BoxRetract E) (R₂ : BoxRetract F) :
    BoxRetract (E × F) where
  S := R₁.S ×ˢ R₂.S
  r := fun p => (R₁.r p.1, R₂.r p.2)
  K := max (R₁.K * 1) (R₂.K * 1)
  compact := R₁.compact.prod R₂.compact
  convex := R₁.convex.prod R₂.convex
  lip := (R₁.lip.comp LipschitzWith.prod_fst).prod (R₂.lip.comp LipschitzWith.prod_snd)
  mem := fun p => ⟨R₁.mem p.1, R₂.mem p.2⟩
  fix := fun _ hp => Prod.ext (R₁.fix _ hp.1) (R₂.fix _ hp.2)

/-- Membership of `(x, y)` in a product of real boxes from absolute-value bounds. -/
theorem mem_real_S {B x : ℝ} (hB : 0 ≤ B) (hx : |x| ≤ B) : x ∈ (BoxRetract.real B hB).S :=
  abs_le.mp hx

/-- Existence of a solution that stays in `Ω` for all `t ≥ 0`, for a `C¹` field `f`.
Hypotheses: a Lipschitz retraction onto a compact convex set `S ⊇ Ω` (`BoxRetract`), and a
weak-hypothesis invariance theorem (one that needs the ODE only at times the path is in `Ω`).
The solution is built for the globally Lipschitz field `f ∘ r` and agrees with `f` on `Ω`. -/
theorem exists_solution_in_omega {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {inOmega : E → Prop} (R : BoxRetract E)
    (hf : ContDiff ℝ 1 f) (hΩS : ∀ e, inOmega e → e ∈ R.S)
    (h_inv : ∀ φ : ℝ → E, Continuous φ →
      (∀ t, 0 ≤ t → inOmega (φ t) → HasDerivAt φ (f (φ t)) t) →
      inOmega (φ 0) → ∀ t, 0 ≤ t → inOmega (φ t))
    (x₀ : E) (hx₀ : inOmega x₀) :
    ∃ φ : ℝ → E, φ 0 = x₀ ∧ Continuous φ ∧
      ∀ t, 0 ≤ t → inOmega (φ t) ∧ HasDerivAt φ (f (φ t)) t := by
  obtain ⟨S, r, Kr, hS, hSc, hr, hrS, hrfix⟩ := R
  have hrΩ : ∀ e, inOmega e → r e = e := fun e he => hrfix e (hΩS e he)
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn
    ((hf.continuous_fderiv le_rfl).continuousOn)
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hLip : LipschitzOnWith M.toNNReal f S :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun x _ => (hf.differentiable le_rfl) x)
      (fun x hx => by
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
        exact (hM x hx).trans (le_max_left _ _)) hSc
  let F : E → E := fun x => f (r x)
  have hFL : LipschitzWith (M.toNNReal * Kr) F := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    refine (hLip.dist_le_mul _ (hrS x) _ (hrS y)).trans ?_
    rw [NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hr.dist_le_mul x y) (NNReal.coe_nonneg _)
  have hFb : ∀ x, ‖F x‖ ≤ max C 0 := fun x => (hC _ (hrS x)).trans (le_max_left _ _)
  obtain ⟨ψ, hψ0, hψ⟩ := exists_global_solution hFL (le_max_right _ _) hFb x₀
  let φ : ℝ → E := fun t => ψ (max t (-1 / 2))
  have hψc : ContinuousOn ψ (Ioi (-1)) := fun t ht => (hψ t ht).continuousAt.continuousWithinAt
  have hφc : Continuous φ :=
    hψc.comp_continuous (continuous_id.max continuous_const)
      (fun t => show (-1 : ℝ) < max t (-1 / 2) by
        exact lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  have hφd : ∀ t, 0 ≤ t → HasDerivAt φ (F (φ t)) t := by
    intro t ht
    have hev : φ =ᶠ[𝓝 t] ψ := by
      filter_upwards [Ioi_mem_nhds (show (-1 / 2 : ℝ) < t by linarith)] with s hs
      show ψ (max s (-1 / 2)) = ψ s
      rw [max_eq_left (le_of_lt hs)]
    have hφt : φ t = ψ t := by show ψ (max t (-1 / 2)) = ψ t; rw [max_eq_left (by linarith)]
    rw [hφt]
    exact (hψ t (by linarith)).congr_of_eventuallyEq hev
  have hφ0 : φ 0 = x₀ := by
    show ψ (max 0 (-1 / 2)) = x₀; rw [max_eq_left (by norm_num)]; exact hψ0
  have hFf : ∀ e, inOmega e → F e = f e := fun e he => by
    show f (r e) = f e; rw [hrΩ e he]
  have hin := h_inv φ hφc (fun t ht hΩ => by
    rw [← hFf _ hΩ]; exact hφd t ht) (hφ0 ▸ hx₀)
  refine ⟨φ, hφ0, hφc, fun t ht => ⟨hin t ht, ?_⟩⟩
  rw [← hFf _ (hin t ht)]; exact hφd t ht


/-- The coordinate clamp retraction of `Fin d → ℝ` onto `[-B, B]^d`. -/
noncomputable def BoxRetract.pi (B : ℝ) (hB : 0 ≤ B) : BoxRetract Rd where
  S := Icc (fun _ => -B) (fun _ => B)
  r := clampBox B
  K := 1
  compact := isCompact_Icc
  convex := convex_Icc _ _
  lip := clampBox_lipschitz B
  mem := clampBox_mem hB
  fix := fun _ hx => clampBox_eq (fun i => abs_le.mpr ⟨hx.1 i, hx.2 i⟩)


/-- A sum-of-squares bound on `Ω` puts `Ω` inside the clamp box of radius `M + 1`. -/
theorem mem_pi_of_sumsq_le {M : ℝ} (hM : 0 ≤ M) {e : Rd} (h : ∑ i, (e i) ^ 2 ≤ M) :
    e ∈ (BoxRetract.pi (M + 1) (by linarith)).S := by
  have hi : ∀ i, -(M + 1) ≤ e i ∧ e i ≤ M + 1 := fun i => by
    have hle : (e i) ^ 2 ≤ M :=
      (Finset.single_le_sum (fun j _ => sq_nonneg (e j)) (Finset.mem_univ i)).trans h
    constructor <;> nlinarith
  exact ⟨fun i => (hi i).1, fun i => (hi i).2⟩

#print axioms DroopMicrogrid.TrajectoryExistence.exists_global_solution
#print axioms DroopMicrogrid.TrajectoryExistence.exists_solution_in_omega

end DroopMicrogrid.TrajectoryExistence
