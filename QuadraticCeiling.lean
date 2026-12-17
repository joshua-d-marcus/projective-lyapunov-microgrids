import Mathlib.Tactic

/-!
# General-dimension quadratic obstruction (paper Theorem 3.1, issue #13)

For a centrally symmetric safe polytope `S = {x ∈ ℝ^d : |a_k ⬝ x| ≤ γ_k, k < m}` and a point `x*`,
every ellipsoid (more generally, every set `{(x - x*)ᵀ P (x - x*) ≤ c}` for any real matrix `P`)
centred at `x*` and contained in `S` is contained in the symmetrized polytope

    S_sym(x*) = {x : |a_k ⬝ (x - x*)| ≤ γ_k - |a_k ⬝ x*| for every k} = S ∩ (2 x* - S).

The statements hold in every dimension `d` and for any number `m` of faces. Positive
definiteness of `P` is not needed: the only property used is that the quadratic form is even.
The area ceilings of paper Corollary 3.2 (the inscribed-ellipse factor π/4) are not formalized
here.

Zero `sorry`, zero `native_decide`; axioms audited by `#print axioms` below.
-/

namespace DroopMicrogrid.QuadraticCeiling

open Matrix

variable {d m : ℕ}

/-- The centrally symmetric safe polytope `{x : |a_k ⬝ x| ≤ γ_k for every k}`. -/
def safeSet (a : Fin m → Fin d → ℝ) (γ : Fin m → ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ k, |a k ⬝ᵥ x| ≤ γ k}

/-- The quadratic sublevel set `{x : (x - x*)ᵀ P (x - x*) ≤ c}` centred at `x*`. -/
def quadSublevel (P : Matrix (Fin d) (Fin d) ℝ) (xs : Fin d → ℝ) (c : ℝ) : Set (Fin d → ℝ) :=
  {x | (x - xs) ⬝ᵥ (P *ᵥ (x - xs)) ≤ c}

/-- The symmetrized polytope `S_sym(x*)`. -/
def symSet (a : Fin m → Fin d → ℝ) (γ : Fin m → ℝ) (xs : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ k, |a k ⬝ᵥ (x - xs)| ≤ γ k - |a k ⬝ᵥ xs|}

/-- Point reflection through `x*`. -/
def reflect (xs x : Fin d → ℝ) : Fin d → ℝ := (2 : ℝ) • xs - x

/-- A quadratic sublevel set centred at `x*` is invariant under reflection through `x*`. -/
theorem reflect_mem_quadSublevel {P : Matrix (Fin d) (Fin d) ℝ} {xs : Fin d → ℝ} {c : ℝ}
    {x : Fin d → ℝ} (hx : x ∈ quadSublevel P xs c) : reflect xs x ∈ quadSublevel P xs c := by
  have h : reflect xs x - xs = -(x - xs) := by
    unfold reflect; funext i; simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
  unfold quadSublevel at hx ⊢
  simp only [Set.mem_setOf_eq] at hx ⊢
  rw [h, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  exact hx

/-- Scalar core: `|s + δ| ≤ γ` and `|s - δ| ≤ γ` iff `|δ| ≤ γ - |s|`. -/
lemma abs_pm_le_iff (s δ γ : ℝ) : (|s + δ| ≤ γ ∧ |s - δ| ≤ γ) ↔ |δ| ≤ γ - |s| := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [abs_le] at h1 h2
    rcases le_total 0 s with hs | hs <;> rcases le_total 0 δ with hd | hd
    · rw [abs_of_nonneg hs, abs_of_nonneg hd]; linarith
    · rw [abs_of_nonneg hs, abs_of_nonpos hd]; linarith
    · rw [abs_of_nonpos hs, abs_of_nonneg hd]; linarith
    · rw [abs_of_nonpos hs, abs_of_nonpos hd]; linarith
  · intro h
    have hs := abs_nonneg s
    have hd := abs_nonneg δ
    constructor
    · exact le_trans (abs_add s δ) (by linarith)
    · exact le_trans (abs_sub s δ) (by linarith)

/-- `S_sym(x*) = S ∩ (2 x* - S)`. -/
theorem symSet_eq (a : Fin m → Fin d → ℝ) (γ : Fin m → ℝ) (xs : Fin d → ℝ) :
    symSet a γ xs = {x | x ∈ safeSet a γ ∧ reflect xs x ∈ safeSet a γ} := by
  ext x
  simp only [symSet, safeSet, reflect, Set.mem_setOf_eq]
  constructor
  · intro h
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have := ((abs_pm_le_iff (a k ⬝ᵥ xs) (a k ⬝ᵥ (x - xs)) (γ k)).mpr (h k)).1
      rwa [← dotProduct_add, add_sub_cancel] at this
    · have := ((abs_pm_le_iff (a k ⬝ᵥ xs) (a k ⬝ᵥ (x - xs)) (γ k)).mpr (h k)).2
      have e : a k ⬝ᵥ xs - a k ⬝ᵥ (x - xs) = a k ⬝ᵥ ((2 : ℝ) • xs - x) := by
        rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
      rwa [e] at this
  · rintro ⟨h1, h2⟩ k
    apply (abs_pm_le_iff (a k ⬝ᵥ xs) (a k ⬝ᵥ (x - xs)) (γ k)).mp
    constructor
    · rw [← dotProduct_add, add_sub_cancel]; exact h1 k
    · have e : a k ⬝ᵥ xs - a k ⬝ᵥ (x - xs) = a k ⬝ᵥ ((2 : ℝ) • xs - x) := by
        rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
      rw [e]; exact h2 k

/-- **Universal quadratic obstruction (paper Theorem 3.1), any dimension.** If a quadratic
sublevel set centred at `x*` lies in the symmetric polytope `S`, it lies in `S_sym(x*)`: along
every face normal `a_k` its half-width is at most `γ_k - |a_k ⬝ x*|`. -/
theorem quad_obstruction (a : Fin m → Fin d → ℝ) (γ : Fin m → ℝ) (xs : Fin d → ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (h_sub : quadSublevel P xs c ⊆ safeSet a γ) :
    quadSublevel P xs c ⊆ symSet a γ xs := by
  intro x hx
  rw [symSet_eq]
  exact ⟨h_sub hx, h_sub (reflect_mem_quadSublevel hx)⟩

#print axioms reflect_mem_quadSublevel
#print axioms symSet_eq
#print axioms quad_obstruction

end DroopMicrogrid.QuadraticCeiling
