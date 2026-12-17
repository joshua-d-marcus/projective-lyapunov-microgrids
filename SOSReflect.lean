import Mathlib.Tactic
import SinBounds
import CosBounds

/-!
# Reusable 4D Algebraic SOS Positivstellensatz Reflection Library (`SOSReflect`)

Provides zero-`sorry`, zero-`native_decide` building blocks for pure algebraic
Sum-of-Squares (SOS) Lyapunov verification in 4D without interval trees:
  1. Degree-3 Taylor-Lagrange remainder bounds (`|r_sin(h)|, |r_cos(h)| ≤ h^4 / 24`).
  2. Young's inequality polynomial envelope for trig remainder + `1/10000` midpoint rounding.
  3. Integer-scaled Cholesky + diagonally-dominant PSD matrix reflection (`quadForm_nonneg_of_cholesky_dd`).
  4. Sparse 4-variable polynomial normalization reflection (`Poly4.eval_eq_of_norm_eq`).
-/

namespace DroopMicrogrid.SOSReflect

open DroopMicrogrid.SinBounds

/-! ### 1. Degree-3 Taylor-Lagrange Remainder (`h^4 / 24`) for `sin` and `cos` -/

private lemma integrate_nonneg {f df : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ t, HasDerivAt f (df t) t) (hpos : ∀ t ≥ 0, 0 ≤ df t) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ f h := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht; rw [(hd t).deriv]
        exact hpos t (le_of_lt ht))
  have := hmono Set.left_mem_Ici hh hh
  linarith

private lemma sin_t2_nonneg (a : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    |Real.sin (a + h) - Real.sin a - h * Real.cos a + h ^ 2 / 2 * Real.sin a| ≤ h ^ 3 / 6 := by
  have hup : Real.sin (a + h) - Real.sin a - h * Real.cos a + h ^ 2 / 2 * Real.sin a ≤ h ^ 3 / 6 := by
    let f : ℝ → ℝ := fun t => t ^ 3 / 6 - (Real.sin (a + t) - Real.sin a - t * Real.cos a + t ^ 2 / 2 * Real.sin a)
    have h0 : f 0 = 0 := by simp [f]
    have hd : ∀ t, HasDerivAt f (t ^ 2 / 2 - (Real.cos (a + t) - Real.cos a + Real.sin a * t)) t := by
      intro t
      have h1 : HasDerivAt (fun s => s ^ 3 / 6) (t ^ 2 / 2) t := by
        convert (hasDerivAt_pow 3 t).div_const (6 : ℝ) using 1; ring
      have h2 : HasDerivAt (fun s => Real.sin (a + s)) (Real.cos (a + t)) t := by
        simpa using (Real.hasDerivAt_sin (a + t)).comp t ((hasDerivAt_const t a).add (hasDerivAt_id t))
      have h3 : HasDerivAt (fun s => s * Real.cos a) (Real.cos a) t := by
        simpa using (hasDerivAt_id t).mul_const (Real.cos a)
      have h4 : HasDerivAt (fun s => s ^ 2 / 2 * Real.sin a) (t * Real.sin a) t := by
        convert ((hasDerivAt_pow 2 t).div_const (2 : ℝ)).mul_const (Real.sin a) using 1; ring
      convert h1.sub (((h2.sub (hasDerivAt_const t (Real.sin a))).sub h3).add h4) using 1; ring
    have hpos : ∀ t ≥ 0, 0 ≤ t ^ 2 / 2 - (Real.cos (a + t) - Real.cos a + Real.sin a * t) := by
      intro t _
      have hb := (abs_le.mp (cos_taylor_remainder a t)).2
      linarith
    have := integrate_nonneg h0 hd hpos hh
    dsimp only [f] at this; linarith
  have hlo : -(h ^ 3 / 6) ≤ Real.sin (a + h) - Real.sin a - h * Real.cos a + h ^ 2 / 2 * Real.sin a := by
    let f : ℝ → ℝ := fun t => (Real.sin (a + t) - Real.sin a - t * Real.cos a + t ^ 2 / 2 * Real.sin a) + t ^ 3 / 6
    have h0 : f 0 = 0 := by simp [f]
    have hd : ∀ t, HasDerivAt f ((Real.cos (a + t) - Real.cos a + Real.sin a * t) + t ^ 2 / 2) t := by
      intro t
      have h1 : HasDerivAt (fun s => s ^ 3 / 6) (t ^ 2 / 2) t := by
        convert (hasDerivAt_pow 3 t).div_const (6 : ℝ) using 1; ring
      have h2 : HasDerivAt (fun s => Real.sin (a + s)) (Real.cos (a + t)) t := by
        simpa using (Real.hasDerivAt_sin (a + t)).comp t ((hasDerivAt_const t a).add (hasDerivAt_id t))
      have h3 : HasDerivAt (fun s => s * Real.cos a) (Real.cos a) t := by
        simpa using (hasDerivAt_id t).mul_const (Real.cos a)
      have h4 : HasDerivAt (fun s => s ^ 2 / 2 * Real.sin a) (t * Real.sin a) t := by
        convert ((hasDerivAt_pow 2 t).div_const (2 : ℝ)).mul_const (Real.sin a) using 1; ring
      convert (((h2.sub (hasDerivAt_const t (Real.sin a))).sub h3).add h4).add h1 using 1; ring
    have hpos : ∀ t ≥ 0, 0 ≤ (Real.cos (a + t) - Real.cos a + Real.sin a * t) + t ^ 2 / 2 := by
      intro t _
      have hb := (abs_le.mp (cos_taylor_remainder a t)).1
      linarith
    have := integrate_nonneg h0 hd hpos hh
    dsimp only [f] at this; linarith
  exact abs_le.mpr ⟨hlo, hup⟩

private lemma cos_t2_nonneg (a : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    |Real.cos (a + h) - Real.cos a + h * Real.sin a + h ^ 2 / 2 * Real.cos a| ≤ h ^ 3 / 6 := by
  have hup : Real.cos (a + h) - Real.cos a + h * Real.sin a + h ^ 2 / 2 * Real.cos a ≤ h ^ 3 / 6 := by
    let f : ℝ → ℝ := fun t => t ^ 3 / 6 - (Real.cos (a + t) - Real.cos a + t * Real.sin a + t ^ 2 / 2 * Real.cos a)
    have h0 : f 0 = 0 := by simp [f]
    have hd : ∀ t, HasDerivAt f (t ^ 2 / 2 + (Real.sin (a + t) - Real.sin a - Real.cos a * t)) t := by
      intro t
      have h1 : HasDerivAt (fun s => s ^ 3 / 6) (t ^ 2 / 2) t := by
        convert (hasDerivAt_pow 3 t).div_const (6 : ℝ) using 1; ring
      have h2 : HasDerivAt (fun s => Real.cos (a + s)) (-Real.sin (a + t)) t := by
        simpa using (Real.hasDerivAt_cos (a + t)).comp t ((hasDerivAt_const t a).add (hasDerivAt_id t))
      have h3 : HasDerivAt (fun s => s * Real.sin a) (Real.sin a) t := by
        simpa using (hasDerivAt_id t).mul_const (Real.sin a)
      have h4 : HasDerivAt (fun s => s ^ 2 / 2 * Real.cos a) (t * Real.cos a) t := by
        convert ((hasDerivAt_pow 2 t).div_const (2 : ℝ)).mul_const (Real.cos a) using 1; ring
      convert h1.sub (((h2.sub (hasDerivAt_const t (Real.cos a))).add h3).add h4) using 1; ring
    have hpos : ∀ t ≥ 0, 0 ≤ t ^ 2 / 2 + (Real.sin (a + t) - Real.sin a - Real.cos a * t) := by
      intro t _
      have hb := (abs_le.mp (sin_taylor2_bound a t)).1
      linarith
    have := integrate_nonneg h0 hd hpos hh
    dsimp only [f] at this; linarith
  have hlo : -(h ^ 3 / 6) ≤ Real.cos (a + h) - Real.cos a + h * Real.sin a + h ^ 2 / 2 * Real.cos a := by
    let f : ℝ → ℝ := fun t => (Real.cos (a + t) - Real.cos a + t * Real.sin a + t ^ 2 / 2 * Real.cos a) + t ^ 3 / 6
    have h0 : f 0 = 0 := by simp [f]
    have hd : ∀ t, HasDerivAt f (t ^ 2 / 2 - (Real.sin (a + t) - Real.sin a - Real.cos a * t)) t := by
      intro t
      have h1 : HasDerivAt (fun s => s ^ 3 / 6) (t ^ 2 / 2) t := by
        convert (hasDerivAt_pow 3 t).div_const (6 : ℝ) using 1; ring
      have h2 : HasDerivAt (fun s => Real.cos (a + s)) (-Real.sin (a + t)) t := by
        simpa using (Real.hasDerivAt_cos (a + t)).comp t ((hasDerivAt_const t a).add (hasDerivAt_id t))
      have h3 : HasDerivAt (fun s => s * Real.sin a) (Real.sin a) t := by
        simpa using (hasDerivAt_id t).mul_const (Real.sin a)
      have h4 : HasDerivAt (fun s => s ^ 2 / 2 * Real.cos a) (t * Real.cos a) t := by
        convert ((hasDerivAt_pow 2 t).div_const (2 : ℝ)).mul_const (Real.cos a) using 1; ring
      convert (((h2.sub (hasDerivAt_const t (Real.cos a))).add h3).add h4).add h1 using 1; ring
    have hpos : ∀ t ≥ 0, 0 ≤ t ^ 2 / 2 - (Real.sin (a + t) - Real.sin a - Real.cos a * t) := by
      intro t _
      have hb := (abs_le.mp (sin_taylor2_bound a t)).2
      linarith
    have := integrate_nonneg h0 hd hpos hh
    dsimp only [f] at this; linarith
  exact abs_le.mpr ⟨hlo, hup⟩

private lemma sin_t3_nonneg (a : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    |Real.sin (a + h) - Real.sin a - h * Real.cos a + h ^ 2 / 2 * Real.sin a + h ^ 3 / 6 * Real.cos a| ≤ h ^ 4 / 24 := by
  have hup : Real.sin (a + h) - Real.sin a - h * Real.cos a + h ^ 2 / 2 * Real.sin a + h ^ 3 / 6 * Real.cos a ≤ h ^ 4 / 24 := by
    let f : ℝ → ℝ := fun t => t ^ 4 / 24 - (Real.sin (a + t) - Real.sin a - t * Real.cos a + t ^ 2 / 2 * Real.sin a + t ^ 3 / 6 * Real.cos a)
    have h0 : f 0 = 0 := by simp [f]
    have hd : ∀ t, HasDerivAt f (t ^ 3 / 6 - (Real.cos (a + t) - Real.cos a + t * Real.sin a + t ^ 2 / 2 * Real.cos a)) t := by
      intro t
      have h1 : HasDerivAt (fun s => s ^ 4 / 24) (t ^ 3 / 6) t := by
        convert (hasDerivAt_pow 4 t).div_const (24 : ℝ) using 1; ring
      have h2 : HasDerivAt (fun s => Real.sin (a + s)) (Real.cos (a + t)) t := by
        simpa using (Real.hasDerivAt_sin (a + t)).comp t ((hasDerivAt_const t a).add (hasDerivAt_id t))
      have h3 : HasDerivAt (fun s => s * Real.cos a) (Real.cos a) t := by
        simpa using (hasDerivAt_id t).mul_const (Real.cos a)
      have h4 : HasDerivAt (fun s => s ^ 2 / 2 * Real.sin a) (t * Real.sin a) t := by
        convert ((hasDerivAt_pow 2 t).div_const (2 : ℝ)).mul_const (Real.sin a) using 1; ring
      have h5 : HasDerivAt (fun s => s ^ 3 / 6 * Real.cos a) (t ^ 2 / 2 * Real.cos a) t := by
        convert ((hasDerivAt_pow 3 t).div_const (6 : ℝ)).mul_const (Real.cos a) using 1; ring
      convert h1.sub ((((h2.sub (hasDerivAt_const t (Real.sin a))).sub h3).add h4).add h5) using 1; ring
    have hpos : ∀ t ≥ 0, 0 ≤ t ^ 3 / 6 - (Real.cos (a + t) - Real.cos a + t * Real.sin a + t ^ 2 / 2 * Real.cos a) := by
      intro t ht
      have hb := (abs_le.mp (cos_t2_nonneg a ht)).2
      linarith
    have := integrate_nonneg h0 hd hpos hh
    dsimp only [f] at this; linarith
  have hlo : -(h ^ 4 / 24) ≤ Real.sin (a + h) - Real.sin a - h * Real.cos a + h ^ 2 / 2 * Real.sin a + h ^ 3 / 6 * Real.cos a := by
    let f : ℝ → ℝ := fun t => (Real.sin (a + t) - Real.sin a - t * Real.cos a + t ^ 2 / 2 * Real.sin a + t ^ 3 / 6 * Real.cos a) + t ^ 4 / 24
    have h0 : f 0 = 0 := by simp [f]
    have hd : ∀ t, HasDerivAt f ((Real.cos (a + t) - Real.cos a + t * Real.sin a + t ^ 2 / 2 * Real.cos a) + t ^ 3 / 6) t := by
      intro t
      have h1 : HasDerivAt (fun s => s ^ 4 / 24) (t ^ 3 / 6) t := by
        convert (hasDerivAt_pow 4 t).div_const (24 : ℝ) using 1; ring
      have h2 : HasDerivAt (fun s => Real.sin (a + s)) (Real.cos (a + t)) t := by
        simpa using (Real.hasDerivAt_sin (a + t)).comp t ((hasDerivAt_const t a).add (hasDerivAt_id t))
      have h3 : HasDerivAt (fun s => s * Real.cos a) (Real.cos a) t := by
        simpa using (hasDerivAt_id t).mul_const (Real.cos a)
      have h4 : HasDerivAt (fun s => s ^ 2 / 2 * Real.sin a) (t * Real.sin a) t := by
        convert ((hasDerivAt_pow 2 t).div_const (2 : ℝ)).mul_const (Real.sin a) using 1; ring
      have h5 : HasDerivAt (fun s => s ^ 3 / 6 * Real.cos a) (t ^ 2 / 2 * Real.cos a) t := by
        convert ((hasDerivAt_pow 3 t).div_const (6 : ℝ)).mul_const (Real.cos a) using 1; ring
      convert ((((h2.sub (hasDerivAt_const t (Real.sin a))).sub h3).add h4).add h5).add h1 using 1; ring
    have hpos : ∀ t ≥ 0, 0 ≤ (Real.cos (a + t) - Real.cos a + t * Real.sin a + t ^ 2 / 2 * Real.cos a) + t ^ 3 / 6 := by
      intro t ht
      have hb := (abs_le.mp (cos_t2_nonneg a ht)).1
      linarith
    have := integrate_nonneg h0 hd hpos hh
    dsimp only [f] at this; linarith
  exact abs_le.mpr ⟨hlo, hup⟩

private lemma cos_t3_nonneg (a : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    |Real.cos (a + h) - Real.cos a + h * Real.sin a + h ^ 2 / 2 * Real.cos a - h ^ 3 / 6 * Real.sin a| ≤ h ^ 4 / 24 := by
  have hup : Real.cos (a + h) - Real.cos a + h * Real.sin a + h ^ 2 / 2 * Real.cos a - h ^ 3 / 6 * Real.sin a ≤ h ^ 4 / 24 := by
    let f : ℝ → ℝ := fun t => t ^ 4 / 24 - (Real.cos (a + t) - Real.cos a + t * Real.sin a + t ^ 2 / 2 * Real.cos a - t ^ 3 / 6 * Real.sin a)
    have h0 : f 0 = 0 := by simp [f]
    have hd : ∀ t, HasDerivAt f (t ^ 3 / 6 + (Real.sin (a + t) - Real.sin a - t * Real.cos a + t ^ 2 / 2 * Real.sin a)) t := by
      intro t
      have h1 : HasDerivAt (fun s => s ^ 4 / 24) (t ^ 3 / 6) t := by
        convert (hasDerivAt_pow 4 t).div_const (24 : ℝ) using 1; ring
      have h2 : HasDerivAt (fun s => Real.cos (a + s)) (-Real.sin (a + t)) t := by
        simpa using (Real.hasDerivAt_cos (a + t)).comp t ((hasDerivAt_const t a).add (hasDerivAt_id t))
      have h3 : HasDerivAt (fun s => s * Real.sin a) (Real.sin a) t := by
        simpa using (hasDerivAt_id t).mul_const (Real.sin a)
      have h4 : HasDerivAt (fun s => s ^ 2 / 2 * Real.cos a) (t * Real.cos a) t := by
        convert ((hasDerivAt_pow 2 t).div_const (2 : ℝ)).mul_const (Real.cos a) using 1; ring
      have h5 : HasDerivAt (fun s => s ^ 3 / 6 * Real.sin a) (t ^ 2 / 2 * Real.sin a) t := by
        convert ((hasDerivAt_pow 3 t).div_const (6 : ℝ)).mul_const (Real.sin a) using 1; ring
      convert h1.sub ((((h2.sub (hasDerivAt_const t (Real.cos a))).add h3).add h4).sub h5) using 1; ring
    have hpos : ∀ t ≥ 0, 0 ≤ t ^ 3 / 6 + (Real.sin (a + t) - Real.sin a - t * Real.cos a + t ^ 2 / 2 * Real.sin a) := by
      intro t ht
      have hb := (abs_le.mp (sin_t2_nonneg a ht)).1
      linarith
    have := integrate_nonneg h0 hd hpos hh
    dsimp only [f] at this; linarith
  have hlo : -(h ^ 4 / 24) ≤ Real.cos (a + h) - Real.cos a + h * Real.sin a + h ^ 2 / 2 * Real.cos a - h ^ 3 / 6 * Real.sin a := by
    let f : ℝ → ℝ := fun t => (Real.cos (a + t) - Real.cos a + t * Real.sin a + t ^ 2 / 2 * Real.cos a - t ^ 3 / 6 * Real.sin a) + t ^ 4 / 24
    have h0 : f 0 = 0 := by simp [f]
    have hd : ∀ t, HasDerivAt f (t ^ 3 / 6 - (Real.sin (a + t) - Real.sin a - t * Real.cos a + t ^ 2 / 2 * Real.sin a)) t := by
      intro t
      have h1 : HasDerivAt (fun s => s ^ 4 / 24) (t ^ 3 / 6) t := by
        convert (hasDerivAt_pow 4 t).div_const (24 : ℝ) using 1; ring
      have h2 : HasDerivAt (fun s => Real.cos (a + s)) (-Real.sin (a + t)) t := by
        simpa using (Real.hasDerivAt_cos (a + t)).comp t ((hasDerivAt_const t a).add (hasDerivAt_id t))
      have h3 : HasDerivAt (fun s => s * Real.sin a) (Real.sin a) t := by
        simpa using (hasDerivAt_id t).mul_const (Real.sin a)
      have h4 : HasDerivAt (fun s => s ^ 2 / 2 * Real.cos a) (t * Real.cos a) t := by
        convert ((hasDerivAt_pow 2 t).div_const (2 : ℝ)).mul_const (Real.cos a) using 1; ring
      have h5 : HasDerivAt (fun s => s ^ 3 / 6 * Real.sin a) (t ^ 2 / 2 * Real.sin a) t := by
        convert ((hasDerivAt_pow 3 t).div_const (6 : ℝ)).mul_const (Real.sin a) using 1; ring
      convert ((((h2.sub (hasDerivAt_const t (Real.cos a))).add h3).add h4).sub h5).add h1 using 1; ring
    have hpos : ∀ t ≥ 0, 0 ≤ t ^ 3 / 6 - (Real.sin (a + t) - Real.sin a - t * Real.cos a + t ^ 2 / 2 * Real.sin a) := by
      intro t ht
      have hb := (abs_le.mp (sin_t2_nonneg a ht)).2
      linarith
    have := integrate_nonneg h0 hd hpos hh
    dsimp only [f] at this; linarith
  exact abs_le.mpr ⟨hlo, hup⟩

/-- Exact degree-3 Taylor remainder for `Real.sin` on all `a, h ∈ ℝ`. -/
theorem sin_taylor3_remainder (a h : ℝ) :
    |Real.sin (a + h) - Real.sin a - h * Real.cos a + h ^ 2 / 2 * Real.sin a + h ^ 3 / 6 * Real.cos a| ≤ h ^ 4 / 24 := by
  rcases le_total 0 h with hh | hh
  · exact sin_t3_nonneg a hh
  · have hneg : 0 ≤ -h := by linarith
    have hb := sin_t3_nonneg (-a) hneg
    have h1 : -a + -h = -(a + h) := by ring
    rw [h1, Real.sin_neg, Real.sin_neg, Real.cos_neg] at hb
    have h2 : -Real.sin (a + h) - -Real.sin a - -h * Real.cos a + (-h) ^ 2 / 2 * -Real.sin a + (-h) ^ 3 / 6 * Real.cos a =
        -(Real.sin (a + h) - Real.sin a - h * Real.cos a + h ^ 2 / 2 * Real.sin a + h ^ 3 / 6 * Real.cos a) := by ring
    rw [h2, abs_neg] at hb
    have h3 : (-h) ^ 4 / 24 = h ^ 4 / 24 := by ring
    rw [h3] at hb
    exact hb

/-- Exact degree-3 Taylor remainder for `Real.cos` on all `a, h ∈ ℝ`. -/
theorem cos_taylor3_remainder (a h : ℝ) :
    |Real.cos (a + h) - Real.cos a + h * Real.sin a + h ^ 2 / 2 * Real.cos a - h ^ 3 / 6 * Real.sin a| ≤ h ^ 4 / 24 := by
  rcases le_total 0 h with hh | hh
  · exact cos_t3_nonneg a hh
  · have hneg : 0 ≤ -h := by linarith
    have hb := cos_t3_nonneg (-a) hneg
    have h1 : -a + -h = -(a + h) := by ring
    rw [h1, Real.cos_neg, Real.cos_neg, Real.sin_neg] at hb
    have h2 : Real.cos (a + h) - Real.cos a + -h * -Real.sin a + (-h) ^ 2 / 2 * Real.cos a - (-h) ^ 3 / 6 * -Real.sin a =
        Real.cos (a + h) - Real.cos a + h * Real.sin a + h ^ 2 / 2 * Real.cos a - h ^ 3 / 6 * Real.sin a := by ring
    rw [h2] at hb
    have h3 : (-h) ^ 4 / 24 = h ^ 4 / 24 := by ring
    rw [h3] at hb
    exact hb

/-! ### 2. Young's Inequality Polynomial Envelope for Trig + Midpoint Error -/

/-- Exact polynomial upper bound for `C * (sin(a+h) - sin a - T3_rat(h))` when
`|sin a - sr| ≤ 1/10000` and `|cos a - cr| ≤ 1/10000`. -/
theorem sin_diff_poly_bound (C a h sr cr : ℝ)
    (hs : |Real.sin a - sr| ≤ 1 / 10000) (hc : |Real.cos a - cr| ≤ 1 / 10000) :
    C * (Real.sin (a + h) - Real.sin a) ≤
      C * (cr * h - sr / 2 * h ^ 2 - cr / 6 * h ^ 3) +
      (3 / 40000 : ℝ) * C ^ 2 + (1 / 20000 : ℝ) * h ^ 2 + (1 / 30000 : ℝ) * h ^ 4 +
      ((1 / 24 : ℝ) + 1 / 120000) * C ^ 2 * h ^ 2 + (1 / 96 : ℝ) * h ^ 6 := by
  let r4 := Real.sin (a + h) - Real.sin a - h * Real.cos a + h ^ 2 / 2 * Real.sin a + h ^ 3 / 6 * Real.cos a
  have hr4 : |r4| ≤ h ^ 4 / 24 := sin_taylor3_remainder a h
  have hdecomp : C * (Real.sin (a + h) - Real.sin a) - C * (cr * h - sr / 2 * h ^ 2 - cr / 6 * h ^ 3) =
      C * h * (Real.cos a - cr) - C * (h ^ 2 / 2) * (Real.sin a - sr) -
      C * (h ^ 3 / 6) * (Real.cos a - cr) + C * r4 := by
    dsimp only [r4]; ring
  clear_value r4
  have b1 : C * h * (Real.cos a - cr) ≤ (1 / 10000 : ℝ) * (|C| * |h|) := by
    have h1 := le_abs_self (C * h * (Real.cos a - cr))
    rw [abs_mul, abs_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left hc (show 0 ≤ |C| * |h| by positivity)
    linarith only [h1, h2]
  have b2 : -(C * (h ^ 2 / 2) * (Real.sin a - sr)) ≤ (1 / 10000 : ℝ) * (|C| * (h ^ 2 / 2)) := by
    have h1 := neg_le_abs (C * (h ^ 2 / 2) * (Real.sin a - sr))
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ h ^ 2 / 2 by positivity)] at h1
    have h2 := mul_le_mul_of_nonneg_left hs (show 0 ≤ |C| * (h ^ 2 / 2) by positivity)
    linarith only [h1, h2]
  have b3 : -(C * (h ^ 3 / 6) * (Real.cos a - cr)) ≤ (1 / 10000 : ℝ) * ((|C| * |h|) * (h ^ 2 / 6)) := by
    have h1 := neg_le_abs (C * (h ^ 3 / 6) * (Real.cos a - cr))
    rw [abs_mul, abs_mul] at h1
    have hab3 : |h ^ 3 / 6| = |h| * (h ^ 2 / 6) := by
      have : h ^ 3 / 6 = h * (h ^ 2 / 6) := by ring
      rw [this, abs_mul, abs_of_nonneg (show 0 ≤ h ^ 2 / 6 by positivity)]
    rw [hab3, ← mul_assoc] at h1
    have h2 := mul_le_mul_of_nonneg_left hc (show 0 ≤ |C| * |h| * (h ^ 2 / 6) by positivity)
    linarith only [h1, h2]
  have b4 : C * r4 ≤ (|C| * |h|) * (|h| ^ 3 / 24) := by
    have h1 := le_abs_self (C * r4)
    rw [abs_mul] at h1
    have h4eq : h ^ 4 / 24 = |h| * (|h| ^ 3 / 24) := by
      have : |h| * |h| ^ 3 = |h| ^ 4 := by ring
      rw [mul_div_assoc', this, show |h| ^ 4 = (|h| ^ 2) ^ 2 by ring, sq_abs]; ring
    rw [h4eq] at hr4
    have h2 := mul_le_mul_of_nonneg_left hr4 (abs_nonneg C)
    rw [← mul_assoc] at h2
    exact le_trans h1 h2
  have y1 : |C| * |h| ≤ C ^ 2 / 2 + h ^ 2 / 2 := by
    have h0 := sq_nonneg (|C| - |h|)
    have h1 : (|C| - |h|) ^ 2 = C ^ 2 - 2 * (|C| * |h|) + h ^ 2 := by
      linear_combination sq_abs C + sq_abs h
    linarith only [h0, h1]
  have y2 : |C| * (h ^ 2 / 2) ≤ C ^ 2 / 4 + h ^ 4 / 4 := by
    have h0 := sq_nonneg (|C| - h ^ 2)
    have h1 : (|C| - h ^ 2) ^ 2 = C ^ 2 - 4 * (|C| * (h ^ 2 / 2)) + h ^ 4 := by
      linear_combination sq_abs C
    linarith only [h0, h1]
  have y3 : (|C| * |h|) * (h ^ 2 / 6) ≤ C ^ 2 * h ^ 2 / 12 + h ^ 4 / 12 := by
    have h0 := sq_nonneg (|C| * |h| - h ^ 2)
    have hsq : (|C| * |h|) ^ 2 = C ^ 2 * h ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
    have h1 : (|C| * |h| - h ^ 2) ^ 2 = C ^ 2 * h ^ 2 - 12 * ((|C| * |h|) * (h ^ 2 / 6)) + h ^ 4 := by
      linear_combination hsq
    linarith only [h0, h1]
  have y4 : (|C| * |h|) * (|h| ^ 3 / 24) ≤ C ^ 2 * h ^ 2 / 24 + h ^ 6 / 96 := by
    have h0 := sq_nonneg (2 * (|C| * |h|) - |h| ^ 3)
    have hsq1 : (|C| * |h|) ^ 2 = C ^ 2 * h ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
    have hsq2 : (|h| ^ 3) ^ 2 = h ^ 6 := by
      have : (|h| ^ 3) ^ 2 = (|h| ^ 2) ^ 3 := by ring
      rw [this, sq_abs]; ring
    have h1 : (2 * (|C| * |h|) - |h| ^ 3) ^ 2 = 4 * (C ^ 2 * h ^ 2) - 96 * ((|C| * |h|) * (|h| ^ 3 / 24)) + h ^ 6 := by
      linear_combination 4 * hsq1 + hsq2
    linarith only [h0, h1]
  have hassoc : ((1 / 24 : ℝ) + 1 / 120000) * C ^ 2 * h ^ 2 = ((1 / 24 : ℝ) + 1 / 120000) * (C ^ 2 * h ^ 2) := by ring
  rw [hassoc]
  linarith only [hdecomp, b1, b2, b3, b4, y1, y2, y3, y4]

/-- Exact polynomial upper bound for `C * (cos(a+h) - cos a - T3_rat(h))` when
`|sin a - sr| ≤ 1/10000` and `|cos a - cr| ≤ 1/10000`. -/
theorem cos_diff_poly_bound (C a h sr cr : ℝ)
    (hs : |Real.sin a - sr| ≤ 1 / 10000) (hc : |Real.cos a - cr| ≤ 1 / 10000) :
    C * (Real.cos (a + h) - Real.cos a) ≤
      C * (-sr * h - cr / 2 * h ^ 2 + sr / 6 * h ^ 3) +
      (3 / 40000 : ℝ) * C ^ 2 + (1 / 20000 : ℝ) * h ^ 2 + (1 / 30000 : ℝ) * h ^ 4 +
      ((1 / 24 : ℝ) + 1 / 120000) * C ^ 2 * h ^ 2 + (1 / 96 : ℝ) * h ^ 6 := by
  let r4 := Real.cos (a + h) - Real.cos a + h * Real.sin a + h ^ 2 / 2 * Real.cos a - h ^ 3 / 6 * Real.sin a
  have hr4 : |r4| ≤ h ^ 4 / 24 := cos_taylor3_remainder a h
  have hdecomp : C * (Real.cos (a + h) - Real.cos a) - C * (-sr * h - cr / 2 * h ^ 2 + sr / 6 * h ^ 3) =
      -C * h * (Real.sin a - sr) - C * (h ^ 2 / 2) * (Real.cos a - cr) +
      C * (h ^ 3 / 6) * (Real.sin a - sr) + C * r4 := by
    dsimp only [r4]; ring
  clear_value r4
  have b1 : -(C * h * (Real.sin a - sr)) ≤ (1 / 10000 : ℝ) * (|C| * |h|) := by
    have h1 := neg_le_abs (C * h * (Real.sin a - sr))
    rw [abs_mul, abs_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left hs (show 0 ≤ |C| * |h| by positivity)
    linarith only [h1, h2]
  have b2 : -(C * (h ^ 2 / 2) * (Real.cos a - cr)) ≤ (1 / 10000 : ℝ) * (|C| * (h ^ 2 / 2)) := by
    have h1 := neg_le_abs (C * (h ^ 2 / 2) * (Real.cos a - cr))
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ h ^ 2 / 2 by positivity)] at h1
    have h2 := mul_le_mul_of_nonneg_left hc (show 0 ≤ |C| * (h ^ 2 / 2) by positivity)
    linarith only [h1, h2]
  have b3 : C * (h ^ 3 / 6) * (Real.sin a - sr) ≤ (1 / 10000 : ℝ) * ((|C| * |h|) * (h ^ 2 / 6)) := by
    have h1 := le_abs_self (C * (h ^ 3 / 6) * (Real.sin a - sr))
    rw [abs_mul, abs_mul] at h1
    have hab3 : |h ^ 3 / 6| = |h| * (h ^ 2 / 6) := by
      have : h ^ 3 / 6 = h * (h ^ 2 / 6) := by ring
      rw [this, abs_mul, abs_of_nonneg (show 0 ≤ h ^ 2 / 6 by positivity)]
    rw [hab3, ← mul_assoc] at h1
    have h2 := mul_le_mul_of_nonneg_left hs (show 0 ≤ |C| * |h| * (h ^ 2 / 6) by positivity)
    linarith only [h1, h2]
  have b4 : C * r4 ≤ (|C| * |h|) * (|h| ^ 3 / 24) := by
    have h1 := le_abs_self (C * r4)
    rw [abs_mul] at h1
    have h4eq : h ^ 4 / 24 = |h| * (|h| ^ 3 / 24) := by
      have : |h| * |h| ^ 3 = |h| ^ 4 := by ring
      rw [mul_div_assoc', this, show |h| ^ 4 = (|h| ^ 2) ^ 2 by ring, sq_abs]; ring
    rw [h4eq] at hr4
    have h2 := mul_le_mul_of_nonneg_left hr4 (abs_nonneg C)
    rw [← mul_assoc] at h2
    exact le_trans h1 h2
  have y1 : |C| * |h| ≤ C ^ 2 / 2 + h ^ 2 / 2 := by
    have h0 := sq_nonneg (|C| - |h|)
    have h1 : (|C| - |h|) ^ 2 = C ^ 2 - 2 * (|C| * |h|) + h ^ 2 := by
      linear_combination sq_abs C + sq_abs h
    linarith only [h0, h1]
  have y2 : |C| * (h ^ 2 / 2) ≤ C ^ 2 / 4 + h ^ 4 / 4 := by
    have h0 := sq_nonneg (|C| - h ^ 2)
    have h1 : (|C| - h ^ 2) ^ 2 = C ^ 2 - 4 * (|C| * (h ^ 2 / 2)) + h ^ 4 := by
      linear_combination sq_abs C
    linarith only [h0, h1]
  have y3 : (|C| * |h|) * (h ^ 2 / 6) ≤ C ^ 2 * h ^ 2 / 12 + h ^ 4 / 12 := by
    have h0 := sq_nonneg (|C| * |h| - h ^ 2)
    have hsq : (|C| * |h|) ^ 2 = C ^ 2 * h ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
    have h1 : (|C| * |h| - h ^ 2) ^ 2 = C ^ 2 * h ^ 2 - 12 * ((|C| * |h|) * (h ^ 2 / 6)) + h ^ 4 := by
      linear_combination hsq
    linarith only [h0, h1]
  have y4 : (|C| * |h|) * (|h| ^ 3 / 24) ≤ C ^ 2 * h ^ 2 / 24 + h ^ 6 / 96 := by
    have h0 := sq_nonneg (2 * (|C| * |h|) - |h| ^ 3)
    have hsq1 : (|C| * |h|) ^ 2 = C ^ 2 * h ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
    have hsq2 : (|h| ^ 3) ^ 2 = h ^ 6 := by
      have : (|h| ^ 3) ^ 2 = (|h| ^ 2) ^ 3 := by ring
      rw [this, sq_abs]; ring
    have h1 : (2 * (|C| * |h|) - |h| ^ 3) ^ 2 = 4 * (C ^ 2 * h ^ 2) - 96 * ((|C| * |h|) * (|h| ^ 3 / 24)) + h ^ 6 := by
      linear_combination 4 * hsq1 + hsq2
    linarith only [h0, h1]
  have hassoc : ((1 / 24 : ℝ) + 1 / 120000) * C ^ 2 * h ^ 2 = ((1 / 24 : ℝ) + 1 / 120000) * (C ^ 2 * h ^ 2) := by ring
  rw [hassoc]
  linarith only [hdecomp, b1, b2, b3, b4, y1, y2, y3, y4]

/-! ### 3. Integer-Scaled Cholesky + Diagonally-Dominant PSD Matrix Reflection -/

/-- Exact integer quadratic form `∑ i, ∑ j, M i j * v i * v j` over `Fin n`. -/
def quadForm {n : ℕ} (M : Fin n → Fin n → ℤ) (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (M i j : ℝ) * v i * v j

/-- Fast kernel-reducible integer dot product over `List.finRange n`. -/
def dotInt {n : ℕ} (f : Fin n → ℤ) : ℤ :=
  (List.finRange n).foldl (fun acc k => acc + f k) 0

private lemma foldl_add_int {α : Type*} (f : α → ℤ) (l : List α) (init : ℤ) :
    l.foldl (fun acc k => acc + f k) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

lemma dotInt_eq_sum {n : ℕ} (f : Fin n → ℤ) : dotInt f = ∑ k : Fin n, f k := by
  unfold dotInt
  rw [foldl_add_int, zero_add]
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  have hfs : (List.finRange n).toFinset = Finset.univ := by ext i; simp
  rw [← hfs, List.sum_toFinset _ hnd]

/-- Residual entry `R i j = S^2 * M i j - K * ∑ k, L i k * L j k`. -/
def cholResid {n : ℕ} (M L : Fin n → Fin n → ℤ) (K S : ℤ) (i j : Fin n) : ℤ :=
  S * S * M i j - K * dotInt (fun k => L i k * L j k)

lemma cholResid_symm {n : ℕ} (M L : Fin n → Fin n → ℤ) (K S : ℤ) {i j : Fin n}
    (hM : M i j = M j i) : cholResid M L K S i j = cholResid M L K S j i := by
  unfold cholResid
  rw [hM, dotInt_eq_sum, dotInt_eq_sum]
  congr 2
  apply Finset.sum_congr rfl; intro k _; ring

/-- Row-wise symmetry (of `M`) + diagonal dominance check for row `i` of `cholResid M L K S`. -/
def isCholeskyDDRow {n : ℕ} (M L : Fin n → Fin n → ℤ) (K S : ℤ) (i : Fin n) : Bool :=
  let rii := cholResid M L K S i i
  let offSum := ((List.finRange n).filter (· ≠ i)).foldl (fun acc j => acc + (cholResid M L K S i j).natAbs) 0
  let symOk := (List.finRange n).all fun j => decide (M i j = M j i)
  symOk && decide ((offSum : ℤ) ≤ rii)

/-- Executable check that `R = S^2 * M - K * (L * Lᵀ)` is symmetric and diagonally dominant. -/
def isCholeskyDD {n : ℕ} (M L : Fin n → Fin n → ℤ) (K S : ℤ) : Bool :=
  (List.finRange n).all fun i => isCholeskyDDRow M L K S i

lemma isCholeskyDD_of_rows {n : ℕ} (M L : Fin n → Fin n → ℤ) (K S : ℤ)
    (h : ∀ i : Fin n, isCholeskyDDRow M L K S i = true) :
    isCholeskyDD M L K S = true := by
  unfold isCholeskyDD
  rw [List.all_eq_true]
  intro i _
  exact h i

private lemma foldl_natAbs_eq_sum {n : ℕ} (f : Fin n → ℤ) (l : List (Fin n)) (init : ℕ) :
    l.foldl (fun acc j => acc + (f j).natAbs) init = init + (l.map (fun j => (f j).natAbs)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

/-- Any symmetric diagonally-dominant integer matrix has nonnegative quadratic form. -/
theorem quadForm_nonneg_of_diag_dom {n : ℕ} (R : Fin n → Fin n → ℤ)
    (hsym : ∀ i j, R i j = R j i)
    (hdd : ∀ i, (∑ j ∈ Finset.univ.filter (· ≠ i), ((R i j).natAbs : ℝ)) ≤ (R i i : ℝ))
    (v : Fin n → ℝ) :
    0 ≤ quadForm R v := by
  -- Use: 2 * R i j * v i * v j ≥ -|R i j| * (v i ^ 2 + v j ^ 2)
  have hpair : ∀ i j : Fin n, i ≠ j →
      -((R i j).natAbs : ℝ) * (v i ^ 2 + v j ^ 2) / 2 ≤ (R i j : ℝ) * v i * v j := by
    intro i j _
    have hab : |(R i j : ℝ)| = ((R i j).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    have h1 : -|(R i j : ℝ)| * |v i * v j| ≤ (R i j : ℝ) * (v i * v j) := by
      have := neg_le_abs ((R i j : ℝ) * (v i * v j))
      rw [abs_mul] at this; linarith
    have h2 : |v i * v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
      rw [abs_mul]
      have := sq_nonneg (|v i| - |v j|)
      nlinarith [sq_abs (v i), sq_abs (v j)]
    have hnn : 0 ≤ |(R i j : ℝ)| := abs_nonneg _
    rw [hab] at h1 hnn
    nlinarith
  have hsum_row : ∀ i : Fin n,
      (R i i : ℝ) * v i ^ 2 - (∑ j ∈ Finset.univ.filter (· ≠ i), ((R i j).natAbs : ℝ) * (v i ^ 2 + v j ^ 2) / 2)
      ≤ ∑ j : Fin n, (R i j : ℝ) * v i * v j := by
    intro i
    have hsplit : ∑ j : Fin n, (R i j : ℝ) * v i * v j =
        (R i i : ℝ) * v i * v i + ∑ j ∈ Finset.univ.filter (· ≠ i), (R i j : ℝ) * v i * v j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      apply Finset.sum_congr
      · ext j; simp [ne_comm]
      · intros; rfl
    rw [hsplit]
    have hsq : (R i i : ℝ) * v i * v i = (R i i : ℝ) * v i ^ 2 := by ring
    rw [hsq]
    have hle : ∑ j ∈ Finset.univ.filter (· ≠ i), (-((R i j).natAbs : ℝ) * (v i ^ 2 + v j ^ 2) / 2) ≤
        ∑ j ∈ Finset.univ.filter (· ≠ i), (R i j : ℝ) * v i * v j := by
      apply Finset.sum_le_sum
      intro j hj
      exact hpair i j (Finset.mem_filter.mp hj).2.symm
    have hneg : ∑ j ∈ Finset.univ.filter (· ≠ i), (-((R i j).natAbs : ℝ) * (v i ^ 2 + v j ^ 2) / 2) =
        -(∑ j ∈ Finset.univ.filter (· ≠ i), ((R i j).natAbs : ℝ) * (v i ^ 2 + v j ^ 2) / 2) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    linarith
  have htot := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hsum_row i)
  -- Show LHS = ∑ i, (R i i - ∑_{j≠i} |R i j|) * v i ^ 2 ≥ 0
  have hlhs : ∑ i : Fin n, ((R i i : ℝ) * v i ^ 2 -
      ∑ j ∈ Finset.univ.filter (· ≠ i), ((R i j).natAbs : ℝ) * (v i ^ 2 + v j ^ 2) / 2) =
      ∑ i : Fin n, ((R i i : ℝ) - ∑ j ∈ Finset.univ.filter (· ≠ i), ((R i j).natAbs : ℝ)) * v i ^ 2 := by
    rw [Finset.sum_sub_distrib]
    have hsplit2 : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· ≠ i), ((R i j).natAbs : ℝ) * (v i ^ 2 + v j ^ 2) / 2 =
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· ≠ i), ((R i j).natAbs : ℝ) * v i ^ 2 / 2) +
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· ≠ i), ((R i j).natAbs : ℝ) * v j ^ 2 / 2) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    have hswap : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· ≠ i), ((R i j).natAbs : ℝ) * v j ^ 2 / 2 =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· ≠ i), ((R i j).natAbs : ℝ) * v i ^ 2 / 2 := by
      trans (∑ i : Fin n, ∑ j : Fin n, if j ≠ i then ((R i j).natAbs : ℝ) * v j ^ 2 / 2 else 0)
      · apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro i _
      by_cases h : i ≠ j
      · simp [h, h.symm, hsym i j]
      · have h' : ¬j ≠ i := fun hne => h hne.symm
        simp [h, h']
    rw [hsplit2, hswap]
    have hcomb : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· ≠ i), ((R i j).natAbs : ℝ) * v i ^ 2 / 2) +
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· ≠ i), ((R i j).natAbs : ℝ) * v i ^ 2 / 2) =
        ∑ i : Fin n, (∑ j ∈ Finset.univ.filter (· ≠ i), ((R i j).natAbs : ℝ)) * v i ^ 2 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hcomb, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  have hnonneg : 0 ≤ ∑ i : Fin n, ((R i i : ℝ) - ∑ j ∈ Finset.univ.filter (· ≠ i), ((R i j).natAbs : ℝ)) * v i ^ 2 := by
    apply Finset.sum_nonneg; intro i _
    have := hdd i
    have hsq : 0 ≤ v i ^ 2 := sq_nonneg _
    nlinarith
  unfold quadForm
  linarith

/-- Soundness of `isCholeskyDD`: if `S^2 * M - K * (L * Lᵀ)` is symmetric & diagonally dominant
with `K > 0, S > 0`, then `0 ≤ quadForm M v` for all `v : Fin n → ℝ`. -/
theorem quadForm_nonneg_of_cholesky_dd {n : ℕ} (M L : Fin n → Fin n → ℤ) (K S : ℤ)
    (hK : 0 < K) (hS : 0 < S) (hchk : isCholeskyDD M L K S = true) (v : Fin n → ℝ) :
    0 ≤ quadForm M v := by
  have hall : ∀ i : Fin n,
      (∀ j : Fin n, cholResid M L K S i j = cholResid M L K S j i) ∧
      ((∑ j ∈ Finset.univ.filter (· ≠ i), ((cholResid M L K S i j).natAbs : ℝ)) ≤ (cholResid M L K S i i : ℝ)) := by
    intro i
    have hi := List.all_eq_true.mp hchk i (List.mem_finRange i)
    unfold isCholeskyDDRow at hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    constructor
    · intro j
      have hj := List.all_eq_true.mp hi.1 j (List.mem_finRange j)
      exact cholResid_symm M L K S (by simpa using hj)
    · have hle_int := hi.2
      rw [foldl_natAbs_eq_sum, zero_add] at hle_int
      have hsum_eq : (∑ j ∈ Finset.univ.filter (· ≠ i), ((cholResid M L K S i j).natAbs : ℕ)) =
          (((List.finRange n).filter (· ≠ i)).map (fun j => (cholResid M L K S i j).natAbs)).sum := by
        have hnd : ((List.finRange n).filter (· ≠ i)).Nodup := (List.nodup_finRange n).filter _
        have hfs : Finset.univ.filter (· ≠ i) = ((List.finRange n).filter (· ≠ i)).toFinset := by
          ext j; simp
        rw [hfs, List.sum_toFinset _ hnd]
      have hle_r : (((((List.finRange n).filter (· ≠ i)).map (fun j => (cholResid M L K S i j).natAbs)).sum : ℕ) : ℝ) ≤
          (cholResid M L K S i i : ℝ) := by
        have h' : ((((((List.finRange n).filter (· ≠ i)).map (fun j => (cholResid M L K S i j).natAbs)).sum : ℕ) : ℤ) : ℝ) ≤
            (cholResid M L K S i i : ℝ) := Int.cast_le.mpr hle_int
        simpa using h'
      rw [← hsum_eq] at hle_r
      simpa [Nat.cast_sum] using hle_r
  have hR_nn : 0 ≤ quadForm (cholResid M L K S) v :=
    quadForm_nonneg_of_diag_dom _ (fun i j => (hall i).1 j) (fun i => (hall i).2) v
  have hLL_nn : 0 ≤ ∑ k : Fin n, (∑ i : Fin n, (L i k : ℝ) * v i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hdecomp : quadForm (cholResid M L K S) v =
      (S : ℝ) * (S : ℝ) * quadForm M v - (K : ℝ) * ∑ k : Fin n, (∑ i : Fin n, (L i k : ℝ) * v i) ^ 2 := by
    unfold quadForm cholResid
    simp only [dotInt_eq_sum]
    have h1 : ∑ i : Fin n, ∑ j : Fin n, ((S * S * M i j - K * ∑ k : Fin n, L i k * L j k : ℤ) : ℝ) * v i * v j =
        (S : ℝ) * (S : ℝ) * (∑ i : Fin n, ∑ j : Fin n, (M i j : ℝ) * v i * v j) -
        (K : ℝ) * (∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, (L i k : ℝ) * (L j k : ℝ)) * v i * v j) := by
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_sum, sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
    rw [h1]
    congr 2
    symm
    have h2 : ∑ k : Fin n, (∑ i : Fin n, (L i k : ℝ) * v i) ^ 2 =
        ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, (L i k : ℝ) * (L j k : ℝ) * v i * v j := by
      apply Finset.sum_congr rfl; intro k _
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [h2, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_mul, Finset.sum_mul]
  have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hSr : (0 : ℝ) < (S : ℝ) * (S : ℝ) := by
    have : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
    positivity
  nlinarith

/-! ### 4. Sparse 4-Variable Polynomial Tree Reflection (`PTree`) -/

/-- Packed 4-variable monomial exponent `(a, b, c, d)` for `z1^a * z2^b * z3^c * z4^d`. -/
abbrev Exp4 := ℕ × ℕ × ℕ × ℕ

def addExp4 (e1 e2 : Exp4) : Exp4 :=
  (e1.1 + e2.1, e1.2.1 + e2.2.1, e1.2.2.1 + e2.2.2.1, e1.2.2.2 + e2.2.2.2)

def exp4Cmp (e1 e2 : Exp4) : Ordering :=
  match compare e1.1 e2.1 with
  | .eq => match compare e1.2.1 e2.2.1 with
    | .eq => match compare e1.2.2.1 e2.2.2.1 with
      | .eq => compare e1.2.2.2 e2.2.2.2
      | o => o
    | o => o
  | o => o

private lemma exp4Cmp_eq_of_eq {e1 e2 : Exp4} (h : exp4Cmp e1 e2 = .eq) : e1 = e2 := by
  rcases e1 with ⟨a1, b1, c1, d1⟩
  rcases e2 with ⟨a2, b2, c2, d2⟩
  unfold exp4Cmp at h
  dsimp only at h
  cases h1 : compare a1 a2 <;> rw [h1] at h
  · simp at h
  · have ha : a1 = a2 := compare_eq_iff_eq.mp h1
    cases h2 : compare b1 b2 <;> rw [h2] at h
    · simp at h
    · have hb : b1 = b2 := compare_eq_iff_eq.mp h2
      cases h3 : compare c1 c2 <;> rw [h3] at h
      · simp at h
      · have hc : c1 = c2 := compare_eq_iff_eq.mp h3
        have hd : d1 = d2 := compare_eq_iff_eq.mp h
        subst ha; subst hb; subst hc; subst hd; rfl
      · simp at h
    · simp at h
  · simp at h

def mon4 (e : Exp4) (z1 z2 z3 z4 : ℝ) : ℝ :=
  z1 ^ e.1 * z2 ^ e.2.1 * z3 ^ e.2.2.1 * z4 ^ e.2.2.2

lemma mon4_add (e1 e2 : Exp4) (z1 z2 z3 z4 : ℝ) :
    mon4 e1 z1 z2 z3 z4 * mon4 e2 z1 z2 z3 z4 = mon4 (addExp4 e1 e2) z1 z2 z3 z4 := by
  unfold mon4 addExp4
  simp only [pow_add]
  ring

/-- Binary search tree mapping `Exp4` monomials to integer coefficients. -/
inductive PTree where
  | leaf : PTree
  | node : Exp4 → ℤ → PTree → PTree → PTree
  deriving Repr, DecidableEq

def PTree.eval (z1 z2 z3 z4 : ℝ) : PTree → ℝ
  | .leaf => 0
  | .node e c l r => (c : ℝ) * mon4 e z1 z2 z3 z4 + l.eval z1 z2 z3 z4 + r.eval z1 z2 z3 z4

def PTree.insert (e : Exp4) (c : ℤ) : PTree → PTree
  | .leaf => if c == 0 then .leaf else .node e c .leaf .leaf
  | .node e' c' l r =>
    match exp4Cmp e e' with
    | .lt => .node e' c' (l.insert e c) r
    | .gt => .node e' c' l (r.insert e c)
    | .eq => .node e' (c' + c) l r

lemma PTree.eval_insert (t : PTree) (e : Exp4) (c : ℤ) (z1 z2 z3 z4 : ℝ) :
    (t.insert e c).eval z1 z2 z3 z4 = t.eval z1 z2 z3 z4 + (c : ℝ) * mon4 e z1 z2 z3 z4 := by
  induction t with
  | leaf =>
    unfold PTree.insert
    by_cases hc : c = 0
    · subst hc; simp [PTree.eval]
    · simp [hc, PTree.eval]
  | node e' c' l r ihl ihr =>
    unfold PTree.insert
    cases hcmp : exp4Cmp e e'
    · simp only [PTree.eval, ihl]; ring
    · have heq : e = e' := exp4Cmp_eq_of_eq hcmp
      subst heq
      simp only [PTree.eval, Int.cast_add]; ring
    · simp only [PTree.eval, ihr]; ring

def evalPolyList (z1 z2 z3 z4 : ℝ) : List (Exp4 × ℤ) → ℝ
  | [] => 0
  | (e, c) :: xs => (c : ℝ) * mon4 e z1 z2 z3 z4 + evalPolyList z1 z2 z3 z4 xs

lemma evalPolyList_append (z1 z2 z3 z4 : ℝ) (xs ys : List (Exp4 × ℤ)) :
    evalPolyList z1 z2 z3 z4 (xs ++ ys) =
      evalPolyList z1 z2 z3 z4 xs + evalPolyList z1 z2 z3 z4 ys := by
  induction xs with
  | nil => simp [evalPolyList]
  | cons p xs ih =>
    rcases p with ⟨e, c⟩
    simp only [List.cons_append, evalPolyList, ih]; ring

def PTree.toList : PTree → List (Exp4 × ℤ)
  | .leaf => []
  | .node e c l r =>
    if c == 0 then l.toList ++ r.toList
    else l.toList ++ [(e, c)] ++ r.toList

lemma PTree.eval_eq_evalPolyList (t : PTree) (z1 z2 z3 z4 : ℝ) :
    t.eval z1 z2 z3 z4 = evalPolyList z1 z2 z3 z4 t.toList := by
  induction t with
  | leaf => rfl
  | node e c l r ihl ihr =>
    unfold PTree.toList PTree.eval
    by_cases hc : c = 0
    · subst hc
      simp only [beq_self_eq_true, ↓reduceIte, evalPolyList_append, ← ihl, ← ihr, Int.cast_zero, zero_mul, zero_add]
    · have hbeq : (c == 0) = false := beq_false_of_ne hc
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, evalPolyList_append, evalPolyList, ← ihl, ← ihr]
      ring

theorem PTree.eval_eq_of_toList_eq {t1 t2 : PTree} (h : t1.toList = t2.toList)
    (z1 z2 z3 z4 : ℝ) : t1.eval z1 z2 z3 z4 = t2.eval z1 z2 z3 z4 := by
  rw [PTree.eval_eq_evalPolyList, PTree.eval_eq_evalPolyList, h]

theorem PTree.eval_eq_zero_of_toList_nil {t : PTree} (h : t.toList = [])
    (z1 z2 z3 z4 : ℝ) : t.eval z1 z2 z3 z4 = 0 := by
  rw [PTree.eval_eq_evalPolyList, h]; rfl

def PTree.insertList (t : PTree) (xs : List (Exp4 × ℤ)) : PTree :=
  xs.foldl (fun acc p => acc.insert p.1 p.2) t

lemma PTree.eval_insertList (t : PTree) (xs : List (Exp4 × ℤ)) (z1 z2 z3 z4 : ℝ) :
    (t.insertList xs).eval z1 z2 z3 z4 = t.eval z1 z2 z3 z4 + evalPolyList z1 z2 z3 z4 xs := by
  induction xs generalizing t with
  | nil => simp [PTree.insertList, evalPolyList]
  | cons p xs ih =>
    rcases p with ⟨e, c⟩
    simp only [PTree.insertList, List.foldl_cons, evalPolyList]
    rw [show List.foldl (fun acc p => acc.insert p.1 p.2) (t.insert e c) xs = (t.insert e c).insertList xs from rfl]
    rw [ih, PTree.eval_insert]
    ring

/-- Insert `scale * quadForm M (fun i => mon4 (exps i) z)` into a `PTree`. -/
def PTree.insertQuadForm {n : ℕ} (t : PTree) (scale : ℤ) (M : Fin n → Fin n → ℤ)
    (exps : Fin n → Exp4) : PTree :=
  (List.finRange n).foldl (fun t1 i =>
    (List.finRange n).foldl (fun t2 j =>
      t2.insert (addExp4 (exps i) (exps j)) (scale * M i j)) t1) t

private lemma eval_foldl_insert {α : Type*} (l : List α) (t : PTree)
    (e : α → Exp4) (c : α → ℤ) (z1 z2 z3 z4 : ℝ) :
    (l.foldl (fun acc x => acc.insert (e x) (c x)) t).eval z1 z2 z3 z4 =
      t.eval z1 z2 z3 z4 + (l.map (fun x => (c x : ℝ) * mon4 (e x) z1 z2 z3 z4)).sum := by
  induction l generalizing t with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, PTree.eval_insert]
    ring

private lemma finRange_sum_eq_finset {n : ℕ} (f : Fin n → ℝ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  have hfs : (List.finRange n).toFinset = Finset.univ := by ext i; simp
  rw [← hfs, List.sum_toFinset _ hnd]

lemma PTree.eval_insertQuadForm {n : ℕ} (t : PTree) (scale : ℤ) (M : Fin n → Fin n → ℤ)
    (exps : Fin n → Exp4) (z1 z2 z3 z4 : ℝ) :
    (t.insertQuadForm scale M exps).eval z1 z2 z3 z4 =
      t.eval z1 z2 z3 z4 + (scale : ℝ) * quadForm M (fun i => mon4 (exps i) z1 z2 z3 z4) := by
  unfold PTree.insertQuadForm quadForm
  have houter : ∀ (ls : List (Fin n)) (t0 : PTree),
      (ls.foldl (fun t1 i =>
        (List.finRange n).foldl (fun t2 j =>
          t2.insert (addExp4 (exps i) (exps j)) (scale * M i j)) t1) t0).eval z1 z2 z3 z4 =
      t0.eval z1 z2 z3 z4 +
        (ls.map (fun i => ∑ j : Fin n, (scale : ℝ) * (M i j : ℝ) * mon4 (exps i) z1 z2 z3 z4 * mon4 (exps j) z1 z2 z3 z4)).sum := by
    intro ls
    induction ls with
    | nil => intro t0; simp
    | cons i is ih =>
      intro t0
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, eval_foldl_insert, finRange_sum_eq_finset]
      have hterm : ∑ j : Fin n, ((scale * M i j : ℤ) : ℝ) * mon4 (addExp4 (exps i) (exps j)) z1 z2 z3 z4 =
          ∑ j : Fin n, (scale : ℝ) * (M i j : ℝ) * mon4 (exps i) z1 z2 z3 z4 * mon4 (exps j) z1 z2 z3 z4 := by
        apply Finset.sum_congr rfl; intro j _
        rw [Int.cast_mul, ← mon4_add]; ring
      rw [hterm]; ring
  rw [houter, finRange_sum_eq_finset, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; ring

/-- Insert `scale * quadForm M (mon4 ∘ exps) * evalPolyList poly` into a `PTree`. -/
def PTree.insertQuadFormMul {n : ℕ} (t : PTree) (scale : ℤ) (M : Fin n → Fin n → ℤ)
    (exps : Fin n → Exp4) (poly : List (Exp4 × ℤ)) : PTree :=
  poly.foldl (fun t0 p =>
    (List.finRange n).foldl (fun t1 i =>
      (List.finRange n).foldl (fun t2 j =>
        t2.insert (addExp4 (addExp4 (exps i) (exps j)) p.1) (scale * p.2 * M i j)) t1) t0) t

lemma PTree.eval_insertQuadFormMul {n : ℕ} (t : PTree) (scale : ℤ) (M : Fin n → Fin n → ℤ)
    (exps : Fin n → Exp4) (poly : List (Exp4 × ℤ)) (z1 z2 z3 z4 : ℝ) :
    (t.insertQuadFormMul scale M exps poly).eval z1 z2 z3 z4 =
      t.eval z1 z2 z3 z4 +
        (scale : ℝ) * quadForm M (fun i => mon4 (exps i) z1 z2 z3 z4) *
          evalPolyList z1 z2 z3 z4 poly := by
  unfold PTree.insertQuadFormMul
  induction poly generalizing t with
  | nil => simp [evalPolyList]
  | cons p ps ih =>
    rcases p with ⟨ep, cp⟩
    simp only [List.foldl_cons, evalPolyList]
    rw [ih]
    have hstep : ((List.finRange n).foldl (fun t1 i =>
        (List.finRange n).foldl (fun t2 j =>
          t2.insert (addExp4 (addExp4 (exps i) (exps j)) ep) (scale * cp * M i j)) t1) t).eval z1 z2 z3 z4 =
        t.eval z1 z2 z3 z4 +
          (scale : ℝ) * (cp : ℝ) * mon4 ep z1 z2 z3 z4 *
            quadForm M (fun i => mon4 (exps i) z1 z2 z3 z4) := by
      have houter : ∀ (ls : List (Fin n)) (t0 : PTree),
          (ls.foldl (fun t1 i =>
            (List.finRange n).foldl (fun t2 j =>
              t2.insert (addExp4 (addExp4 (exps i) (exps j)) ep) (scale * cp * M i j)) t1) t0).eval z1 z2 z3 z4 =
          t0.eval z1 z2 z3 z4 +
            (ls.map (fun i => ∑ j : Fin n, (scale : ℝ) * (cp : ℝ) * mon4 ep z1 z2 z3 z4 *
              ((M i j : ℝ) * mon4 (exps i) z1 z2 z3 z4 * mon4 (exps j) z1 z2 z3 z4))).sum := by
        intro ls
        induction ls with
        | nil => intro t0; simp
        | cons i is ihi =>
          intro t0
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          rw [ihi, eval_foldl_insert, finRange_sum_eq_finset]
          have hterm : ∑ j : Fin n, ((scale * cp * M i j : ℤ) : ℝ) *
              mon4 (addExp4 (addExp4 (exps i) (exps j)) ep) z1 z2 z3 z4 =
              ∑ j : Fin n, (scale : ℝ) * (cp : ℝ) * mon4 ep z1 z2 z3 z4 *
                ((M i j : ℝ) * mon4 (exps i) z1 z2 z3 z4 * mon4 (exps j) z1 z2 z3 z4) := by
            apply Finset.sum_congr rfl; intro j _
            rw [Int.cast_mul, Int.cast_mul, ← mon4_add, ← mon4_add]; ring
          rw [hterm]; ring
      rw [houter, finRange_sum_eq_finset]
      unfold quadForm
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
    rw [hstep]; ring

/-- Insert `scale * ∑ i ∈ rows, ∑ j, M i j * mon4(exps i) * mon4(exps j)` into a `PTree`. -/
def PTree.insertQuadFormRows {n : ℕ} (t : PTree) (scale : ℤ) (M : Fin n → Fin n → ℤ)
    (exps : Fin n → Exp4) (rows : List (Fin n)) : PTree :=
  rows.foldl (fun t1 i =>
    (List.finRange n).foldl (fun t2 j =>
      t2.insert (addExp4 (exps i) (exps j)) (scale * M i j)) t1) t

lemma PTree.eval_insertQuadFormRows {n : ℕ} (t : PTree) (scale : ℤ) (M : Fin n → Fin n → ℤ)
    (exps : Fin n → Exp4) (rows : List (Fin n)) (z1 z2 z3 z4 : ℝ) :
    (t.insertQuadFormRows scale M exps rows).eval z1 z2 z3 z4 =
      t.eval z1 z2 z3 z4 +
        (rows.map (fun i => ∑ j : Fin n, (scale : ℝ) * (M i j : ℝ) *
          mon4 (exps i) z1 z2 z3 z4 * mon4 (exps j) z1 z2 z3 z4)).sum := by
  unfold PTree.insertQuadFormRows
  induction rows generalizing t with
  | nil => simp
  | cons i is ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, eval_foldl_insert, finRange_sum_eq_finset]
    have hterm : ∑ j : Fin n, ((scale * M i j : ℤ) : ℝ) * mon4 (addExp4 (exps i) (exps j)) z1 z2 z3 z4 =
        ∑ j : Fin n, (scale : ℝ) * (M i j : ℝ) * mon4 (exps i) z1 z2 z3 z4 * mon4 (exps j) z1 z2 z3 z4 := by
      apply Finset.sum_congr rfl; intro j _
      rw [Int.cast_mul, ← mon4_add]; ring
    rw [hterm]; ring

lemma quadForm_eq_rows_append {n : ℕ} (scale : ℤ) (M : Fin n → Fin n → ℤ)
    (exps : Fin n → Exp4) (chunks : List (List (Fin n)))
    (hcat : chunks.flatten = List.finRange n) (z1 z2 z3 z4 : ℝ) :
    (scale : ℝ) * quadForm M (fun i => mon4 (exps i) z1 z2 z3 z4) =
      (chunks.map (fun rows => (rows.map (fun i => ∑ j : Fin n, (scale : ℝ) * (M i j : ℝ) *
        mon4 (exps i) z1 z2 z3 z4 * mon4 (exps j) z1 z2 z3 z4)).sum)).sum := by
  let f : Fin n → ℝ := fun i => ∑ j : Fin n, (scale : ℝ) * (M i j : ℝ) *
    mon4 (exps i) z1 z2 z3 z4 * mon4 (exps j) z1 z2 z3 z4
  have h1 : (chunks.map (fun rows => (rows.map f).sum)).sum = ((chunks.flatten).map f).sum := by
    clear hcat
    induction chunks with
    | nil => simp
    | cons c cs ih => simp [List.flatten_cons, List.map_append, List.sum_append, ih]
  rw [h1, hcat, finRange_sum_eq_finset]
  unfold quadForm f
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; ring

end DroopMicrogrid.SOSReflect
