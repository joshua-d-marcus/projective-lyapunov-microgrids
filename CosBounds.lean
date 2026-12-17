import SinBounds

/-!
# Elementary Taylor Bounds for `Real.cos` and Fixed-Point `Int` Cosine Interval Arithmetic

Extends `SinBounds` with zero-`sorry` fixed-point `Int` interval bounds `fpCos`
(using the already-proved `cos_ge_c6` and `cos_le_c8` Taylor inequalities) and
the second-order Taylor remainder `|cos(a + h) - cos a + sin a * h| ≤ h^2 / 2`
for lossy AC power-flow certificates (`B sin δ + G (1 - cos δ)`).
-/

namespace DroopMicrogrid.SinBounds

/-! ### 1. Second-Order Taylor Remainder for `Real.cos` (Zone 1 Local Proof) -/

private lemma sin_sub_le_of_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Real.sin (a + t) - Real.sin a ≤ t := by
  let f : ℝ → ℝ := fun s => s - (Real.sin (a + s) - Real.sin a)
  have hf0 : 0 ≤ f 0 := by simp [f]
  have hd : ∀ s, HasDerivAt f (1 - Real.cos (a + s)) s := by
    intro s
    have hs : HasDerivAt (fun u => Real.sin (a + u)) (Real.cos (a + s)) s := by
      simpa using (Real.hasDerivAt_sin (a + s)).comp s ((hasDerivAt_const s a).add (hasDerivAt_id s))
    convert (hasDerivAt_id s).sub (hs.sub (hasDerivAt_const s (Real.sin a))) using 1; ring
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
      (fun s _ => by rw [(hd s).deriv]; linarith [Real.cos_le_one (a + s)])
  have := le_trans hf0 (hmono Set.left_mem_Ici ht ht)
  dsimp only [f] at this; linarith

private lemma neg_le_sin_sub_of_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    -t ≤ Real.sin (a + t) - Real.sin a := by
  let f : ℝ → ℝ := fun s => (Real.sin (a + s) - Real.sin a) + s
  have hf0 : 0 ≤ f 0 := by simp [f]
  have hd : ∀ s, HasDerivAt f (Real.cos (a + s) + 1) s := by
    intro s
    have hs : HasDerivAt (fun u => Real.sin (a + u)) (Real.cos (a + s)) s := by
      simpa using (Real.hasDerivAt_sin (a + s)).comp s ((hasDerivAt_const s a).add (hasDerivAt_id s))
    convert (hs.sub (hasDerivAt_const s (Real.sin a))).add (hasDerivAt_id s) using 1; ring
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
      (fun s _ => by rw [(hd s).deriv]; linarith [Real.neg_one_le_cos (a + s)])
  have := le_trans hf0 (hmono Set.left_mem_Ici ht ht)
  dsimp only [f] at this; linarith

private lemma cos_taylor_nonneg (a : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    |Real.cos (a + h) - Real.cos a + Real.sin a * h| ≤ h ^ 2 / 2 := by
  have h_upper : Real.cos (a + h) - Real.cos a + Real.sin a * h ≤ h ^ 2 / 2 := by
    let f : ℝ → ℝ := fun t => t ^ 2 / 2 - (Real.cos (a + t) - Real.cos a + Real.sin a * t)
    have hf0 : 0 ≤ f 0 := by simp [f]
    have hd : ∀ t, HasDerivAt f (t + Real.sin (a + t) - Real.sin a) t := by
      intro t
      have h1 : HasDerivAt (fun s => s ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      have h2 : HasDerivAt (fun s => Real.cos (a + s)) (-Real.sin (a + t)) t := by
        simpa using (Real.hasDerivAt_cos (a + t)).comp t ((hasDerivAt_const t a).add (hasDerivAt_id t))
      have h3 : HasDerivAt (fun s => Real.sin a * s) (Real.sin a) t := by
        simpa using (hasDerivAt_id t).const_mul (Real.sin a)
      convert h1.sub ((h2.sub (hasDerivAt_const t (Real.cos a))).add h3) using 1; ring
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Ici] at ht; rw [(hd t).deriv]
          linarith [neg_le_sin_sub_of_nonneg a (le_of_lt ht)])
    have := le_trans hf0 (hmono Set.left_mem_Ici hh hh)
    dsimp only [f] at this; linarith
  have h_lower : -(h ^ 2 / 2) ≤ Real.cos (a + h) - Real.cos a + Real.sin a * h := by
    let f : ℝ → ℝ := fun t => (Real.cos (a + t) - Real.cos a + Real.sin a * t) + t ^ 2 / 2
    have hf0 : 0 ≤ f 0 := by simp [f]
    have hd : ∀ t, HasDerivAt f (t - (Real.sin (a + t) - Real.sin a)) t := by
      intro t
      have h1 : HasDerivAt (fun s => s ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      have h2 : HasDerivAt (fun s => Real.cos (a + s)) (-Real.sin (a + t)) t := by
        simpa using (Real.hasDerivAt_cos (a + t)).comp t ((hasDerivAt_const t a).add (hasDerivAt_id t))
      have h3 : HasDerivAt (fun s => Real.sin a * s) (Real.sin a) t := by
        simpa using (hasDerivAt_id t).const_mul (Real.sin a)
      convert ((h2.sub (hasDerivAt_const t (Real.cos a))).add h3).add h1 using 1; ring
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Ici] at ht; rw [(hd t).deriv]
          linarith [sin_sub_le_of_nonneg a (le_of_lt ht)])
    have := le_trans hf0 (hmono Set.left_mem_Ici hh hh)
    dsimp only [f] at this; linarith
  exact abs_le.mpr ⟨h_lower, h_upper⟩

/-- Second-order Taylor remainder for `Real.cos`:
    `|cos(a + h) - cos a + sin a * h| ≤ h^2 / 2` for all `a, h ∈ ℝ`. -/
lemma cos_taylor_remainder (a h : ℝ) :
    |Real.cos (a + h) - Real.cos a + Real.sin a * h| ≤ h ^ 2 / 2 := by
  by_cases hh : 0 ≤ h
  · exact cos_taylor_nonneg a hh
  · have hneg : 0 ≤ -h := by linarith
    have h1 := cos_taylor_nonneg (-a) hneg
    have h_eq : Real.cos (-a + -h) - Real.cos (-a) + Real.sin (-a) * -h =
        Real.cos (a + h) - Real.cos a + Real.sin a * h := by
      have : -a + -h = -(a + h) := by ring
      rw [this, Real.cos_neg, Real.cos_neg, Real.sin_neg]; ring
    rw [h_eq] at h1
    simpa [neg_sq] using h1

/-! ### 2. Fixed-Point `Int` Bounds for `Real.cos` at Scale `S = 1_000_000` -/

def cosLoNonneg (n : Int) : Int :=
  SCALE
    - cdiv (n ^ 2) (2 * SCALE)
    + fdiv (n ^ 4) (24 * SCALE ^ 3)
    - cdiv (n ^ 6) (720 * SCALE ^ 5)

def cosHiNonneg (n : Int) : Int :=
  SCALE
    - fdiv (n ^ 2) (2 * SCALE)
    + cdiv (n ^ 4) (24 * SCALE ^ 3)
    - fdiv (n ^ 6) (720 * SCALE ^ 5)
    + cdiv (n ^ 8) (40320 * SCALE ^ 7)

def fpCos (a : FPInterval) : FPInterval :=
  if 0 ≤ a.lo then ⟨cosLoNonneg a.hi, cosHiNonneg a.lo⟩
  else if a.hi ≤ 0 then ⟨cosLoNonneg (-a.lo), cosHiNonneg (-a.hi)⟩
  else
    let m := max (-a.lo) a.hi
    ⟨cosLoNonneg m, SCALE⟩

lemma cosLoNonneg_le_cos {n : Int} (hn : 0 ≤ n) :
    ((cosLoNonneg n : Int) : ℝ) / SCALER ≤ Real.cos ((n : ℝ) / SCALER) := by
  have hS : (0 : ℝ) < SCALER := by norm_num [SCALER, SCALE]
  have hx : 0 ≤ (n : ℝ) / SCALER := div_nonneg (Int.cast_nonneg.mpr hn) (le_of_lt hS)
  have htay := cos_ge_c6 hx
  rw [div_le_iff₀ hS]
  unfold cosLoNonneg
  have h2 := div_le_cdiv (x := n ^ 2) (d := 2 * SCALE) (by norm_num [SCALE])
  have h4 := fdiv_le_div (x := n ^ 4) (d := 24 * SCALE ^ 3) (by norm_num [SCALE])
  have h6 := div_le_cdiv (x := n ^ 6) (d := 720 * SCALE ^ 5) (by norm_num [SCALE])
  have hmul : (1000000 : ℝ) - (n : ℝ) ^ 2 / (2 * (1000000 : ℝ)) +
      (n : ℝ) ^ 4 / (24 * (1000000 : ℝ) ^ 3) - (n : ℝ) ^ 6 / (720 * (1000000 : ℝ) ^ 5) ≤
      Real.cos ((n : ℝ) / (1000000 : ℝ)) * (1000000 : ℝ) := by
    have := mul_le_mul_of_nonneg_right htay (le_of_lt hS)
    dsimp only [SCALER, SCALE] at this
    push_cast at this
    convert this using 1; field_simp; ring
  dsimp only [SCALER, SCALE] at hmul ⊢
  push_cast at h2 h4 h6 ⊢
  linarith

lemma cos_le_cosHiNonneg {n : Int} (hn : 0 ≤ n) :
    Real.cos ((n : ℝ) / SCALER) ≤ ((cosHiNonneg n : Int) : ℝ) / SCALER := by
  have hS : (0 : ℝ) < SCALER := by norm_num [SCALER, SCALE]
  have hx : 0 ≤ (n : ℝ) / SCALER := div_nonneg (Int.cast_nonneg.mpr hn) (le_of_lt hS)
  have htay := cos_le_c8 hx
  rw [le_div_iff₀ hS]
  unfold cosHiNonneg
  have h2 := fdiv_le_div (x := n ^ 2) (d := 2 * SCALE) (by norm_num [SCALE])
  have h4 := div_le_cdiv (x := n ^ 4) (d := 24 * SCALE ^ 3) (by norm_num [SCALE])
  have h6 := fdiv_le_div (x := n ^ 6) (d := 720 * SCALE ^ 5) (by norm_num [SCALE])
  have h8 := div_le_cdiv (x := n ^ 8) (d := 40320 * SCALE ^ 7) (by norm_num [SCALE])
  have hmul : Real.cos ((n : ℝ) / (1000000 : ℝ)) * (1000000 : ℝ) ≤
      (1000000 : ℝ) - (n : ℝ) ^ 2 / (2 * (1000000 : ℝ)) +
      (n : ℝ) ^ 4 / (24 * (1000000 : ℝ) ^ 3) - (n : ℝ) ^ 6 / (720 * (1000000 : ℝ) ^ 5) +
      (n : ℝ) ^ 8 / (40320 * (1000000 : ℝ) ^ 7) := by
    have := mul_le_mul_of_nonneg_right htay (le_of_lt hS)
    dsimp only [SCALER, SCALE] at this
    push_cast at this
    convert this using 1; field_simp; ring
  dsimp only [SCALER, SCALE] at hmul ⊢
  push_cast at h2 h4 h6 h8 ⊢
  linarith

/-- Soundness of `fpCos` on `[-1.2, 1.2] ⊆ [-π, π]` where `Real.cos` is even and
    antitone on `[0, π]`. -/
lemma mem_cos {a : FPInterval} {x : ℝ} (hx : a.mem x)
    (hlo : -1200000 ≤ a.lo) (hhi : a.hi ≤ 1200000) :
    (fpCos a).mem (Real.cos x) := by
  have hS : (0 : ℝ) < SCALER := by norm_num [SCALER, SCALE]
  have hpi : (1.2 : ℝ) ≤ Real.pi := by have := Real.pi_gt_three; linarith
  have hhi_le : (a.hi : ℝ) / SCALER ≤ Real.pi := by
    have : (a.hi : ℝ) / SCALER ≤ (1200000 : ℝ) / SCALER :=
      div_le_div_of_nonneg_right (by exact_mod_cast hhi) (le_of_lt hS)
    norm_num [SCALER, SCALE] at this; linarith
  have hlo_ge : -Real.pi ≤ (a.lo : ℝ) / SCALER := by
    have : (-1200000 : ℝ) / SCALER ≤ (a.lo : ℝ) / SCALER :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlo) (le_of_lt hS)
    norm_num [SCALER, SCALE] at this; linarith
  unfold FPInterval.mem fpCos at *
  by_cases h1 : 0 ≤ a.lo
  · simp only [h1, ↓reduceIte]
    have hlo_nn : (0 : ℝ) ≤ (a.lo : ℝ) / SCALER := div_nonneg (Int.cast_nonneg.mpr h1) (le_of_lt hS)
    have hx_nn : 0 ≤ x := le_trans hlo_nn hx.1
    have hhi_nn : 0 ≤ a.hi := by
      have : (a.lo : ℝ) / SCALER ≤ (a.hi : ℝ) / SCALER := le_trans hx.1 hx.2
      have : (a.lo : ℝ) ≤ (a.hi : ℝ) := (div_le_div_iff_of_pos_right hS).mp this
      have : a.lo ≤ a.hi := by exact_mod_cast this
      omega
    constructor
    · exact le_trans (cosLoNonneg_le_cos hhi_nn)
        (Real.strictAntiOn_cos.antitoneOn ⟨hx_nn, le_trans hx.2 hhi_le⟩ ⟨le_trans hx_nn hx.2, hhi_le⟩ hx.2)
    · exact le_trans
        (Real.strictAntiOn_cos.antitoneOn ⟨hlo_nn, le_trans (le_trans hx.1 hx.2) hhi_le⟩ ⟨hx_nn, le_trans hx.2 hhi_le⟩ hx.1)
        (cos_le_cosHiNonneg h1)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : a.hi ≤ 0
    · simp only [h2, ↓reduceIte]
      have hhi_np : (a.hi : ℝ) / SCALER ≤ 0 := div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr h2) (le_of_lt hS)
      have hx_np : x ≤ 0 := le_trans hx.2 hhi_np
      have hlo_np : a.lo ≤ 0 := by omega
      have h_neg_hi_nn : 0 ≤ -a.hi := by omega
      have h_neg_lo_nn : 0 ≤ -a.lo := by omega
      have h_nx_nn : 0 ≤ -x := by linarith
      have h_nx_lo : ((-a.hi : Int) : ℝ) / SCALER ≤ -x := by push_cast; rw [neg_div]; linarith [hx.2]
      have h_nx_hi : -x ≤ ((-a.lo : Int) : ℝ) / SCALER := by push_cast; rw [neg_div]; linarith [hx.1]
      have h_nlo_le_pi : ((-a.lo : Int) : ℝ) / SCALER ≤ Real.pi := by push_cast; rw [neg_div]; linarith
      rw [← Real.cos_neg x]
      constructor
      · exact le_trans (cosLoNonneg_le_cos h_neg_lo_nn)
          (Real.strictAntiOn_cos.antitoneOn ⟨h_nx_nn, le_trans h_nx_hi h_nlo_le_pi⟩
            ⟨le_trans h_nx_nn h_nx_hi, h_nlo_le_pi⟩ h_nx_hi)
      · exact le_trans
          (Real.strictAntiOn_cos.antitoneOn ⟨div_nonneg (Int.cast_nonneg.mpr h_neg_hi_nn) (le_of_lt hS),
            le_trans (le_trans h_nx_lo h_nx_hi) h_nlo_le_pi⟩
            ⟨h_nx_nn, le_trans h_nx_hi h_nlo_le_pi⟩ h_nx_lo)
          (cos_le_cosHiNonneg h_neg_hi_nn)
    · simp only [h2, ↓reduceIte]
      set m := max (-a.lo) a.hi
      have hm_nn : 0 ≤ m := le_trans (by omega : 0 ≤ -a.lo) (le_max_left _ _)
      have hm_le_pi : (m : ℝ) / SCALER ≤ Real.pi := by
        have hm_le : m ≤ 1200000 := max_le (by omega) hhi
        have : (m : ℝ) / SCALER ≤ (1200000 : ℝ) / SCALER :=
          div_le_div_of_nonneg_right (by exact_mod_cast hm_le) (le_of_lt hS)
        norm_num [SCALER, SCALE] at this; linarith
      have habs_le : |x| ≤ (m : ℝ) / SCALER := by
        rw [abs_le]
        have h_ml : (-m : ℝ) / SCALER ≤ (a.lo : ℝ) / SCALER := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hS)
          have : -a.lo ≤ m := le_max_left _ _
          have : -(m : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast (by omega : -m ≤ a.lo)
          linarith
        have h_mh : (a.hi : ℝ) / SCALER ≤ (m : ℝ) / SCALER :=
          div_le_div_of_nonneg_right (by exact_mod_cast (le_max_right (-a.lo) a.hi)) (le_of_lt hS)
        rw [neg_div] at h_ml
        exact ⟨le_trans h_ml hx.1, le_trans hx.2 h_mh⟩
      constructor
      · rw [← Real.cos_abs x]
        exact le_trans (cosLoNonneg_le_cos hm_nn)
          (Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg x, le_trans habs_le hm_le_pi⟩
            ⟨le_trans (abs_nonneg x) habs_le, hm_le_pi⟩ habs_le)
      · have : ((SCALE : Int) : ℝ) / SCALER = 1 := by norm_num [SCALER, SCALE]
        rw [this]; exact Real.cos_le_one x

end DroopMicrogrid.SinBounds
