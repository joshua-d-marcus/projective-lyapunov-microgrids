import SinBounds
import LimitedInverter

/-!
# A certificate check in exact fractions for the clearing time

`check b T pieces` is a computation on rational numbers. `survives_of_check` proves that when it
returns `true`, every fault of at most `T` seconds is survived for every plant value in the box `b`
and every current limiter. `scripts/clearing_time.py` finds the pieces and repeats the same check.
-/

namespace DroopMicrogrid.ClearingTime

open Set

/-- Ranges of the plant values. The resistance lies between `k1` and `k2` times the reactance. The
voltage left during the fault is at most `sag`. -/
structure Box where
  (P1 P2 X1 X2 k1 k2 I1 I2 m1 m2 τ1 τ2 sag : ℚ)

/-- On the stretch that ends at angle `g`, the power is at least `low`. `q` bounds the series
resistance of the limiter there. -/
structure Step where
  (g q low : ℚ)

/-- Certificate for reactances from `Xa` to `Xb`. `d0` bounds the operating angle, `dc` the angle at
clearing, `uc` the rate at clearing times `τ`, and `du` is the angle up to which the inverter
delivers more than its setpoint. -/
structure Piece where
  (Xa Xb d0 du q dc uc : ℚ)
  steps : List Step

def sinLo (y : ℚ) : ℚ := y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040
def cosLo (y : ℚ) : ℚ := 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720
def cosHi (y : ℚ) : ℚ := 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320
def expLo (x : ℚ) : ℚ :=
  if x ≤ 16 then (1 - x / 16 + (x / 16) ^ 2 / 2 - (x / 16) ^ 3 / 6) ^ 16 else 0
def expHi (x : ℚ) : ℚ := if x ≤ 16 then (1 - x / 16 + (x / 16) ^ 2 / 2) ^ 16 else (1 / 2) ^ 16

def idleLow (b : Box) (p : Piece) (g : ℚ) : ℚ :=
  (p.Xb * sinLo g + b.k1 * p.Xa * (1 - cosHi g)) / ((b.k2 * p.Xb) ^ 2 + p.Xb ^ 2)

def actsLow (b : Box) (p : Piece) (g q : ℚ) : ℚ :=
  b.I1 ^ 2 * (b.k1 * p.Xa - q / 2 + p.Xa / 2 * (sinLo g / (1 - cosLo g)))

def resOk (b : Box) (p : Piece) (g q : ℚ) : Bool :=
  decide (0 ≤ q) && decide (2 * (1 - cosLo g) / b.I1 ^ 2 - p.Xa ^ 2 ≤ q ^ 2)

def stepsOk (b : Box) (p : Piece) : ℚ → List Step → Bool
  | g, [] => decide (g = p.du)
  | g, s :: l => decide (g < s.g) && decide (b.P2 ≤ s.low) && decide (s.low ≤ idleLow b p g) &&
      decide (s.low ≤ actsLow b p s.g s.q) && resOk b p s.g s.q && stepsOk b p s.g l

def area (b : Box) : ℚ → List Step → ℚ
  | _, [] => 0
  | g, s :: l => (s.low - b.P2) * (s.g - g) + area b s.g l

def pieceOk (b : Box) (T : ℚ) (p : Piece) : Bool :=
  stepsOk b p p.dc p.steps && resOk b p p.du p.q &&
  decide (0 < p.d0 ∧ p.d0 ≤ p.dc ∧ p.dc < p.du ∧ p.du ≤ 3 / 2 ∧
    b.P2 ≤ idleLow b p p.d0 ∧ b.P2 ≤ actsLow b p p.du p.q ∧
    b.k2 * p.Xb * b.I2 ^ 2 < b.P1 ∧
    (b.I2 + b.k2 * p.Xb * b.I2 ^ 2 - b.P1) * p.du ≤ 3 * (b.P1 - b.k2 * p.Xb * b.I2 ^ 2) ∧
    b.sag ≤ cosLo p.du ∧ b.sag * b.I2 + b.k2 * p.Xb * b.I2 ^ 2 ≤ b.P1 ∧
    p.d0 + b.m2 * b.P2 * (T - b.τ1 * (1 - expHi (T / b.τ2))) ≤ p.dc ∧
    b.τ2 * (b.m2 * b.P2) * (1 - expLo (T / b.τ1)) ≤ p.uc ∧
    p.uc ^ 2 < (p.du - p.dc) ^ 2 + 2 * b.τ1 * b.m1 * area b p.dc p.steps)

/-- The pieces cover the reactances from `x` to `b.X2`, and each one passes. -/
def piecesOk (b : Box) (T : ℚ) : ℚ → List Piece → Bool
  | x, [] => decide (b.X2 ≤ x)
  | x, p :: l => decide (p.Xa = x ∧ p.Xa ≤ p.Xb) && pieceOk b T p && piecesOk b T p.Xb l

def boxOk (b : Box) (T : ℚ) : Bool :=
  decide (0 < T ∧ 0 < b.P1 ∧ 0 < b.X1 ∧ 0 ≤ b.k1 ∧ b.k2 ≤ 1 ∧ 0 < b.I1 ∧
    0 < b.m1 ∧ 0 < b.τ1)

def check (b : Box) (T : ℚ) : List Piece → Bool
  | [] => false
  | p :: l => boxOk b T && piecesOk b T b.X1 (p :: l)

/-- The plant value `(R, X, Imax, τ, mp, Pset)` lies in the box. -/
structure Box.Contains (b : Box) (R X Imax τ mp Pset : ℝ) : Prop where
  hP : (b.P1 : ℝ) ≤ Pset ∧ Pset ≤ b.P2
  hX : (b.X1 : ℝ) ≤ X ∧ X ≤ b.X2
  hR : (b.k1 : ℝ) * X ≤ R ∧ R ≤ b.k2 * X
  hI : (b.I1 : ℝ) ≤ Imax ∧ Imax ≤ b.I2
  hm : (b.m1 : ℝ) ≤ mp ∧ mp ≤ b.m2
  hτ : (b.τ1 : ℝ) ≤ τ ∧ τ ≤ b.τ2

/-! ## The rational bounds are bounds -/

lemma sinLo_le {y : ℚ} (hy : 0 ≤ y) : ((sinLo y : ℚ) : ℝ) ≤ Real.sin y := by
  have := SinBounds.sin_ge_p7 (x := (y : ℝ)) (by exact_mod_cast hy)
  simpa [sinLo] using this

lemma cosLo_le {y : ℚ} (hy : 0 ≤ y) : ((cosLo y : ℚ) : ℝ) ≤ Real.cos y := by
  have := SinBounds.cos_ge_c6 (x := (y : ℝ)) (by exact_mod_cast hy)
  simpa [cosLo] using this

lemma le_cosHi {y : ℚ} (hy : 0 ≤ y) : Real.cos y ≤ ((cosHi y : ℚ) : ℝ) := by
  have := SinBounds.cos_le_c8 (x := (y : ℝ)) (by exact_mod_cast hy)
  simpa [cosHi] using this

lemma hasDerivAt_exp_neg (t : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
  simpa using (hasDerivAt_id t).neg.exp

lemma exp_neg_le {y : ℝ} (hy : 0 ≤ y) : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have h := le_of_no_growth (f := fun s : ℝ => Real.exp (-s) - (1 - s + s ^ 2 / 2))
    (f' := fun s => -Real.exp (-s) - (-1 + s)) (a := 0) (b := y) (c := 0) (by fun_prop)
    (fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + t) t := by
        convert ((hasDerivAt_id t).const_sub 1).add ((hasDerivAt_pow 2 t).div_const 2) using 1
        ring
      exact (hasDerivAt_exp_neg t).sub h1)
    (by simp) (fun t _ _ => by dsimp only; linarith [Real.add_one_le_exp (-t)]) y ⟨hy, le_rfl⟩
  simp only at h
  linarith

lemma le_exp_neg {y : ℝ} (hy : 0 ≤ y) : 1 - y + y ^ 2 / 2 - y ^ 3 / 6 ≤ Real.exp (-y) := by
  have h := le_of_no_growth (f := fun s : ℝ => (1 - s + s ^ 2 / 2 - s ^ 3 / 6) - Real.exp (-s))
    (f' := fun s => (-1 + s - s ^ 2 / 2) - -Real.exp (-s)) (a := 0) (b := y) (c := 0) (by fun_prop)
    (fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2 - s ^ 3 / 6) (-1 + t - t ^ 2 / 2) t := by
        convert (((hasDerivAt_id t).const_sub 1).add ((hasDerivAt_pow 2 t).div_const 2)).sub
          ((hasDerivAt_pow 3 t).div_const 6) using 1
        ring
      exact h1.sub (hasDerivAt_exp_neg t))
    (by simp) (fun t ht _ => by dsimp only; linarith [exp_neg_le ht.1.le]) y ⟨hy, le_rfl⟩
  simp only at h
  linarith

lemma exp_neg_sixteen (x : ℝ) : Real.exp (-x) = Real.exp (-(x / 16)) ^ 16 := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

lemma expLo_le {x : ℚ} (hx : 0 ≤ x) : ((expLo x : ℚ) : ℝ) ≤ Real.exp (-x) := by
  unfold expLo
  split_ifs with hx2
  · have h0 : (0 : ℝ) ≤ (x : ℝ) / 16 := by
      have : (0 : ℝ) ≤ x := by exact_mod_cast hx
      positivity
    have h1 : (x : ℝ) / 16 ≤ 1 := by
      have : (x : ℝ) ≤ 16 := by exact_mod_cast hx2
      linarith
    rw [exp_neg_sixteen]
    push_cast
    refine pow_le_pow_left₀ ?_ (le_exp_neg h0) 16
    have h3 : ((x : ℝ) / 16) ^ 3 ≤ ((x : ℝ) / 16) ^ 2 := pow_le_pow_of_le_one h0 h1 (by norm_num)
    nlinarith [sq_nonneg ((x : ℝ) / 16)]
  · simpa using (Real.exp_pos _).le

lemma le_expHi {x : ℚ} (hx : 0 ≤ x) : Real.exp (-x) ≤ ((expHi x : ℚ) : ℝ) := by
  unfold expHi
  split_ifs with hx2
  · have h0 : (0 : ℝ) ≤ (x : ℝ) / 16 := by
      have : (0 : ℝ) ≤ x := by exact_mod_cast hx
      positivity
    rw [exp_neg_sixteen]
    push_cast
    exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_le h0) 16
  · have h1 : (16 : ℝ) ≤ x := by exact_mod_cast (not_le.mp hx2).le
    have h2 : Real.exp (-x) ≤ Real.exp (-(16 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    refine h2.trans ?_
    rw [exp_neg_sixteen]
    push_cast
    refine pow_le_pow_left₀ (Real.exp_pos _).le ((exp_neg_le (by norm_num)).trans (by norm_num)) 16

lemma cast_le_three_halves {g : ℚ} (h : g ≤ 3 / 2) : (g : ℝ) ≤ 3 / 2 := by
  have := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at this
  exact this

lemma one_sub_cos_pos {y : ℝ} (hy : 0 < y) (hy2 : y ≤ 3 / 2) : 0 < 1 - Real.cos y := by
  have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_gt_three]) hy
  rw [Real.cos_zero] at this
  linarith

/-- Values of one piece at one plant value in it. -/
structure InPiece (b : Box) (p : Piece) (R X Imax Pset : ℝ) : Prop where
  Xa_pos : (0 : ℝ) < p.Xa
  X1 : (p.Xa : ℝ) ≤ X
  X2 : X ≤ p.Xb
  k1 : (0 : ℝ) ≤ b.k1
  R1 : (b.k1 : ℝ) * p.Xa ≤ R
  R2 : R ≤ b.k2 * p.Xb
  RX : R ≤ X
  I1_pos : (0 : ℝ) < b.I1
  I1 : (b.I1 : ℝ) ≤ Imax
  P2_pos : (0 : ℝ) < b.P2
  P2 : Pset ≤ b.P2

section Sound

variable {b : Box} {p : Piece} {R X Imax Pset : ℝ}

lemma idleLow_le (h : InPiece b p R X Imax Pset) {g : ℚ} (hg : 0 ≤ g) :
    ((idleLow b p g : ℚ) : ℝ) ≤ (p.Xb * Real.sin g + b.k1 * p.Xa * (1 - Real.cos g)) /
      ((b.k2 * p.Xb) ^ 2 + (p.Xb : ℝ) ^ 2) := by
  have hXb : (0 : ℝ) < p.Xb := h.Xa_pos.trans_le (h.X1.trans h.X2)
  have h1 := mul_le_mul_of_nonneg_left (sinLo_le hg) hXb.le
  have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_left (le_cosHi hg) 1)
    (mul_nonneg h.k1 h.Xa_pos.le)
  have h3 : ((idleLow b p g : ℚ) : ℝ) = (p.Xb * (sinLo g : ℚ) + b.k1 * p.Xa * (1 - (cosHi g : ℚ))) /
      ((b.k2 * p.Xb) ^ 2 + (p.Xb : ℝ) ^ 2) := by simp [idleLow]
  rw [h3]
  exact div_le_div_of_nonneg_right (add_le_add h1 h2) (by positivity)

lemma actsLow_le (h : InPiece b p R X Imax Pset) {g : ℚ} (q : ℚ) (hg : 0 < g) (hg2 : g ≤ 3 / 2) :
    ((actsLow b p g q : ℚ) : ℝ) ≤ (b.I1 : ℝ) ^ 2 *
      (b.k1 * p.Xa - q / 2 + p.Xa / 2 * (Real.sin g / (1 - Real.cos g))) := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hg2' : (g : ℝ) ≤ 3 / 2 := cast_le_three_halves hg2
  have h1 := one_sub_cos_pos hg' hg2'
  have h2 := cosLo_le hg.le
  have h3 : 0 ≤ Real.sin g :=
    Real.sin_nonneg_of_nonneg_of_le_pi hg'.le (by linarith [Real.pi_gt_three])
  have h4 : ((sinLo g : ℚ) : ℝ) / (1 - (cosLo g : ℚ)) ≤ Real.sin g / (1 - Real.cos g) :=
    div_le_div₀ h3 (sinLo_le hg.le) h1 (by linarith)
  have h5 : ((actsLow b p g q : ℚ) : ℝ) = (b.I1 : ℝ) ^ 2 *
      (b.k1 * p.Xa - q / 2 + p.Xa / 2 * ((sinLo g : ℚ) / (1 - (cosLo g : ℚ)))) := by simp [actsLow]
  rw [h5]
  have h6 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ p.Xa / 2 by linarith [h.Xa_pos])
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma resOk_sound {g q : ℚ} (hg : 0 ≤ g) (h : resOk b p g q = true) :
    (0 : ℝ) ≤ q ∧ drop2 1 g / (b.I1 : ℝ) ^ 2 - (p.Xa : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by
  simp only [resOk, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨by exact_mod_cast h.1, ?_⟩
  have h1 : (2 * (1 - (cosLo g : ℚ)) / (b.I1 : ℝ) ^ 2 - (p.Xa : ℝ) ^ 2) ≤ (q : ℝ) ^ 2 := by
    exact_mod_cast h.2
  rw [Limiter.drop2_one]
  have h2 := cosLo_le hg
  have h3 := div_le_div_of_nonneg_right
    (show 2 * (1 - Real.cos g) ≤ 2 * (1 - ((cosLo g : ℚ) : ℝ)) by linarith) (sq_nonneg (b.I1 : ℝ))
  linarith

lemma steps_sound (L : Limiter R X Imax) (h : InPiece b p R X Imax Pset) (hdu : p.du ≤ 3 / 2) :
    ∀ (l : List Step) (g : ℚ), 0 < g → stepsOk b p g l = true →
      g ≤ p.du ∧ 0 ≤ area b g l ∧
      ((area b g l : ℚ) : ℝ) ≤ ∫ x in (g : ℝ)..p.du, (L.power 1 x - Pset) := by
  intro l
  induction l with
  | nil =>
    intro g _ hok
    simp only [stepsOk, decide_eq_true_eq] at hok
    subst hok
    simp [area]
  | cons s l ih =>
    intro g hg hok
    simp only [stepsOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hok
    have hsg : 0 < s.g := hg.trans h1
    obtain ⟨i1, i2, i3⟩ := ih s.g hsg h6
    have hsg2 : s.g ≤ 3 / 2 := i1.trans hdu
    have hpi := Real.pi_gt_three
    have hX : 0 < X := h.Xa_pos.trans_le h.X1
    have hR0 : (0 : ℝ) ≤ b.k1 * p.Xa := mul_nonneg h.k1 h.Xa_pos.le
    have hfc : Continuous fun x => L.power 1 x - Pset :=
      (L.power_continuous hX).sub continuous_const
    have h2' : (b.P2 : ℝ) ≤ s.low := by exact_mod_cast h2
    have h1' : (g : ℝ) < s.g := by exact_mod_cast h1
    have hsg2' : (s.g : ℝ) ≤ 3 / 2 := cast_le_three_halves hsg2
    have hg' : (0 : ℝ) < g := by exact_mod_cast hg
    obtain ⟨hq0, hq2⟩ := resOk_sound hsg.le h5
    have h3' : ((s.low : ℚ) : ℝ) ≤ (idleLow b p g : ℚ) := by exact_mod_cast h3
    have h4' : ((s.low : ℚ) : ℝ) ≤ (actsLow b p s.g s.q : ℚ) := by exact_mod_cast h4
    have hacts := h4'.trans (actsLow_le h s.q hsg hsg2)
    have hB : 0 ≤ (b.k1 : ℝ) * p.Xa - s.q / 2 +
        p.Xa / 2 * (Real.sin s.g / (1 - Real.cos s.g)) := by
      by_contra hneg
      push_neg at hneg
      have := mul_neg_of_pos_of_neg (pow_pos h.I1_pos 2) hneg
      linarith [h.P2_pos]
    have hlow : ∀ x ∈ Icc (g : ℝ) s.g, ((s.low : ℚ) : ℝ) ≤ L.power 1 x := by
      intro x hx
      rcases le_or_lt (drop2 1 x) (Imax ^ 2 * (R ^ 2 + X ^ 2)) with hi | hi
      · exact (h3'.trans (idleLow_le h hg.le)).trans
          (L.le_power_of_idle hR0 h.R1 h.R2 hX h.X2 h.RX hg'.le hx.1 (by linarith [hx.2]) hi)
      · exact hacts.trans (L.le_power_of_acts hR0 h.R1 h.Xa_pos h.X1 h.I1_pos h.I1 hq0 hq2
          (hg'.trans_le hx.1) hx.2 (by linarith) hi hB)
    have hint : ((s.low : ℝ) - b.P2) * (s.g - g) ≤ ∫ x in (g : ℝ)..s.g, (L.power 1 x - Pset) := by
      have h7 : ∫ _ in (g : ℝ)..s.g, ((s.low : ℝ) - b.P2) ≤
          ∫ x in (g : ℝ)..s.g, (L.power 1 x - Pset) :=
        intervalIntegral.integral_mono_on h1'.le (continuous_const.intervalIntegrable _ _)
          (hfc.intervalIntegrable _ _) (fun x hx => by linarith [hlow x hx, h.P2])
      rw [intervalIntegral.integral_const, smul_eq_mul] at h7
      linarith
    refine ⟨h1.le.trans i1, add_nonneg (mul_nonneg (by linarith) (by linarith)) i2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hfc.intervalIntegrable (μ := MeasureTheory.volume) g s.g) (hfc.intervalIntegrable s.g p.du)]
    have h8 : ((area b g (s :: l) : ℚ) : ℝ) =
        ((s.low : ℝ) - b.P2) * (s.g - g) + (area b s.g l : ℚ) := by simp [area]
    rw [h8]
    exact add_le_add hint i3

lemma piece_sound (L : Limiter R X Imax) {T : ℚ} {τ mp : ℝ} (hb : boxOk b T = true)
    (hc : b.Contains R X Imax τ mp Pset) (hp : pieceOk b T p = true)
    (hXa : 0 < p.Xa) (hX1 : (p.Xa : ℝ) ≤ X) (hX2 : X ≤ p.Xb) :
    L.Survives τ mp Pset b.sag T := by
  simp only [boxOk, decide_eq_true_eq] at hb
  obtain ⟨b1, b3, b4, b5, b6, b7, b8, b9⟩ := hb
  simp only [pieceOk, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨hsteps, hres⟩, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩ := hp
  have hXa' : (0 : ℝ) < p.Xa := by exact_mod_cast hXa
  have hX : 0 < X := hXa'.trans_le hX1
  have hXb : (0 : ℝ) < p.Xb := hX.trans_le hX2
  have b1' : (0 : ℝ) < T := by exact_mod_cast b1
  have b3' : (0 : ℝ) < b.P1 := by exact_mod_cast b3
  have b5' : (0 : ℝ) ≤ b.k1 := by exact_mod_cast b5
  have b6' : (b.k2 : ℝ) ≤ 1 := by exact_mod_cast b6
  have b7' : (0 : ℝ) < b.I1 := by exact_mod_cast b7
  have b8' : (0 : ℝ) < b.m1 := by exact_mod_cast b8
  have b9' : (0 : ℝ) < b.τ1 := by exact_mod_cast b9
  have hPs : 0 < Pset := b3'.trans_le hc.hP.1
  have hP2 : (0 : ℝ) < b.P2 := hPs.trans_le hc.hP.2
  have hmp : 0 < mp := b8'.trans_le hc.hm.1
  have hτ : 0 < τ := b9'.trans_le hc.hτ.1
  have hk2 : (0 : ℝ) ≤ b.k2 := by
    have := (mul_nonneg b5' hX.le).trans (hc.hR.1.trans hc.hR.2)
    exact nonneg_of_mul_nonneg_left this hX
  have hin : InPiece b p R X Imax Pset :=
    { Xa_pos := hXa', X1 := hX1, X2 := hX2, k1 := b5'
      R1 := (mul_le_mul_of_nonneg_left hX1 b5').trans hc.hR.1
      R2 := hc.hR.2.trans (mul_le_mul_of_nonneg_left hX2 hk2)
      RX := hc.hR.2.trans (mul_le_of_le_one_left hX.le b6')
      I1_pos := b7', I1 := hc.hI.1, P2_pos := hP2, P2 := hc.hP.2 }
  have hdc0 : 0 < p.dc := p1.trans_le p2
  have hdu0 : 0 < p.du := hdc0.trans p3
  obtain ⟨_, a1, a2⟩ := steps_sound L hin p4 p.steps p.dc hdc0 hsteps
  obtain ⟨hq0, hq2⟩ := resOk_sound hdu0.le hres
  have a1' : (0 : ℝ) ≤ (area b p.dc p.steps : ℚ) := by exact_mod_cast a1
  -- the exponential
  have hτ2' : (0 : ℝ) < b.τ2 := b9'.trans_le (hc.hτ.1.trans hc.hτ.2)
  have hτ2 : (0 : ℚ) < b.τ2 := by exact_mod_cast hτ2'
  have e1 : ((expLo (T / b.τ1) : ℚ) : ℝ) ≤ Real.exp (-T / τ) := by
    refine (expLo_le (by positivity)).trans ?_
    apply Real.exp_le_exp.mpr
    push_cast
    rw [neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left b1'.le b9' hc.hτ.1)
  have e2 : Real.exp (-T / τ) ≤ ((expHi (T / b.τ2) : ℚ) : ℝ) := by
    refine le_trans ?_ (le_expHi (by positivity))
    apply Real.exp_le_exp.mpr
    push_cast
    rw [neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left b1'.le hτ hc.hτ.2)
  have e3 : Real.exp (-T / τ) ≤ 1 := by
    rw [Real.exp_le_one_iff]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le
  have hmP : mp * Pset ≤ b.m2 * b.P2 := mul_le_mul hc.hm.2 hc.hP.2 hPs.le (hmp.le.trans hc.hm.2)
  have hmP0 : 0 < mp * Pset := by positivity
  have p5' : (b.P2 : ℝ) ≤ (idleLow b p p.d0 : ℚ) := by exact_mod_cast p5
  have p6' : (b.P2 : ℝ) ≤ (actsLow b p p.du p.q : ℚ) := by exact_mod_cast p6
  have p9' : (b.sag : ℝ) ≤ (cosLo p.du : ℚ) := by exact_mod_cast p9
  have p11' : (p.d0 : ℝ) + b.m2 * b.P2 * (T - b.τ1 * (1 - (expHi (T / b.τ2) : ℚ))) ≤ p.dc := by
    exact_mod_cast p11
  have p12' : (b.τ2 : ℝ) * (b.m2 * b.P2) * (1 - (expLo (T / b.τ1) : ℚ)) ≤ p.uc := by
    exact_mod_cast p12
  have p13' : (p.uc : ℝ) ^ 2 < (p.du - p.dc) ^ 2 +
      2 * b.τ1 * b.m1 * (area b p.dc p.steps : ℚ) := by exact_mod_cast p13
  refine L.survives_of_bounds (Ra := b.k1 * p.Xa) (Rb := b.k2 * p.Xb) (Xa := p.Xa) (Xb := p.Xb)
    (I1 := b.I1) (I2 := b.I2) (P1 := b.P1) (P2 := b.P2) (d0 := p.d0) (du := p.du) (q := p.q)
    (dc := p.dc) (uc := p.uc) (area := (area b p.dc p.steps : ℚ)) hτ hmp
    (mul_nonneg b5' hXa'.le) hin.R1 hin.R2 hXa' hX1 hX2 hin.RX b7' hc.hI.1 hc.hI.2 b3' hc.hP.1 hc.hP.2
    (by exact_mod_cast p1) (by exact_mod_cast p2) (by exact_mod_cast p3) (cast_le_three_halves p4)
    (p5'.trans (idleLow_le hin p1.le)) hq0 hq2 (p6'.trans (actsLow_le hin p.q hdu0 p4))
    (by exact_mod_cast p7) (by exact_mod_cast p8) (p9'.trans (cosLo_le hdu0.le))
    (by exact_mod_cast p10) ?_ ?_ a2 ?_
  · -- angle at clearing
    have h1 : 0 ≤ (T : ℝ) - τ * (1 - Real.exp (-T / τ)) := by
      simpa using lag_mono hτ le_rfl b1'.le
    have h2 : (T : ℝ) - τ * (1 - Real.exp (-T / τ)) ≤
        T - b.τ1 * (1 - (expHi (T / b.τ2) : ℚ)) := by
      have h3 : (b.τ1 : ℝ) * (1 - (expHi (T / b.τ2) : ℚ)) ≤ b.τ1 * (1 - Real.exp (-T / τ)) :=
        mul_le_mul_of_nonneg_left (by linarith) b9'.le
      have h4 := mul_le_mul_of_nonneg_right hc.hτ.1 (sub_nonneg.mpr e3)
      linarith
    have h5 := mul_le_mul hmP h2 h1 (hmP0.le.trans hmP)
    linarith
  · -- rate at clearing
    refine le_trans ?_ p12'
    exact mul_le_mul (mul_le_mul hc.hτ.2 hmP hmP0.le hτ2'.le) (by linarith) (by linarith)
      (mul_nonneg hτ2'.le (hmP0.le.trans hmP))
  · -- criterion
    refine p13'.trans_le ?_
    have h1 : 2 * (b.τ1 : ℝ) * b.m1 ≤ 2 * τ * mp :=
      mul_le_mul (by linarith [hc.hτ.1]) hc.hm.1 b8'.le (by positivity)
    linarith [mul_le_mul_of_nonneg_right h1 a1']

lemma pieces_sound (L : Limiter R X Imax) {T : ℚ} {τ mp : ℝ} (hb : boxOk b T = true)
    (hc : b.Contains R X Imax τ mp Pset) :
    ∀ (l : List Piece) (x : ℚ), l ≠ [] → 0 < x → (x : ℝ) ≤ X → piecesOk b T x l = true →
      L.Survives τ mp Pset b.sag T := by
  intro l
  induction l with
  | nil => exact fun _ h => absurd rfl h
  | cons p l ih =>
    intro x _ hx hxX hok
    simp only [piecesOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨h1, h5⟩, h2⟩, h3⟩ := hok
    subst h1
    rcases le_or_lt X p.Xb with h4 | h4
    · exact piece_sound L hb hc h2 hx hxX h4
    · cases l with
      | nil =>
        simp only [piecesOk, decide_eq_true_eq] at h3
        have h6 : (b.X2 : ℝ) ≤ p.Xb := by exact_mod_cast h3
        linarith [hc.hX.2]
      | cons p' l' => exact ih p.Xb (by simp) (hx.trans_le h5) h4.le h3

end Sound

/-- **Soundness of the check.** If `check b T pieces` returns `true`, every fault of at most `T`
seconds that leaves at most `b.sag` of the voltage is survived, for every plant value in the box and
every current limiter. -/
theorem survives_of_check {b : Box} {T : ℚ} {pieces : List Piece} (h : check b T pieces = true)
    {R X Imax τ mp Pset : ℝ} (hc : b.Contains R X Imax τ mp Pset) (L : Limiter R X Imax) :
    L.Survives τ mp Pset b.sag T := by
  cases pieces with
  | nil => simp [check] at h
  | cons p l =>
    simp only [check, Bool.and_eq_true] at h
    have hX1 : 0 < b.X1 := by
      have := h.1
      simp only [boxOk, decide_eq_true_eq] at this
      exact this.2.2.1
    exact pieces_sound L h.1 hc (p :: l) b.X1 (by simp) hX1 hc.hX.1 h.2

/-! ## From datasheet values to `τ` and `mp` -/

/-- Time constant of a power filter with corner frequency `f` in Hz. -/
lemma filter_bounds {f τ1 τ2 : ℝ} (hf : 0 < f) (h1 : τ1 * (2 * 3.141593 * f) ≤ 1)
    (h2 : 1 ≤ τ2 * (2 * 3.141592 * f)) (h3 : 0 < τ1) (h4 : 0 < τ2) :
    τ1 ≤ 1 / (2 * Real.pi * f) ∧ 1 / (2 * Real.pi * f) ≤ τ2 := by
  have hp : 0 < 2 * Real.pi * f := by positivity
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  have h5 : 2 * Real.pi * f ≤ 2 * 3.141593 * f :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d6]) hf.le
  have h6 : 2 * 3.141592 * f ≤ 2 * Real.pi * f :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_d6]) hf.le
  exact ⟨(mul_le_mul_of_nonneg_left h5 h3.le).trans h1, h2.trans (mul_le_mul_of_nonneg_left h6 h4.le)⟩

/-- Droop gain in rad/s per unit of power, for a per-unit frequency droop `d` at `f` Hz. -/
lemma droop_bounds {d f m1 m2 : ℝ} (hd : 0 < d) (hf : 0 < f) (h1 : m1 ≤ d * (2 * 3.141592 * f))
    (h2 : d * (2 * 3.141593 * f) ≤ m2) :
    m1 ≤ d * (2 * Real.pi * f) ∧ d * (2 * Real.pi * f) ≤ m2 := by
  have h5 : 2 * Real.pi * f ≤ 2 * 3.141593 * f :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d6]) hf.le
  have h6 : 2 * 3.141592 * f ≤ 2 * Real.pi * f :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_d6]) hf.le
  exact ⟨h1.trans (mul_le_mul_of_nonneg_left h6 hd.le), (mul_le_mul_of_nonneg_left h5 hd.le).trans h2⟩

end DroopMicrogrid.ClearingTime

#print axioms DroopMicrogrid.ClearingTime.survives_of_check
