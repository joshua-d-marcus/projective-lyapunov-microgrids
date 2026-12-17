import NMinus1ContingencyCert

/-! An exact projective witness for the four-mode first-order N-1 benchmark.
The model assumes instantaneous redispatch, as in `NMinus1ContingencyCert`.
This is a certificate comparison, not a claim about physical clearing times. -/

namespace DroopMicrogrid.NMinus1ProjectiveFamily

open DroopMicrogrid.NMinus1ContingencyCert
open Filter Topology DroopMicrogrid.TrajectoryStability

noncomputable def a : ℝ := 160 / 231
noncomputable def c : ℝ := 17787 / 32000
noncomputable def L (x : ℝ) : ℝ := 1 - a * x
noncomputable def V (x y : ℝ) : ℝ := (x ^ 2 + y ^ 2) / L x
def InDisk (x y : ℝ) : Prop :=
  (x + (77/400 : ℝ)) ^ 2 + y ^ 2 ≤ (77/100 : ℝ) ^ 2

private lemma disk_x (x y : ℝ) (h : InDisk x y) :
    -(77/80 : ℝ) ≤ x ∧ x ≤ 231/400 := by
  unfold InDisk at h
  have hsq : |x + (77/400 : ℝ)| ≤ 77/100 := by
    by_contra! hn
    have hh := mul_pos (sub_pos.mpr hn) (show 0 < |x + (77/400 : ℝ)| + 77/100 by positivity)
    rw [show (|x + (77/400 : ℝ)| - 77/100) * (|x + (77/400 : ℝ)| + 77/100) =
      (x + 77/400)^2 - (77/100)^2 by rw [← sq_abs (x + (77/400 : ℝ))]; ring] at hh
    nlinarith [sq_nonneg y]
  have hb := abs_le.mp hsq
  constructor <;> linarith

private lemma disk_y (x y : ℝ) (h : InDisk x y) : |y| ≤ (77/100 : ℝ) := by
  unfold InDisk at h
  by_contra! hn
  have hh := mul_pos (sub_pos.mpr hn) (show 0 < |y| + (77/100 : ℝ) by positivity)
  rw [show (|y| - (77/100 : ℝ)) * (|y| + 77/100) = y^2 - (77/100)^2 by rw [← sq_abs y]; ring] at hh
  nlinarith [sq_nonneg (x + (77/400 : ℝ))]

theorem disk_safe (x y : ℝ) (h : InDisk x y) : inSafeN1 x y := by
  have hx := disk_x x y h
  have hy := abs_le.mp (disk_y x y h)
  have ht : |x + (77/400 : ℝ) - y| ≤ 109/100 := by
    unfold InDisk at h
    by_contra! hn
    have hh := mul_pos (sub_pos.mpr hn)
      (show 0 < |x + (77/400 : ℝ) - y| + 109/100 by positivity)
    rw [show (|x + (77/400 : ℝ) - y| - 109/100) * (|x + (77/400 : ℝ) - y| + 109/100) =
      (x + 77/400 - y)^2 - (109/100)^2 by rw [← sq_abs (x + (77/400 : ℝ) - y)]; ring] at hh
    nlinarith [sq_nonneg (x + (77/400 : ℝ) + y)]
  have hab := abs_le.mp ht
  unfold inSafeN1
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    linarith [hx.1, hx.2, hy.1, hy.2, hab.1, hab.2]

theorem disk_sublevel (x y : ℝ) : InDisk x y ↔ 0 < L x ∧ V x y ≤ c := by
  constructor
  · intro h
    have hx := (disk_x x y h).2
    have hL : 0 < L x := by unfold L a; linarith
    refine ⟨hL, ?_⟩
    unfold V
    rw [div_le_iff₀ hL]
    unfold InDisk at h
    unfold c L a
    nlinarith only [h]
  · rintro ⟨hL, h⟩
    unfold V at h
    have hh := (div_le_iff₀ hL).mp h
    unfold c L a at hh
    unfold InDisk
    nlinarith only [hh]

/-- Difference of the lossy edge flow at its scheduled equilibrium. -/
noncomputable def edge (s d : ℝ) : ℝ :=
  Real.sin d - Real.sin s + (2/5 : ℝ) * (Real.cos s - Real.cos d)

private lemma sinc_bounds (q : ℝ) (hq : |q| ≤ 17/20) :
    ∃ k : ℝ, (1 - (17/20 : ℝ)^2 / 6) ≤ k ∧ k ≤ 1 ∧ Real.sin q = q*k := by
  have go : ∀ u : ℝ, 0 < u → u ≤ 17/20 →
      ∃ k : ℝ, (1 - (17/20 : ℝ)^2/6) ≤ k ∧ k ≤ 1 ∧ Real.sin u = u*k := by
    intro u hup hu
    refine ⟨Real.sin u / u, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hup]
      have hpow : u^3 ≤ (17/20 : ℝ)^2*u := by
        have hh := mul_nonneg (le_of_lt hup) (mul_nonneg (sub_nonneg.mpr hu)
          (show 0 ≤ (17/20 : ℝ)+u by positivity))
        nlinarith only [hh]
      nlinarith only [hpow, DroopMicrogrid.SinBounds.sin_ge_p3 (le_of_lt hup)]
    · rw [div_le_iff₀ hup]
      simpa using DroopMicrogrid.SinBounds.sin_le_self_of_nonneg (le_of_lt hup)
    · field_simp
  rcases lt_trichotomy q 0 with hn | he | hp
  · obtain ⟨k, hlo, hhi, hk⟩ := go (-q) (neg_pos.mpr hn) (by rwa [abs_of_neg hn] at hq)
    refine ⟨k, hlo, hhi, ?_⟩
    rw [Real.sin_neg] at hk
    linarith only [hk]
  · subst q
    exact ⟨1, by norm_num, le_rfl, by simp⟩
  · exact go q hp (by rwa [abs_of_pos hp] at hq)

private lemma center_bounds (u : ℝ) (hu : -(1/2 : ℝ) ≤ u) (hu' : u ≤ 17/20) :
    (1-(17/20 : ℝ)^2/2-1/5) ≤ Real.cos u + (2/5 : ℝ)*Real.sin u ∧
      Real.cos u + (2/5 : ℝ)*Real.sin u ≤ 11/10 := by
  have hab : |u| ≤ (17/20 : ℝ) := abs_le.mpr ⟨by linarith, hu'⟩
  have hc := DroopMicrogrid.SinBounds.cos_ge_c2 (abs_nonneg u)
  rw [Real.cos_abs, sq_abs] at hc
  have hu2 : u^2 ≤ (17/20 : ℝ)^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ (17/20 : ℝ)+|u| by positivity)
    nlinarith only [hh, sq_abs u]
  have hs : -(1/2 : ℝ) ≤ Real.sin u := by
    rcases le_or_gt 0 u with h | h
    · have hn := Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_gt_three])
      linarith
    · have hh := DroopMicrogrid.SinBounds.sin_le_self_of_nonneg (by linarith : 0 ≤ -u)
      rw [Real.sin_neg] at hh
      linarith
  refine ⟨by linarith only [hu2, hc, hs], ?_⟩
  by_contra! hb
  have hh := mul_pos (sub_pos.mpr hb)
    (show 0 < Real.cos u+(2/5 : ℝ)*Real.sin u+11/10 by linarith)
  nlinarith only [hh, Real.sin_sq_add_cos_sq u, sq_nonneg ((2/5 : ℝ)*Real.cos u-Real.sin u)]

/-- Exact secant enclosure on the safe angle range, including the zero increment. -/
theorem edge_sector {s d : ℝ} (hs : 1/5 ≤ s) (hs' : s ≤ 1/2) (hd : |d| ≤ 6/5) :
    ∃ k : ℝ, (3/8 : ℝ) ≤ k ∧ k ≤ 11/10 ∧ edge s d = k * (d-s) := by
  let u := (d+s)/2
  let q := (d-s)/2
  have hd' := abs_le.mp hd
  have hu : -(1/2 : ℝ) ≤ u := by dsimp [u]; linarith
  have hu' : u ≤ 17/20 := by dsimp [u]; linarith
  have hq : |q| ≤ 17/20 := abs_le.mpr (by dsimp [q]; constructor <;> linarith)
  obtain ⟨k, hk, hk', hsin⟩ := sinc_bounds q hq
  obtain ⟨hh, hh'⟩ := center_bounds u hu hu'
  let v := Real.cos u + (2/5 : ℝ)*Real.sin u
  have hv0 : 0 ≤ v := by dsimp [v]; linarith only [hh]
  have hk0 : 0 ≤ k := by linarith only [hk]
  refine ⟨k*v, ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right hk hv0
    have h2 := mul_le_mul_of_nonneg_left hh
      (by norm_num : 0 ≤ (1 - (17/20 : ℝ)^2/6))
    dsimp [v] at h1 ⊢
    linarith only [h1,h2]
  · exact le_trans (mul_le_mul_of_nonneg_right hk' hv0) (by simpa [v] using hh')
  have ed : d = u+q := by dsimp [u,q]; ring
  have es : s = u-q := by dsimp [u,q]; ring
  have hdiff : edge s d = 2 * Real.sin q * v := by
    calc
      edge s d = edge (u-q) (u+q) := congrArg₂ edge es ed
      _ = _ := by unfold edge v; rw [Real.sin_sub, Real.sin_add, Real.cos_sub, Real.cos_add]; ring
  rw [hdiff, hsin]
  dsimp [q]
  ring


noncomputable def energy (A B C u v : ℝ) : ℝ :=
  A*u^2 + B*v^2 + C*(u-v)^2

private lemma three_edges (m : ContingencyMode) (k1 k2 k3 u v : ℝ)
    (h1 : (3/8 : ℝ) ≤ k1) (h2 : (3/8 : ℝ) ≤ k2) (h3 : (3/8 : ℝ) ≤ k3) :
    (9/64 : ℝ)*(u^2+v^2) ≤ energy ((modeCoeffs m).1*k1)
      ((modeCoeffs m).2.1*k2) ((modeCoeffs m).2.2*k3) u v := by
  have h1' := mul_le_mul_of_nonneg_right h1 (sq_nonneg u)
  have h2' := mul_le_mul_of_nonneg_right h2 (sq_nonneg v)
  have h3' := mul_le_mul_of_nonneg_right h3 (sq_nonneg (u-v))
  have hup : (3/8 : ℝ) * (u^2+v^2) ≤ u^2+(u-v)^2 := by
    nlinarith only [sq_nonneg (8*u-5*v), sq_nonneg u]
  have hvp : (3/8 : ℝ) * (u^2+v^2) ≤ v^2+(u-v)^2 := by
    nlinarith only [sq_nonneg (8*v-5*u), sq_nonneg v]
  cases m <;> simp [modeCoeffs, energy] <;>
    nlinarith only [h1',h2',h3',hup,hvp,sq_nonneg u,sq_nonneg v,sq_nonneg (u-v)]

noncomputable def F1 (m : ContingencyMode) (x y : ℝ) : ℝ :=
  f1_mode (modeCoeffs m).1 (modeCoeffs m).2.2 x y
noncomputable def F2 (m : ContingencyMode) (x y : ℝ) : ℝ :=
  f2_mode (modeCoeffs m).2.1 (modeCoeffs m).2.2 x y

private lemma fields_sector (m : ContingencyMode) (x y : ℝ) (h : inSafeN1 x y) :
    ∃ A B C : ℝ, A+C ≤ 11/5 ∧
      (∀ u v : ℝ, (9/64 : ℝ) * (u^2+v^2) ≤ energy A B C u v) ∧
      F1 m x y = -(A*x+C*(x-y)) ∧ F2 m x y = -(B*y-C*(x-y)) := by
  obtain ⟨k1, h1, h1', e1⟩ := edge_sector (s:=1/2) (by norm_num) (by norm_num) h.1
  obtain ⟨k2, h2, h2', e2⟩ := edge_sector (s:=1/5) (by norm_num) (by norm_num) h.2.1
  obtain ⟨k3, h3, h3', e3⟩ := edge_sector (s:=3/10) (by norm_num) (by norm_num) h.2.2
  simp only [add_sub_cancel_left] at e1 e2 e3
  refine ⟨(modeCoeffs m).1*k1, (modeCoeffs m).2.1*k2, (modeCoeffs m).2.2*k3,
    ?_, fun u v => three_edges m k1 k2 k3 u v h1 h2 h3, ?_, ?_⟩
  · cases m <;> simp [modeCoeffs] <;> linarith only [h1',h3']
  · unfold F1 f1_mode
    change -((modeCoeffs m).1 * edge (1/2) (1/2+x) +
      (modeCoeffs m).2.2 * edge (3/10) (3/10+(x-y))) = _
    rw [e1,e3]; ring
  · unfold F2 f2_mode
    change -((modeCoeffs m).2.1 * edge (1/5) (1/5+y) -
      (modeCoeffs m).2.2 * edge (3/10) (3/10+(x-y))) = _
    rw [e2,e3]; ring

noncomputable def lie (m : ContingencyMode) (x y : ℝ) : ℝ :=
  ((L x * (2*x) + a*(x^2+y^2))*F1 m x y + L x*(2*y)*F2 m x y) / (L x)^2

theorem strict_decay (m : ContingencyMode) (x y : ℝ) (h : InDisk x y)
    (hne : (x,y) ≠ (0,0)) : lie m x y < 0 := by
  have ⟨hL, hVc⟩ := (disk_sublevel x y).mp h
  have hs := disk_safe x y h
  obtain ⟨A,B,C,hAC,hE,hF1,hF2⟩ := fields_sector m x y hs
  let t := V x y
  let z := -(a*t/2)
  have hN : x^2+y^2 = L x*t := by
    dsimp [t,V]; field_simp [ne_of_gt hL]
  have ht0 : 0 < t := by
    have hsq : 0 < x^2+y^2 := by
      by_contra! hh
      have hx : x = 0 := by nlinarith [sq_nonneg x,sq_nonneg y]
      have hy : y = 0 := by nlinarith [sq_nonneg x,sq_nonneg y]
      exact hne (by simp [hx,hy])
    exact div_pos hsq hL
  have hrad : (x-z)^2+y^2 = t+z^2 := by
    unfold L at hN
    dsimp [z]
    nlinarith only [hN]
  have h15 : 15*z^2 ≤ t := by
    have ha : 0 ≤ 1 - 15*((160/231 : ℝ)^2/4)*t := by
      have hh : t ≤ c := hVc
      unfold c at hh
      linarith only [hh]
    have hh := mul_nonneg ht0.le ha
    unfold z a
    nlinarith only [hh]
  have hzbound : z^2 ≤ ((x-z)^2+y^2)/16 := by
    rw [hrad, le_div_iff₀ (by norm_num : (0:ℝ) < 16)]
    calc
      z^2*16 = 15*z^2+z^2 := by ring
      _ ≤ t+z^2 := add_le_add_right h15 _
  have hRpos : 0 < (x-z)^2+y^2 := by nlinarith only [hrad, ht0, sq_nonneg z]
  have hshift : energy A B C z 0 ≤ (11/80 : ℝ)*((x-z)^2+y^2) := by
    have hw := mul_le_mul_of_nonneg_right hAC (sq_nonneg z)
    unfold energy
    nlinarith only [hw,hzbound]
  have hgt : energy A B C z 0 < energy A B C (x-z) y := by
    exact hshift.trans_lt ((mul_lt_mul_of_pos_right (by norm_num) hRpos).trans_le (hE (x-z) y))
  have hbase : 0 ≤ energy A B C x y := le_trans (by positivity) (hE x y)
  have hact : (2*x+a*t)*F1 m x y + 2*y*F2 m x y < 0 := by
    rw [hF1,hF2]
    have heq : (2*x+a*t)*(-(A*x+C*(x-y)))+2*y*(-(B*y-C*(x-y))) =
      - (energy A B C (x-z) y - energy A B C z 0 + energy A B C x y) := by
      unfold energy z; ring
    rw [heq]
    linarith only [hgt,hbase]
  unfold lie
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hL)
  rw [show x^2+y^2=L x*t from hN]
  have hm := mul_neg_of_pos_of_neg hL hact
  nlinarith only [hm]

private lemma lie_hasDerivAt (m : ContingencyMode) {φ : ℝ → ℝ × ℝ} {t : ℝ}
    (hL : 0 < L (φ t).1)
    (h1 : HasDerivAt (fun s => (φ s).1) (F1 m (φ t).1 (φ t).2) t)
    (h2 : HasDerivAt (fun s => (φ s).2) (F2 m (φ t).1 (φ t).2) t) :
    HasDerivAt (fun s => V (φ s).1 (φ s).2) (lie m (φ t).1 (φ t).2) t := by
  have hN : HasDerivAt (fun s => (φ s).1^2+(φ s).2^2)
      (2*(φ t).1*F1 m (φ t).1 (φ t).2+2*(φ t).2*F2 m (φ t).1 (φ t).2) t := by
    convert (h1.pow 2).add (h2.pow 2) using 1; ring
  have hD : HasDerivAt (fun s => L (φ s).1) (-a*F1 m (φ t).1 (φ t).2) t := by
    unfold L
    convert (hasDerivAt_const t (1:ℝ)).sub (h1.const_mul a) using 1; ring
  unfold V lie
  convert hN.div hD (ne_of_gt hL) using 1; ring

/-- The larger disk is safe and invariant for trajectories in each post-fault mode. -/
theorem four_mode_invariant (m : ContingencyMode) (φ : ℝ → ℝ × ℝ)
    (hc : Continuous φ)
    (hode : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (φ s).1) (F1 m (φ t).1 (φ t).2) t ∧
      HasDerivAt (fun s => (φ s).2) (F2 m (φ t).1 (φ t).2) t)
    (h0 : InDisk (φ 0).1 (φ 0).2) :
    ∀ t, 0 ≤ t → InDisk (φ t).1 (φ t).2 ∧ inSafeN1 (φ t).1 (φ t).2 := by
  have hclosed : IsClosed {p : ℝ × ℝ | InDisk p.1 p.2} := by
    unfold InDisk
    exact isClosed_le (by fun_prop) continuous_const
  have hvc : ContinuousOn (fun p : ℝ × ℝ => V p.1 p.2) {p | 0 < L p.1} := by
    intro p hp; unfold V
    exact (ContinuousAt.div (by fun_prop) (by unfold L; fun_prop) (ne_of_gt hp)).continuousWithinAt
  have hzero : V 0 0 = 0 := by unfold V; norm_num
  have hchain : ∀ t, 0 ≤ t → 0 < L (φ t).1 →
      HasDerivAt (fun s => V (φ s).1 (φ s).2) (lie m (φ t).1 (φ t).2) t := by
    intro t ht hL
    exact lie_hasDerivAt m hL (hode t ht).1 (hode t ht).2
  have hinv : ∀ t, 0 ≤ t → InDisk (φ t).1 (φ t).2 :=
    forward_invariant_metric (by unfold c; norm_num) hclosed
      (fun p => disk_sublevel p.1 p.2)
      (by unfold L; fun_prop) hvc hzero (fun p => strict_decay m p.1 p.2) φ hc hchain h0
  exact fun t ht => ⟨hinv t ht,disk_safe _ _ (hinv t ht)⟩


/-- Increment under the stipulated generation trip, in the repo's normalized units. -/
noncomputable def tripPower : ℝ :=
  Real.sin (1/2) + Real.sin (3/10) + (2/5)*(2-Real.cos (1/2)-Real.cos (3/10))

theorem tripPower_bounds : (8417781/10000000 : ℝ) < tripPower ∧
    tripPower < 8417782/10000000 := by
  have s1l := DroopMicrogrid.SinBounds.sin_ge_p7 (by norm_num : 0 ≤ (1/2 : ℝ))
  have s2l := DroopMicrogrid.SinBounds.sin_ge_p7 (by norm_num : 0 ≤ (3/10 : ℝ))
  have s1h := DroopMicrogrid.SinBounds.sin_le_p9 (by norm_num : 0 ≤ (1/2 : ℝ))
  have s2h := DroopMicrogrid.SinBounds.sin_le_p9 (by norm_num : 0 ≤ (3/10 : ℝ))
  have c1l := DroopMicrogrid.SinBounds.cos_ge_c6 (by norm_num : 0 ≤ (1/2 : ℝ))
  have c2l := DroopMicrogrid.SinBounds.cos_ge_c6 (by norm_num : 0 ≤ (3/10 : ℝ))
  have c1h := DroopMicrogrid.SinBounds.cos_le_c8 (by norm_num : 0 ≤ (1/2 : ℝ))
  have c2h := DroopMicrogrid.SinBounds.cos_le_c8 (by norm_num : 0 ≤ (3/10 : ℝ))
  unfold tripPower
  constructor
  · linarith only [s1l,s2l,c1h,c2h]
  · linarith only [s1h,s2h,c1l,c2l]

noncomputable def fault (t : ℝ) : ℝ × ℝ :=
  (-(4/5)*tripPower*t, -(3/10)*tripPower*t)

/-- The entire modeled fault ray through 131.708 ms lies in the new disk.
The benchmark converts one time unit to 100 ms. -/
theorem fault_entry (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 32927/25000) :
    InDisk (fault t).1 (fault t).2 := by
  let q := tripPower*t
  have hp := tripPower_bounds
  have hq : 0 ≤ q := mul_nonneg (by linarith only [hp.1]) ht
  have hb : q ≤ (110869/100000 : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right (le_of_lt hp.2) ht
    have hh' := mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 8417782/10000000)
    dsimp [q]
    linarith only [hh,hh']
  have hsq := mul_nonneg hq (sub_nonneg.mpr hb)
  unfold InDisk fault
  change (-(4/5 : ℝ)*tripPower*t+77/400)^2+(-(3/10 : ℝ)*tripPower*t)^2 ≤ (77/100 : ℝ)^2
  have hh : (-(4/5 : ℝ)*tripPower*t+77/400)^2+(-(3/10 : ℝ)*tripPower*t)^2 =
      (73/100 : ℝ)*q^2-(77/250)*q+(77/400)^2 := by dsimp [q]; ring
  rw [hh]
  nlinarith only [hb,hsq]

/-- At 131.710 ms the ray is outside the disk; the boundary crossing rounds to 131.71 ms. -/
theorem fault_outside_upper : ¬ InDisk (fault (13171/10000)).1 (fault (13171/10000)).2 := by
  intro h
  let q := tripPower*(13171/10000)
  have hp := tripPower_bounds.1
  have hq : (11087/10000 : ℝ) ≤ q := by dsimp [q]; linarith only [hp]
  have hsq := sq_nonneg (q-(11087/10000))
  unfold InDisk fault at h
  change (-(4/5 : ℝ)*tripPower*(13171/10000)+77/400)^2+
    (-(3/10 : ℝ)*tripPower*(13171/10000))^2 ≤ (77/100 : ℝ)^2 at h
  have hh : (-(4/5 : ℝ)*tripPower*(13171/10000)+77/400)^2+
      (-(3/10 : ℝ)*tripPower*(13171/10000))^2 =
      (73/100 : ℝ)*q^2-(77/250)*q+(77/400)^2 := by dsimp [q]; ring
  rw [hh] at h
  nlinarith only [hq,hsq,h]

/-- Reflection gives a ceiling below 103.95 ms for every safe centrally symmetric
set, in particular each equilibrium-centered quadratic sublevel. -/
theorem centered_ceiling (S : Set (ℝ × ℝ))
    (hS : ∀ p ∈ S, inSafeN1 p.1 p.2)
    (hSym : ∀ p : ℝ × ℝ, p ∈ S → (-p.1,-p.2) ∈ S)
    (t : ℝ) (ht : fault t ∈ S) : t < 2079/2000 := by
  have hp := tripPower_bounds.1
  have hx := (abs_le.mp (hS _ (hSym _ ht)).1).2
  change (1/2 : ℝ) + (-(-(4/5 : ℝ)*tripPower*t)) ≤ 6/5 at hx
  by_contra! h
  have h0 : 0 ≤ t := by linarith only [h]
  have hm := mul_le_mul_of_nonneg_right hp.le h0
  linarith only [h,hx,hm]

#print axioms edge_sector
#print axioms strict_decay
#print axioms four_mode_invariant
#print axioms fault_entry
#print axioms fault_outside_upper
#print axioms centered_ceiling


/-- Safe invariance and asymptotic return for an admitted clearing state. -/
theorem four_mode_recovery (m : ContingencyMode) (φ : ℝ → ℝ × ℝ)
    (hc : Continuous φ)
    (hode : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => (φ s).1) (F1 m (φ t).1 (φ t).2) t ∧
      HasDerivAt (fun s => (φ s).2) (F2 m (φ t).1 (φ t).2) t)
    (h0 : InDisk (φ 0).1 (φ 0).2) :
    (∀ t, 0 ≤ t → InDisk (φ t).1 (φ t).2 ∧ inSafeN1 (φ t).1 (φ t).2) ∧
    Tendsto φ atTop (nhds (0,0)) := by
  have hinv := four_mode_invariant m φ hc hode h0
  refine ⟨hinv, ?_⟩
  have hcompact : IsCompact {p : ℝ × ℝ | InDisk p.1 p.2} := by
    have hclosed : IsClosed {p : ℝ × ℝ | InDisk p.1 p.2} := by
      unfold InDisk
      exact isClosed_le (by fun_prop) continuous_const
    have hsub : {p : ℝ × ℝ | InDisk p.1 p.2} ⊆ Metric.closedBall (0 : ℝ × ℝ) 2 := by
      intro p hp
      have hx := disk_x _ _ hp
      have hy := disk_y _ _ hp
      rw [Metric.mem_closedBall,Prod.dist_eq]
      simp only [Real.dist_eq,Prod.fst_zero,Prod.snd_zero,sub_zero]
      exact max_le (by rw [abs_le]; constructor <;> linarith only [hx.1,hx.2])
        (by linarith only [hy])
    exact (isCompact_closedBall (0 : ℝ × ℝ) 2).of_isClosed_subset hclosed hsub
  have hvc : ContinuousOn (fun p : ℝ × ℝ => V p.1 p.2) {p | 0 < L p.1} := by
    intro p hp; unfold V
    exact (ContinuousAt.div (by fun_prop) (by unfold L; fun_prop) (ne_of_gt hp)).continuousWithinAt
  have hdc : ContinuousOn (fun p : ℝ × ℝ => lie m p.1 p.2)
      {p | InDisk p.1 p.2} := by
    intro p hp
    have hpL : L p.1 ≠ 0 := ne_of_gt ((disk_sublevel _ _).mp hp).1
    unfold lie
    have hn : Continuous (fun q : ℝ × ℝ =>
      (L q.1 * (2*q.1)+a*(q.1^2+q.2^2))*F1 m q.1 q.2 + L q.1*(2*q.2)*F2 m q.1 q.2) := by
      unfold L F1 F2 f1_mode f2_mode
      fun_prop
    have hd : Continuous (fun p : ℝ × ℝ => (L p.1)^2) := by unfold L; fun_prop
    exact (ContinuousAt.div hn.continuousAt hd.continuousAt (pow_ne_zero 2 hpL)).continuousWithinAt
  have hzero : V 0 0 = 0 := by unfold V; norm_num
  have hnonneg : ∀ p : ℝ × ℝ, InDisk p.1 p.2 → 0 ≤ V p.1 p.2 := by
    intro p hp
    exact div_nonneg (by positivity) ((disk_sublevel _ _).mp hp).1.le
  have hcoer : (0:ℝ)<1/2 ∧ ∀ p : ℝ × ℝ, InDisk p.1 p.2 →
      (1/2 : ℝ)*dist p (0,0)^2 ≤ V p.1 p.2 := by
    refine ⟨by norm_num,fun p hp => ?_⟩
    have hpL := ((disk_sublevel _ _).mp hp).1
    have hh := (disk_x _ _ hp).1
    have hL2 : L p.1 ≤ 2 := by unfold L a; linarith only [hh]
    have hd : dist p (0,0)^2 ≤ p.1^2+p.2^2 := by
      rw [Prod.dist_eq]; simp only [Real.dist_eq,Prod.fst_zero,Prod.snd_zero,sub_zero]
      rcases le_total |p.1| |p.2| with he | he
      · rw [max_eq_right he,sq_abs]; linarith [sq_nonneg p.1]
      · rw [max_eq_left he,sq_abs]; linarith [sq_nonneg p.2]
    unfold V
    rw [le_div_iff₀ hpL]
    have hm := mul_le_mul_of_nonneg_left hL2
      (show 0 ≤ (1/2 : ℝ)*dist p (0,0)^2 by positivity)
    nlinarith only [hm,hd]
  have hchain : ∀ t, 0 ≤ t → 0 < L (φ t).1 →
      HasDerivAt (fun s => V (φ s).1 (φ s).2) (lie m (φ t).1 (φ t).2) t := by
    intro t ht hL
    exact lie_hasDerivAt m hL (hode t ht).1 (hode t ht).2
  exact asymptotic_convergence_metric hcompact (fun p => disk_sublevel p.1 p.2)
    hvc hdc hzero hnonneg hcoer (fun p => strict_decay m p.1 p.2) φ
    (fun t ht => (hinv t ht).1) hchain

/-- At the certified benchmark endpoint, no safe centrally symmetric set can
contain the clearing state, but the common projective certificate does. -/
theorem strict_family_separation :
    InDisk (fault (32927/25000)).1 (fault (32927/25000)).2 ∧
      ∀ S : Set (ℝ × ℝ), (∀ p ∈ S, inSafeN1 p.1 p.2) →
        (∀ p : ℝ × ℝ, p ∈ S → (-p.1,-p.2) ∈ S) → fault (32927/25000) ∉ S := by
  refine ⟨fault_entry _ (by norm_num) le_rfl, ?_⟩
  intro S hs hsym ht
  have h := centered_ceiling S hs hsym _ ht
  norm_num at h

#print axioms four_mode_recovery
#print axioms strict_family_separation

end DroopMicrogrid.NMinus1ProjectiveFamily
