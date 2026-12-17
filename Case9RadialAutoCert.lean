/-
  Auto-generated chordal-sparse projective Lyapunov certificate (scripts/network_import.py, v5.1).
  Network: case9_radial (N = 9 buses, d = 8 branch states, treewidth = 1,
  8 maximal cliques, fill-in = 0).

  SCOPE. The theorems below are about the decoupled, normalized per-branch model
      de_k/dt = f_b k (e_k) = -(sin(u_k + e_k) - sin u_k) + g_k (cos(u_k + e_k) - cos u_k),
  stated as `f_net`, with the rational parameters listed here. This is an approximation of the
  imported network: branch dynamics are not coupled through shared buses, B is normalized to 1,
  u_k is the AC equilibrium angle rounded to 1/10000, and g_k is G/B rounded (max error
  4.11e-07). At the rounded angles the original lossy nodal power-balance equations
  have max residual 2.065e-04 p.u. (accepted tolerance 0.001 p.u.).
  branch 0: bus 0->1, u* = 753/2500 (solved 0.301197), g = 272/777, q = 1
  branch 1: bus 0->5, u* = 349/10000 (solved 0.034907), g = 272/777, q = 1
  branch 2: bus 0->6, u* = 349/10000 (solved 0.034907), g = 272/777, q = 1
  branch 3: bus 0->7, u* = 349/10000 (solved 0.034907), g = 272/777, q = 1
  branch 4: bus 0->8, u* = 349/10000 (solved 0.034907), g = 272/777, q = 1
  branch 5: bus 1->2, u* = 347/5000 (solved 0.069439), g = 272/777, q = 1
  branch 6: bus 1->3, u* = 261/5000 (solved 0.052216), g = 272/777, q = 1
  branch 7: bus 1->4, u* = 261/5000 (solved 0.052216), g = 272/777, q = 1

  Zero `sorry`, zero `native_decide`; axioms audited by `#print axioms` below.
-/
import Mathlib.Tactic
import SinBounds
import CosBounds
import SOSReflect
import SparseSOSReflect
import TrajectoryExistence

namespace DroopMicrogrid.AutoChordalCert_case9_radial

open Filter Topology DroopMicrogrid.SinBounds DroopMicrogrid.SOSReflect DroopMicrogrid.SparseSOSReflect
open DroopMicrogrid.TrajectoryExistence

attribute [local fun_prop] Real.contDiff_sin Real.contDiff_cos

abbrev RD := Fin 8 → ℝ

noncomputable def f_b0 (x : ℝ) : ℝ :=
  -(Real.sin ((753 / 2500 : ℝ) + x) - Real.sin (753 / 2500 : ℝ)) + (272 / 777 : ℝ) * (Real.cos ((753 / 2500 : ℝ) + x) - Real.cos (753 / 2500 : ℝ))
noncomputable def f_b1 (x : ℝ) : ℝ :=
  -(Real.sin ((349 / 10000 : ℝ) + x) - Real.sin (349 / 10000 : ℝ)) + (272 / 777 : ℝ) * (Real.cos ((349 / 10000 : ℝ) + x) - Real.cos (349 / 10000 : ℝ))
noncomputable def f_b2 (x : ℝ) : ℝ :=
  -(Real.sin ((349 / 10000 : ℝ) + x) - Real.sin (349 / 10000 : ℝ)) + (272 / 777 : ℝ) * (Real.cos ((349 / 10000 : ℝ) + x) - Real.cos (349 / 10000 : ℝ))
noncomputable def f_b3 (x : ℝ) : ℝ :=
  -(Real.sin ((349 / 10000 : ℝ) + x) - Real.sin (349 / 10000 : ℝ)) + (272 / 777 : ℝ) * (Real.cos ((349 / 10000 : ℝ) + x) - Real.cos (349 / 10000 : ℝ))
noncomputable def f_b4 (x : ℝ) : ℝ :=
  -(Real.sin ((349 / 10000 : ℝ) + x) - Real.sin (349 / 10000 : ℝ)) + (272 / 777 : ℝ) * (Real.cos ((349 / 10000 : ℝ) + x) - Real.cos (349 / 10000 : ℝ))
noncomputable def f_b5 (x : ℝ) : ℝ :=
  -(Real.sin ((347 / 5000 : ℝ) + x) - Real.sin (347 / 5000 : ℝ)) + (272 / 777 : ℝ) * (Real.cos ((347 / 5000 : ℝ) + x) - Real.cos (347 / 5000 : ℝ))
noncomputable def f_b6 (x : ℝ) : ℝ :=
  -(Real.sin ((261 / 5000 : ℝ) + x) - Real.sin (261 / 5000 : ℝ)) + (272 / 777 : ℝ) * (Real.cos ((261 / 5000 : ℝ) + x) - Real.cos (261 / 5000 : ℝ))
noncomputable def f_b7 (x : ℝ) : ℝ :=
  -(Real.sin ((261 / 5000 : ℝ) + x) - Real.sin (261 / 5000 : ℝ)) + (272 / 777 : ℝ) * (Real.cos ((261 / 5000 : ℝ) + x) - Real.cos (261 / 5000 : ℝ))

/-- Model vector field `ė = f_net e`. -/
noncomputable def f_net (e : RD) : Fin 8 → ℝ
  | ⟨0, _⟩ => f_b0 (e 0)
  | ⟨1, _⟩ => f_b1 (e 1)
  | ⟨2, _⟩ => f_b2 (e 2)
  | ⟨3, _⟩ => f_b3 (e 3)
  | ⟨4, _⟩ => f_b4 (e 4)
  | ⟨5, _⟩ => f_b5 (e 5)
  | ⟨6, _⟩ => f_b6 (e 6)
  | ⟨7, _⟩ => f_b7 (e 7)

private lemma f_net_0 (e : RD) : f_net e 0 = f_b0 (e 0) := rfl
private lemma f_net_1 (e : RD) : f_net e 1 = f_b1 (e 1) := rfl
private lemma f_net_2 (e : RD) : f_net e 2 = f_b2 (e 2) := rfl
private lemma f_net_3 (e : RD) : f_net e 3 = f_b3 (e 3) := rfl
private lemma f_net_4 (e : RD) : f_net e 4 = f_b4 (e 4) := rfl
private lemma f_net_5 (e : RD) : f_net e 5 = f_b5 (e 5) := rfl
private lemma f_net_6 (e : RD) : f_net e 6 = f_b6 (e 6) := rfl
private lemma f_net_7 (e : RD) : f_net e 7 = f_b7 (e 7) := rfl

noncomputable def N_net (e : RD) : ℝ :=
  (1 : ℝ) * (e 0) ^ 2 + (1 : ℝ) * (e 1) ^ 2 + (1 : ℝ) * (e 2) ^ 2 + (1 : ℝ) * (e 3) ^ 2 + (1 : ℝ) * (e 4) ^ 2 + (1 : ℝ) * (e 5) ^ 2 + (1 : ℝ) * (e 6) ^ 2 + (1 : ℝ) * (e 7) ^ 2

noncomputable def L_net (e : RD) : ℝ :=
  1 - (2 : ℝ) * e 0

noncomputable def V_net (e : RD) : ℝ := N_net e / L_net e

noncomputable def E_net (e : RD) : ℝ :=
  (1 / 5 : ℝ) * L_net e - N_net e

def inOmegaNet (e : RD) : Prop := 0 ≤ E_net e

/-- Time derivatives of `N_net` and `L_net` along `ė = f_net e`. -/
noncomputable def Ndot_net (e : RD) : ℝ :=
  2 * (1 : ℝ) * e 0 * f_net e 0 + 2 * (1 : ℝ) * e 1 * f_net e 1 + 2 * (1 : ℝ) * e 2 * f_net e 2 + 2 * (1 : ℝ) * e 3 * f_net e 3 + 2 * (1 : ℝ) * e 4 * f_net e 4 + 2 * (1 : ℝ) * e 5 * f_net e 5 + 2 * (1 : ℝ) * e 6 * f_net e 6 + 2 * (1 : ℝ) * e 7 * f_net e 7

noncomputable def Ldot_net (e : RD) : ℝ := -(2 : ℝ) * f_net e 0

/-- Full quotient-rule numerator of `d/dt V_net`. -/
noncomputable def Phi_net (e : RD) : ℝ := Ndot_net e * L_net e - N_net e * Ldot_net e

noncomputable def Vdot_net (e : RD) : ℝ := Phi_net e / (L_net e) ^ 2

/-! ### Verified trig constants -/

private lemma sin_bound_of_fp (n : ℤ) (a sr : ℝ) (ha : a = (n : ℝ) / SCALER)
    (hlo : sr - 1 / 10000 ≤ (sinLo n : ℝ) / SCALER)
    (hhi : (sinHi n : ℝ) / SCALER ≤ sr + 1 / 10000) :
    |Real.sin a - sr| ≤ 1 / 10000 := by
  rw [ha, abs_le]; have h1 := sinLo_le_sin n; have h2 := sin_le_sinHi n; constructor <;> linarith

private lemma cos_bound_of_fp (n : ℤ) (hn : 0 ≤ n) (a cr : ℝ) (ha : Real.cos a = Real.cos ((n : ℝ) / SCALER))
    (hlo : cr - 1 / 10000 ≤ (cosLoNonneg n : ℝ) / SCALER)
    (hhi : (cosHiNonneg n : ℝ) / SCALER ≤ cr + 1 / 10000) :
    |Real.cos a - cr| ≤ 1 / 10000 := by
  rw [ha, abs_le]; have h1 := cosLoNonneg_le_cos hn; have h2 := cos_le_cosHiNonneg hn; constructor <;> linarith


private lemma hs_b0 : |Real.sin (753 / 2500 : ℝ) - (2967 / 10000 : ℝ)| ≤ 1 / 10000 :=
  sin_bound_of_fp (301200) (753 / 2500 : ℝ) (2967 / 10000 : ℝ) (by unfold SCALER SCALE; norm_num)
    (by unfold sinLo sinLoNonneg sinHiNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold sinHi sinHiNonneg sinLoNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma hc_b0 : |Real.cos (753 / 2500 : ℝ) - (191 / 200 : ℝ)| ≤ 1 / 10000 :=
  cos_bound_of_fp 301200 (by norm_num) (753 / 2500 : ℝ) (191 / 200 : ℝ) (by unfold SCALER SCALE; norm_num)
    (by unfold cosLoNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold cosHiNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma hs_b1 : |Real.sin (349 / 10000 : ℝ) - (349 / 10000 : ℝ)| ≤ 1 / 10000 :=
  sin_bound_of_fp (34900) (349 / 10000 : ℝ) (349 / 10000 : ℝ) (by unfold SCALER SCALE; norm_num)
    (by unfold sinLo sinLoNonneg sinHiNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold sinHi sinHiNonneg sinLoNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma hc_b1 : |Real.cos (349 / 10000 : ℝ) - (4997 / 5000 : ℝ)| ≤ 1 / 10000 :=
  cos_bound_of_fp 34900 (by norm_num) (349 / 10000 : ℝ) (4997 / 5000 : ℝ) (by unfold SCALER SCALE; norm_num)
    (by unfold cosLoNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold cosHiNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma hs_b2 : |Real.sin (349 / 10000 : ℝ) - (349 / 10000 : ℝ)| ≤ 1 / 10000 :=
  sin_bound_of_fp (34900) (349 / 10000 : ℝ) (349 / 10000 : ℝ) (by unfold SCALER SCALE; norm_num)
    (by unfold sinLo sinLoNonneg sinHiNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold sinHi sinHiNonneg sinLoNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma hc_b2 : |Real.cos (349 / 10000 : ℝ) - (4997 / 5000 : ℝ)| ≤ 1 / 10000 :=
  cos_bound_of_fp 34900 (by norm_num) (349 / 10000 : ℝ) (4997 / 5000 : ℝ) (by unfold SCALER SCALE; norm_num)
    (by unfold cosLoNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold cosHiNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma hs_b3 : |Real.sin (349 / 10000 : ℝ) - (349 / 10000 : ℝ)| ≤ 1 / 10000 :=
  sin_bound_of_fp (34900) (349 / 10000 : ℝ) (349 / 10000 : ℝ) (by unfold SCALER SCALE; norm_num)
    (by unfold sinLo sinLoNonneg sinHiNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold sinHi sinHiNonneg sinLoNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma hc_b3 : |Real.cos (349 / 10000 : ℝ) - (4997 / 5000 : ℝ)| ≤ 1 / 10000 :=
  cos_bound_of_fp 34900 (by norm_num) (349 / 10000 : ℝ) (4997 / 5000 : ℝ) (by unfold SCALER SCALE; norm_num)
    (by unfold cosLoNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold cosHiNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma hs_b4 : |Real.sin (349 / 10000 : ℝ) - (349 / 10000 : ℝ)| ≤ 1 / 10000 :=
  sin_bound_of_fp (34900) (349 / 10000 : ℝ) (349 / 10000 : ℝ) (by unfold SCALER SCALE; norm_num)
    (by unfold sinLo sinLoNonneg sinHiNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold sinHi sinHiNonneg sinLoNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma hc_b4 : |Real.cos (349 / 10000 : ℝ) - (4997 / 5000 : ℝ)| ≤ 1 / 10000 :=
  cos_bound_of_fp 34900 (by norm_num) (349 / 10000 : ℝ) (4997 / 5000 : ℝ) (by unfold SCALER SCALE; norm_num)
    (by unfold cosLoNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold cosHiNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma hs_b5 : |Real.sin (347 / 5000 : ℝ) - (693 / 10000 : ℝ)| ≤ 1 / 10000 :=
  sin_bound_of_fp (69400) (347 / 5000 : ℝ) (693 / 10000 : ℝ) (by unfold SCALER SCALE; norm_num)
    (by unfold sinLo sinLoNonneg sinHiNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold sinHi sinHiNonneg sinLoNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma hc_b5 : |Real.cos (347 / 5000 : ℝ) - (1247 / 1250 : ℝ)| ≤ 1 / 10000 :=
  cos_bound_of_fp 69400 (by norm_num) (347 / 5000 : ℝ) (1247 / 1250 : ℝ) (by unfold SCALER SCALE; norm_num)
    (by unfold cosLoNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold cosHiNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma hs_b6 : |Real.sin (261 / 5000 : ℝ) - (261 / 5000 : ℝ)| ≤ 1 / 10000 :=
  sin_bound_of_fp (52200) (261 / 5000 : ℝ) (261 / 5000 : ℝ) (by unfold SCALER SCALE; norm_num)
    (by unfold sinLo sinLoNonneg sinHiNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold sinHi sinHiNonneg sinLoNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma hc_b6 : |Real.cos (261 / 5000 : ℝ) - (4993 / 5000 : ℝ)| ≤ 1 / 10000 :=
  cos_bound_of_fp 52200 (by norm_num) (261 / 5000 : ℝ) (4993 / 5000 : ℝ) (by unfold SCALER SCALE; norm_num)
    (by unfold cosLoNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold cosHiNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma hs_b7 : |Real.sin (261 / 5000 : ℝ) - (261 / 5000 : ℝ)| ≤ 1 / 10000 :=
  sin_bound_of_fp (52200) (261 / 5000 : ℝ) (261 / 5000 : ℝ) (by unfold SCALER SCALE; norm_num)
    (by unfold sinLo sinLoNonneg sinHiNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold sinHi sinHiNonneg sinLoNonneg SCALER SCALE fdiv cdiv; norm_num)

private lemma hc_b7 : |Real.cos (261 / 5000 : ℝ) - (4993 / 5000 : ℝ)| ≤ 1 / 10000 :=
  cos_bound_of_fp 52200 (by norm_num) (261 / 5000 : ℝ) (4993 / 5000 : ℝ) (by unfold SCALER SCALE; norm_num)
    (by unfold cosLoNonneg SCALER SCALE fdiv cdiv; norm_num)
    (by unfold cosHiNonneg SCALER SCALE fdiv cdiv; norm_num)

/-! ### 1D Putinar SOS certificates (head, star coupling, branches) -/

set_option maxHeartbeats 800000 in
private lemma head_decay (x : ℝ) (hE : 0 ≤ (1 / 5 : ℝ) + (-2 / 5 : ℝ) * x + (-1 : ℝ) * (x ^ 2)) :
    (2 * (1 : ℝ) * x - (2 : ℝ) * x ^ 2) * f_b0 x ≤ -(1 / 50 : ℝ) * x ^ 2 := by
  have hb1 := sin_diff_poly_bound (-((2 * (1 : ℝ) * x - (2 : ℝ) * x ^ 2))) (753 / 2500 : ℝ) x (2967 / 10000 : ℝ) (191 / 200 : ℝ) hs_b0 hc_b0
  have hb2 := cos_diff_poly_bound ((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x - (2 : ℝ) * x ^ 2))) (753 / 2500 : ℝ) x (2967 / 10000 : ℝ) (191 / 200 : ℝ) hs_b0 hc_b0
  let S : ℝ := (6633 / 2000 : ℝ) * (x + (-5062 / 33165 : ℝ) * (x ^ 2)) ^ 2 + (768644741 / 331650000 : ℝ) * (x ^ 2) ^ 2
  let W : ℝ := (2885807357 / 2012430000 : ℝ) * (x + (-5537837113 / 28858073570 : ℝ) * (x ^ 2) + (-339496941 / 2885807357 : ℝ) * (x ^ 3)) ^ 2 + (3726759259070731427273 / 1742245589834253000000 : ℝ) * (x ^ 2 + (529663980063563686150 / 3726759259070731427273 : ℝ) * (x ^ 3)) ^ 2 + (237456166553185997178127961 / 111802777772121942818190000 : ℝ) * (x ^ 3) ^ 2
  have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  have hSE : 0 ≤ S * ((1 / 5 : ℝ) + (-2 / 5 : ℝ) * x + (-1 : ℝ) * (x ^ 2)) := mul_nonneg hS_nn hE
  have h_id : S * ((1 / 5 : ℝ) + (-2 / 5 : ℝ) * x + (-1 : ℝ) * (x ^ 2)) + W = (263790761 / 125776875 : ℝ) * (x ^ 2) + (-4184733887 / 2012430000 : ℝ) * (x ^ 3) + (-3490144319 / 6037290000 : ℝ) * (x ^ 4) + (274399063 / 377330625 : ℝ) * (x ^ 5) + (-627762223 / 3018645000 : ℝ) * (x ^ 6) := by dsimp only [S, W]; ring
  have hT_nn : 0 ≤ (263790761 / 125776875 : ℝ) * (x ^ 2) + (-4184733887 / 2012430000 : ℝ) * (x ^ 3) + (-3490144319 / 6037290000 : ℝ) * (x ^ 4) + (274399063 / 377330625 : ℝ) * (x ^ 5) + (-627762223 / 3018645000 : ℝ) * (x ^ 6) := by rw [← h_id]; exact add_nonneg hSE hW_nn
  have h_alg : ((-((2 * (1 : ℝ) * x - (2 : ℝ) * x ^ 2))) * ((191 / 200 : ℝ) * x - (2967 / 10000 : ℝ) / 2 * x ^ 2 - (191 / 200 : ℝ) / 6 * x ^ 3) + (3 / 40000 : ℝ) * ((-((2 * (1 : ℝ) * x - (2 : ℝ) * x ^ 2)))) ^ 2 + (1 / 20000 : ℝ) * x ^ 2 + (1 / 30000 : ℝ) * x ^ 4 + ((1 / 24 : ℝ) + (1 / 120000 : ℝ)) * ((-((2 * (1 : ℝ) * x - (2 : ℝ) * x ^ 2)))) ^ 2 * x ^ 2 + (1 / 96 : ℝ) * x ^ 6) + (((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x - (2 : ℝ) * x ^ 2))) * (-(2967 / 10000 : ℝ) * x - (191 / 200 : ℝ) / 2 * x ^ 2 + (2967 / 10000 : ℝ) / 6 * x ^ 3) + (3 / 40000 : ℝ) * (((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x - (2 : ℝ) * x ^ 2)))) ^ 2 + (1 / 20000 : ℝ) * x ^ 2 + (1 / 30000 : ℝ) * x ^ 4 + ((1 / 24 : ℝ) + (1 / 120000 : ℝ)) * (((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x - (2 : ℝ) * x ^ 2)))) ^ 2 * x ^ 2 + (1 / 96 : ℝ) * x ^ 6) + ((263790761 / 125776875 : ℝ) * (x ^ 2) + (-4184733887 / 2012430000 : ℝ) * (x ^ 3) + (-3490144319 / 6037290000 : ℝ) * (x ^ 4) + (274399063 / 377330625 : ℝ) * (x ^ 5) + (-627762223 / 3018645000 : ℝ) * (x ^ 6)) = -(1 / 50 : ℝ) * x ^ 2 := by ring
  have h_lhs : (2 * (1 : ℝ) * x - (2 : ℝ) * x ^ 2) * f_b0 x = (-((2 * (1 : ℝ) * x - (2 : ℝ) * x ^ 2))) * (Real.sin ((753 / 2500 : ℝ) + x) - Real.sin (753 / 2500 : ℝ)) + ((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x - (2 : ℝ) * x ^ 2))) * (Real.cos ((753 / 2500 : ℝ) + x) - Real.cos (753 / 2500 : ℝ)) := by
    unfold f_b0; ring
  clear_value S W
  linarith only [h_lhs, hb1, hb2, hT_nn, h_alg]

set_option maxHeartbeats 800000 in
private lemma star_coupling (x : ℝ) (hE : 0 ≤ (1 / 5 : ℝ) + (-2 / 5 : ℝ) * x + (-1 : ℝ) * (x ^ 2)) :
    (2 : ℝ) * f_b0 x ≤ (1 : ℝ) * (1 - (2 : ℝ) * x) := by
  have hb1 := sin_diff_poly_bound (-((2 : ℝ))) (753 / 2500 : ℝ) x (2967 / 10000 : ℝ) (191 / 200 : ℝ) hs_b0 hc_b0
  have hb2 := cos_diff_poly_bound ((272 / 777 : ℝ) * ((2 : ℝ))) (753 / 2500 : ℝ) x (2967 / 10000 : ℝ) (191 / 200 : ℝ) hs_b0 hc_b0
  let S : ℝ := (10497 / 10000 : ℝ) * ((1 : ℝ) + (661 / 10497 : ℝ) * (x) + (70 / 10497 : ℝ) * (x ^ 2)) ^ 2 + (7389479 / 6560625 : ℝ) * (x + (-8769277 / 118231664 : ℝ) * (x ^ 2)) ^ 2 + (254920963739 / 236463328000 : ℝ) * (x ^ 2) ^ 2
  let W : ℝ := (496644604 / 628884375 : ℝ) * ((1 : ℝ) + (1285862739 / 3973156832 : ℝ) * (x) + (-1323172725 / 7946313664 : ℝ) * (x ^ 2) + (614220313 / 7946313664 : ℝ) * (x ^ 3)) ^ 2 + (54231629963388340373 / 59967750025663200000 : ℝ) * (x + (13991476066819067565 / 108463259926776680746 : ℝ) * (x ^ 2) + (-11112706995812546481 / 108463259926776680746 : ℝ) * (x ^ 3)) ^ 2 + (31561120469800443528151153 / 32538977978033004223800000 : ℝ) * (x ^ 2 + (5072071745631369002447043 / 31561120469800443528151153 : ℝ) * (x ^ 3)) ^ 2 + (808126263165260930499805205807 / 789028011745011088203778825000 : ℝ) * (x ^ 3) ^ 2
  have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  have hSE : 0 ≤ S * ((1 / 5 : ℝ) + (-2 / 5 : ℝ) * x + (-1 : ℝ) * (x ^ 2)) := mul_nonneg hS_nn hE
  have h_id : S * ((1 / 5 : ℝ) + (-2 / 5 : ℝ) * x + (-1 : ℝ) * (x ^ 2)) + W = (2011752287 / 2012430000 : ℝ) + (76229 / 647500 : ℝ) * x + (-903280043 / 6037290000 : ℝ) * (x ^ 2) + (-1371229 / 3885000 : ℝ) * (x ^ 3) + (-1 / 15000 : ℝ) * (x ^ 4) + (-1 / 48 : ℝ) * (x ^ 6) := by dsimp only [S, W]; ring
  have hT_nn : 0 ≤ (2011752287 / 2012430000 : ℝ) + (76229 / 647500 : ℝ) * x + (-903280043 / 6037290000 : ℝ) * (x ^ 2) + (-1371229 / 3885000 : ℝ) * (x ^ 3) + (-1 / 15000 : ℝ) * (x ^ 4) + (-1 / 48 : ℝ) * (x ^ 6) := by rw [← h_id]; exact add_nonneg hSE hW_nn
  have h_alg : ((-((2 : ℝ))) * ((191 / 200 : ℝ) * x - (2967 / 10000 : ℝ) / 2 * x ^ 2 - (191 / 200 : ℝ) / 6 * x ^ 3) + (3 / 40000 : ℝ) * ((-((2 : ℝ)))) ^ 2 + (1 / 20000 : ℝ) * x ^ 2 + (1 / 30000 : ℝ) * x ^ 4 + ((1 / 24 : ℝ) + (1 / 120000 : ℝ)) * ((-((2 : ℝ)))) ^ 2 * x ^ 2 + (1 / 96 : ℝ) * x ^ 6) + (((272 / 777 : ℝ) * ((2 : ℝ))) * (-(2967 / 10000 : ℝ) * x - (191 / 200 : ℝ) / 2 * x ^ 2 + (2967 / 10000 : ℝ) / 6 * x ^ 3) + (3 / 40000 : ℝ) * (((272 / 777 : ℝ) * ((2 : ℝ)))) ^ 2 + (1 / 20000 : ℝ) * x ^ 2 + (1 / 30000 : ℝ) * x ^ 4 + ((1 / 24 : ℝ) + (1 / 120000 : ℝ)) * (((272 / 777 : ℝ) * ((2 : ℝ)))) ^ 2 * x ^ 2 + (1 / 96 : ℝ) * x ^ 6) + ((2011752287 / 2012430000 : ℝ) + (76229 / 647500 : ℝ) * x + (-903280043 / 6037290000 : ℝ) * (x ^ 2) + (-1371229 / 3885000 : ℝ) * (x ^ 3) + (-1 / 15000 : ℝ) * (x ^ 4) + (-1 / 48 : ℝ) * (x ^ 6)) = (1 : ℝ) * (1 - (2 : ℝ) * x) := by ring
  have h_lhs : (2 : ℝ) * f_b0 x = (-((2 : ℝ))) * (Real.sin ((753 / 2500 : ℝ) + x) - Real.sin (753 / 2500 : ℝ)) + ((272 / 777 : ℝ) * ((2 : ℝ))) * (Real.cos ((753 / 2500 : ℝ) + x) - Real.cos (753 / 2500 : ℝ)) := by
    unfold f_b0; ring
  clear_value S W
  linarith only [h_lhs, hb1, hb2, hT_nn, h_alg]

set_option maxHeartbeats 800000 in
private lemma branch1_decay (x : ℝ) (hE : 0 ≤ (1 / 2 : ℝ) + (-1 : ℝ) * (x ^ 2)) :
    (2 * (1 : ℝ) * x) * f_b1 x + (1 : ℝ) * ((1 : ℝ) * x ^ 2) ≤ -(1 / 50 : ℝ) * x ^ 2 := by
  have hb1 := sin_diff_poly_bound (-((2 * (1 : ℝ) * x))) (349 / 10000 : ℝ) x (349 / 10000 : ℝ) (4997 / 5000 : ℝ) hs_b1 hc_b1
  have hb2 := cos_diff_poly_bound ((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x))) (349 / 10000 : ℝ) x (349 / 10000 : ℝ) (4997 / 5000 : ℝ) hs_b1 hc_b1
  let S : ℝ := (491 / 500 : ℝ) * (x + (237 / 9820 : ℝ) * (x ^ 2)) ^ 2 + (79574211 / 98200000 : ℝ) * (x ^ 2) ^ 2
  let W : ℝ := (171659517 / 335405000 : ℝ) * (x + (293064457 / 1029957102 : ℝ) * (x ^ 2) + (-77746879 / 171659517 : ℝ) * (x ^ 3)) ^ 2 + (30722356137403528 / 64772392836808125 : ℝ) * (x ^ 2 + (46458115998228375 / 245778849099228224 : ℝ) * (x ^ 3)) ^ 2 + (2463198568758634439873 / 3686682736488423360000 : ℝ) * (x ^ 3) ^ 2
  have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  have hSE : 0 ≤ S * ((1 / 2 : ℝ) + (-1 : ℝ) * (x ^ 2)) := mul_nonneg hS_nn hE
  have h_id : S * ((1 / 2 : ℝ) + (-1 : ℝ) * (x ^ 2)) + W = (84085843 / 83851250 : ℝ) * (x ^ 2) + (489439 / 1554000 : ℝ) * (x ^ 3) + (-3165958951 / 6037290000 : ℝ) * (x ^ 4) + (-1 / 48 : ℝ) * (x ^ 6) := by dsimp only [S, W]; ring
  have hT_nn : 0 ≤ (84085843 / 83851250 : ℝ) * (x ^ 2) + (489439 / 1554000 : ℝ) * (x ^ 3) + (-3165958951 / 6037290000 : ℝ) * (x ^ 4) + (-1 / 48 : ℝ) * (x ^ 6) := by rw [← h_id]; exact add_nonneg hSE hW_nn
  have h_alg : ((-((2 * (1 : ℝ) * x))) * ((4997 / 5000 : ℝ) * x - (349 / 10000 : ℝ) / 2 * x ^ 2 - (4997 / 5000 : ℝ) / 6 * x ^ 3) + (3 / 40000 : ℝ) * ((-((2 * (1 : ℝ) * x)))) ^ 2 + (1 / 20000 : ℝ) * x ^ 2 + (1 / 30000 : ℝ) * x ^ 4 + ((1 / 24 : ℝ) + (1 / 120000 : ℝ)) * ((-((2 * (1 : ℝ) * x)))) ^ 2 * x ^ 2 + (1 / 96 : ℝ) * x ^ 6) + (((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x))) * (-(349 / 10000 : ℝ) * x - (4997 / 5000 : ℝ) / 2 * x ^ 2 + (349 / 10000 : ℝ) / 6 * x ^ 3) + (3 / 40000 : ℝ) * (((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x)))) ^ 2 + (1 / 20000 : ℝ) * x ^ 2 + (1 / 30000 : ℝ) * x ^ 4 + ((1 / 24 : ℝ) + (1 / 120000 : ℝ)) * (((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x)))) ^ 2 * x ^ 2 + (1 / 96 : ℝ) * x ^ 6) + (1 : ℝ) * ((1 : ℝ) * x ^ 2) + ((84085843 / 83851250 : ℝ) * (x ^ 2) + (489439 / 1554000 : ℝ) * (x ^ 3) + (-3165958951 / 6037290000 : ℝ) * (x ^ 4) + (-1 / 48 : ℝ) * (x ^ 6)) = -(1 / 50 : ℝ) * x ^ 2 := by ring
  have h_lhs : (2 * (1 : ℝ) * x) * f_b1 x = (-((2 * (1 : ℝ) * x))) * (Real.sin ((349 / 10000 : ℝ) + x) - Real.sin (349 / 10000 : ℝ)) + ((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x))) * (Real.cos ((349 / 10000 : ℝ) + x) - Real.cos (349 / 10000 : ℝ)) := by
    unfold f_b1; ring
  clear_value S W
  linarith only [h_lhs, hb1, hb2, hT_nn, h_alg]

set_option maxHeartbeats 800000 in
private lemma branch2_decay (x : ℝ) (hE : 0 ≤ (1 / 2 : ℝ) + (-1 : ℝ) * (x ^ 2)) :
    (2 * (1 : ℝ) * x) * f_b2 x + (1 : ℝ) * ((1 : ℝ) * x ^ 2) ≤ -(1 / 50 : ℝ) * x ^ 2 := by
  have hb1 := sin_diff_poly_bound (-((2 * (1 : ℝ) * x))) (349 / 10000 : ℝ) x (349 / 10000 : ℝ) (4997 / 5000 : ℝ) hs_b2 hc_b2
  have hb2 := cos_diff_poly_bound ((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x))) (349 / 10000 : ℝ) x (349 / 10000 : ℝ) (4997 / 5000 : ℝ) hs_b2 hc_b2
  let S : ℝ := (491 / 500 : ℝ) * (x + (237 / 9820 : ℝ) * (x ^ 2)) ^ 2 + (79574211 / 98200000 : ℝ) * (x ^ 2) ^ 2
  let W : ℝ := (171659517 / 335405000 : ℝ) * (x + (293064457 / 1029957102 : ℝ) * (x ^ 2) + (-77746879 / 171659517 : ℝ) * (x ^ 3)) ^ 2 + (30722356137403528 / 64772392836808125 : ℝ) * (x ^ 2 + (46458115998228375 / 245778849099228224 : ℝ) * (x ^ 3)) ^ 2 + (2463198568758634439873 / 3686682736488423360000 : ℝ) * (x ^ 3) ^ 2
  have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  have hSE : 0 ≤ S * ((1 / 2 : ℝ) + (-1 : ℝ) * (x ^ 2)) := mul_nonneg hS_nn hE
  have h_id : S * ((1 / 2 : ℝ) + (-1 : ℝ) * (x ^ 2)) + W = (84085843 / 83851250 : ℝ) * (x ^ 2) + (489439 / 1554000 : ℝ) * (x ^ 3) + (-3165958951 / 6037290000 : ℝ) * (x ^ 4) + (-1 / 48 : ℝ) * (x ^ 6) := by dsimp only [S, W]; ring
  have hT_nn : 0 ≤ (84085843 / 83851250 : ℝ) * (x ^ 2) + (489439 / 1554000 : ℝ) * (x ^ 3) + (-3165958951 / 6037290000 : ℝ) * (x ^ 4) + (-1 / 48 : ℝ) * (x ^ 6) := by rw [← h_id]; exact add_nonneg hSE hW_nn
  have h_alg : ((-((2 * (1 : ℝ) * x))) * ((4997 / 5000 : ℝ) * x - (349 / 10000 : ℝ) / 2 * x ^ 2 - (4997 / 5000 : ℝ) / 6 * x ^ 3) + (3 / 40000 : ℝ) * ((-((2 * (1 : ℝ) * x)))) ^ 2 + (1 / 20000 : ℝ) * x ^ 2 + (1 / 30000 : ℝ) * x ^ 4 + ((1 / 24 : ℝ) + (1 / 120000 : ℝ)) * ((-((2 * (1 : ℝ) * x)))) ^ 2 * x ^ 2 + (1 / 96 : ℝ) * x ^ 6) + (((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x))) * (-(349 / 10000 : ℝ) * x - (4997 / 5000 : ℝ) / 2 * x ^ 2 + (349 / 10000 : ℝ) / 6 * x ^ 3) + (3 / 40000 : ℝ) * (((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x)))) ^ 2 + (1 / 20000 : ℝ) * x ^ 2 + (1 / 30000 : ℝ) * x ^ 4 + ((1 / 24 : ℝ) + (1 / 120000 : ℝ)) * (((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x)))) ^ 2 * x ^ 2 + (1 / 96 : ℝ) * x ^ 6) + (1 : ℝ) * ((1 : ℝ) * x ^ 2) + ((84085843 / 83851250 : ℝ) * (x ^ 2) + (489439 / 1554000 : ℝ) * (x ^ 3) + (-3165958951 / 6037290000 : ℝ) * (x ^ 4) + (-1 / 48 : ℝ) * (x ^ 6)) = -(1 / 50 : ℝ) * x ^ 2 := by ring
  have h_lhs : (2 * (1 : ℝ) * x) * f_b2 x = (-((2 * (1 : ℝ) * x))) * (Real.sin ((349 / 10000 : ℝ) + x) - Real.sin (349 / 10000 : ℝ)) + ((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x))) * (Real.cos ((349 / 10000 : ℝ) + x) - Real.cos (349 / 10000 : ℝ)) := by
    unfold f_b2; ring
  clear_value S W
  linarith only [h_lhs, hb1, hb2, hT_nn, h_alg]

set_option maxHeartbeats 800000 in
private lemma branch3_decay (x : ℝ) (hE : 0 ≤ (1 / 2 : ℝ) + (-1 : ℝ) * (x ^ 2)) :
    (2 * (1 : ℝ) * x) * f_b3 x + (1 : ℝ) * ((1 : ℝ) * x ^ 2) ≤ -(1 / 50 : ℝ) * x ^ 2 := by
  have hb1 := sin_diff_poly_bound (-((2 * (1 : ℝ) * x))) (349 / 10000 : ℝ) x (349 / 10000 : ℝ) (4997 / 5000 : ℝ) hs_b3 hc_b3
  have hb2 := cos_diff_poly_bound ((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x))) (349 / 10000 : ℝ) x (349 / 10000 : ℝ) (4997 / 5000 : ℝ) hs_b3 hc_b3
  let S : ℝ := (491 / 500 : ℝ) * (x + (237 / 9820 : ℝ) * (x ^ 2)) ^ 2 + (79574211 / 98200000 : ℝ) * (x ^ 2) ^ 2
  let W : ℝ := (171659517 / 335405000 : ℝ) * (x + (293064457 / 1029957102 : ℝ) * (x ^ 2) + (-77746879 / 171659517 : ℝ) * (x ^ 3)) ^ 2 + (30722356137403528 / 64772392836808125 : ℝ) * (x ^ 2 + (46458115998228375 / 245778849099228224 : ℝ) * (x ^ 3)) ^ 2 + (2463198568758634439873 / 3686682736488423360000 : ℝ) * (x ^ 3) ^ 2
  have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  have hSE : 0 ≤ S * ((1 / 2 : ℝ) + (-1 : ℝ) * (x ^ 2)) := mul_nonneg hS_nn hE
  have h_id : S * ((1 / 2 : ℝ) + (-1 : ℝ) * (x ^ 2)) + W = (84085843 / 83851250 : ℝ) * (x ^ 2) + (489439 / 1554000 : ℝ) * (x ^ 3) + (-3165958951 / 6037290000 : ℝ) * (x ^ 4) + (-1 / 48 : ℝ) * (x ^ 6) := by dsimp only [S, W]; ring
  have hT_nn : 0 ≤ (84085843 / 83851250 : ℝ) * (x ^ 2) + (489439 / 1554000 : ℝ) * (x ^ 3) + (-3165958951 / 6037290000 : ℝ) * (x ^ 4) + (-1 / 48 : ℝ) * (x ^ 6) := by rw [← h_id]; exact add_nonneg hSE hW_nn
  have h_alg : ((-((2 * (1 : ℝ) * x))) * ((4997 / 5000 : ℝ) * x - (349 / 10000 : ℝ) / 2 * x ^ 2 - (4997 / 5000 : ℝ) / 6 * x ^ 3) + (3 / 40000 : ℝ) * ((-((2 * (1 : ℝ) * x)))) ^ 2 + (1 / 20000 : ℝ) * x ^ 2 + (1 / 30000 : ℝ) * x ^ 4 + ((1 / 24 : ℝ) + (1 / 120000 : ℝ)) * ((-((2 * (1 : ℝ) * x)))) ^ 2 * x ^ 2 + (1 / 96 : ℝ) * x ^ 6) + (((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x))) * (-(349 / 10000 : ℝ) * x - (4997 / 5000 : ℝ) / 2 * x ^ 2 + (349 / 10000 : ℝ) / 6 * x ^ 3) + (3 / 40000 : ℝ) * (((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x)))) ^ 2 + (1 / 20000 : ℝ) * x ^ 2 + (1 / 30000 : ℝ) * x ^ 4 + ((1 / 24 : ℝ) + (1 / 120000 : ℝ)) * (((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x)))) ^ 2 * x ^ 2 + (1 / 96 : ℝ) * x ^ 6) + (1 : ℝ) * ((1 : ℝ) * x ^ 2) + ((84085843 / 83851250 : ℝ) * (x ^ 2) + (489439 / 1554000 : ℝ) * (x ^ 3) + (-3165958951 / 6037290000 : ℝ) * (x ^ 4) + (-1 / 48 : ℝ) * (x ^ 6)) = -(1 / 50 : ℝ) * x ^ 2 := by ring
  have h_lhs : (2 * (1 : ℝ) * x) * f_b3 x = (-((2 * (1 : ℝ) * x))) * (Real.sin ((349 / 10000 : ℝ) + x) - Real.sin (349 / 10000 : ℝ)) + ((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x))) * (Real.cos ((349 / 10000 : ℝ) + x) - Real.cos (349 / 10000 : ℝ)) := by
    unfold f_b3; ring
  clear_value S W
  linarith only [h_lhs, hb1, hb2, hT_nn, h_alg]

set_option maxHeartbeats 800000 in
private lemma branch4_decay (x : ℝ) (hE : 0 ≤ (1 / 2 : ℝ) + (-1 : ℝ) * (x ^ 2)) :
    (2 * (1 : ℝ) * x) * f_b4 x + (1 : ℝ) * ((1 : ℝ) * x ^ 2) ≤ -(1 / 50 : ℝ) * x ^ 2 := by
  have hb1 := sin_diff_poly_bound (-((2 * (1 : ℝ) * x))) (349 / 10000 : ℝ) x (349 / 10000 : ℝ) (4997 / 5000 : ℝ) hs_b4 hc_b4
  have hb2 := cos_diff_poly_bound ((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x))) (349 / 10000 : ℝ) x (349 / 10000 : ℝ) (4997 / 5000 : ℝ) hs_b4 hc_b4
  let S : ℝ := (491 / 500 : ℝ) * (x + (237 / 9820 : ℝ) * (x ^ 2)) ^ 2 + (79574211 / 98200000 : ℝ) * (x ^ 2) ^ 2
  let W : ℝ := (171659517 / 335405000 : ℝ) * (x + (293064457 / 1029957102 : ℝ) * (x ^ 2) + (-77746879 / 171659517 : ℝ) * (x ^ 3)) ^ 2 + (30722356137403528 / 64772392836808125 : ℝ) * (x ^ 2 + (46458115998228375 / 245778849099228224 : ℝ) * (x ^ 3)) ^ 2 + (2463198568758634439873 / 3686682736488423360000 : ℝ) * (x ^ 3) ^ 2
  have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  have hSE : 0 ≤ S * ((1 / 2 : ℝ) + (-1 : ℝ) * (x ^ 2)) := mul_nonneg hS_nn hE
  have h_id : S * ((1 / 2 : ℝ) + (-1 : ℝ) * (x ^ 2)) + W = (84085843 / 83851250 : ℝ) * (x ^ 2) + (489439 / 1554000 : ℝ) * (x ^ 3) + (-3165958951 / 6037290000 : ℝ) * (x ^ 4) + (-1 / 48 : ℝ) * (x ^ 6) := by dsimp only [S, W]; ring
  have hT_nn : 0 ≤ (84085843 / 83851250 : ℝ) * (x ^ 2) + (489439 / 1554000 : ℝ) * (x ^ 3) + (-3165958951 / 6037290000 : ℝ) * (x ^ 4) + (-1 / 48 : ℝ) * (x ^ 6) := by rw [← h_id]; exact add_nonneg hSE hW_nn
  have h_alg : ((-((2 * (1 : ℝ) * x))) * ((4997 / 5000 : ℝ) * x - (349 / 10000 : ℝ) / 2 * x ^ 2 - (4997 / 5000 : ℝ) / 6 * x ^ 3) + (3 / 40000 : ℝ) * ((-((2 * (1 : ℝ) * x)))) ^ 2 + (1 / 20000 : ℝ) * x ^ 2 + (1 / 30000 : ℝ) * x ^ 4 + ((1 / 24 : ℝ) + (1 / 120000 : ℝ)) * ((-((2 * (1 : ℝ) * x)))) ^ 2 * x ^ 2 + (1 / 96 : ℝ) * x ^ 6) + (((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x))) * (-(349 / 10000 : ℝ) * x - (4997 / 5000 : ℝ) / 2 * x ^ 2 + (349 / 10000 : ℝ) / 6 * x ^ 3) + (3 / 40000 : ℝ) * (((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x)))) ^ 2 + (1 / 20000 : ℝ) * x ^ 2 + (1 / 30000 : ℝ) * x ^ 4 + ((1 / 24 : ℝ) + (1 / 120000 : ℝ)) * (((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x)))) ^ 2 * x ^ 2 + (1 / 96 : ℝ) * x ^ 6) + (1 : ℝ) * ((1 : ℝ) * x ^ 2) + ((84085843 / 83851250 : ℝ) * (x ^ 2) + (489439 / 1554000 : ℝ) * (x ^ 3) + (-3165958951 / 6037290000 : ℝ) * (x ^ 4) + (-1 / 48 : ℝ) * (x ^ 6)) = -(1 / 50 : ℝ) * x ^ 2 := by ring
  have h_lhs : (2 * (1 : ℝ) * x) * f_b4 x = (-((2 * (1 : ℝ) * x))) * (Real.sin ((349 / 10000 : ℝ) + x) - Real.sin (349 / 10000 : ℝ)) + ((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x))) * (Real.cos ((349 / 10000 : ℝ) + x) - Real.cos (349 / 10000 : ℝ)) := by
    unfold f_b4; ring
  clear_value S W
  linarith only [h_lhs, hb1, hb2, hT_nn, h_alg]

set_option maxHeartbeats 800000 in
private lemma branch5_decay (x : ℝ) (hE : 0 ≤ (1 / 2 : ℝ) + (-1 : ℝ) * (x ^ 2)) :
    (2 * (1 : ℝ) * x) * f_b5 x + (1 : ℝ) * ((1 : ℝ) * x ^ 2) ≤ -(1 / 50 : ℝ) * x ^ 2 := by
  have hb1 := sin_diff_poly_bound (-((2 * (1 : ℝ) * x))) (347 / 5000 : ℝ) x (693 / 10000 : ℝ) (1247 / 1250 : ℝ) hs_b5 hc_b5
  have hb2 := cos_diff_poly_bound ((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x))) (347 / 5000 : ℝ) x (693 / 10000 : ℝ) (1247 / 1250 : ℝ) hs_b5 hc_b5
  let S : ℝ := (2513 / 2500 : ℝ) * (x + (7 / 359 : ℝ) * (x ^ 2)) ^ 2 + (726273 / 897500 : ℝ) * (x ^ 2) ^ 2
  let W : ℝ := (104783639 / 201243000 : ℝ) * (x + (523884221 / 2095672780 : ℝ) * (x ^ 2) + (-222977244 / 523918195 : ℝ) * (x ^ 3)) ^ 2 + (12228256168454431277 / 25304368635932400000 : ℝ) * (x ^ 2 + (1897736742548278128 / 12228256168454431277 : ℝ) * (x ^ 3)) ^ 2 + (250489394576028280773763 / 366847685053632938310000 : ℝ) * (x ^ 3) ^ 2
  have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  have hSE : 0 ≤ S * ((1 / 2 : ℝ) + (-1 : ℝ) * (x ^ 2)) := mul_nonneg hS_nn hE
  have h_id : S * ((1 / 2 : ℝ) + (-1 : ℝ) * (x ^ 2)) + W = (514820927 / 503107500 : ℝ) * (x ^ 2) + (2175011 / 7770000 : ℝ) * (x ^ 3) + (-3186570689 / 6037290000 : ℝ) * (x ^ 4) + (-1 / 48 : ℝ) * (x ^ 6) := by dsimp only [S, W]; ring
  have hT_nn : 0 ≤ (514820927 / 503107500 : ℝ) * (x ^ 2) + (2175011 / 7770000 : ℝ) * (x ^ 3) + (-3186570689 / 6037290000 : ℝ) * (x ^ 4) + (-1 / 48 : ℝ) * (x ^ 6) := by rw [← h_id]; exact add_nonneg hSE hW_nn
  have h_alg : ((-((2 * (1 : ℝ) * x))) * ((1247 / 1250 : ℝ) * x - (693 / 10000 : ℝ) / 2 * x ^ 2 - (1247 / 1250 : ℝ) / 6 * x ^ 3) + (3 / 40000 : ℝ) * ((-((2 * (1 : ℝ) * x)))) ^ 2 + (1 / 20000 : ℝ) * x ^ 2 + (1 / 30000 : ℝ) * x ^ 4 + ((1 / 24 : ℝ) + (1 / 120000 : ℝ)) * ((-((2 * (1 : ℝ) * x)))) ^ 2 * x ^ 2 + (1 / 96 : ℝ) * x ^ 6) + (((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x))) * (-(693 / 10000 : ℝ) * x - (1247 / 1250 : ℝ) / 2 * x ^ 2 + (693 / 10000 : ℝ) / 6 * x ^ 3) + (3 / 40000 : ℝ) * (((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x)))) ^ 2 + (1 / 20000 : ℝ) * x ^ 2 + (1 / 30000 : ℝ) * x ^ 4 + ((1 / 24 : ℝ) + (1 / 120000 : ℝ)) * (((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x)))) ^ 2 * x ^ 2 + (1 / 96 : ℝ) * x ^ 6) + (1 : ℝ) * ((1 : ℝ) * x ^ 2) + ((514820927 / 503107500 : ℝ) * (x ^ 2) + (2175011 / 7770000 : ℝ) * (x ^ 3) + (-3186570689 / 6037290000 : ℝ) * (x ^ 4) + (-1 / 48 : ℝ) * (x ^ 6)) = -(1 / 50 : ℝ) * x ^ 2 := by ring
  have h_lhs : (2 * (1 : ℝ) * x) * f_b5 x = (-((2 * (1 : ℝ) * x))) * (Real.sin ((347 / 5000 : ℝ) + x) - Real.sin (347 / 5000 : ℝ)) + ((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x))) * (Real.cos ((347 / 5000 : ℝ) + x) - Real.cos (347 / 5000 : ℝ)) := by
    unfold f_b5; ring
  clear_value S W
  linarith only [h_lhs, hb1, hb2, hT_nn, h_alg]

set_option maxHeartbeats 800000 in
private lemma branch6_decay (x : ℝ) (hE : 0 ≤ (1 / 2 : ℝ) + (-1 : ℝ) * (x ^ 2)) :
    (2 * (1 : ℝ) * x) * f_b6 x + (1 : ℝ) * ((1 : ℝ) * x ^ 2) ≤ -(1 / 50 : ℝ) * x ^ 2 := by
  have hb1 := sin_diff_poly_bound (-((2 * (1 : ℝ) * x))) (261 / 5000 : ℝ) x (261 / 5000 : ℝ) (4993 / 5000 : ℝ) hs_b6 hc_b6
  have hb2 := cos_diff_poly_bound ((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x))) (261 / 5000 : ℝ) x (261 / 5000 : ℝ) (4993 / 5000 : ℝ) hs_b6 hc_b6
  let S : ℝ := (9887 / 10000 : ℝ) * (x + (194 / 9887 : ℝ) * (x ^ 2)) ^ 2 + (16094441 / 19774000 : ℝ) * (x ^ 2) ^ 2
  let W : ℝ := (2088741163 / 4024860000 : ℝ) * (x + (559403740 / 2088741163 : ℝ) * (x ^ 2) + (-926522772 / 2088741163 : ℝ) * (x ^ 3)) ^ 2 + (12069956708170110467 / 25220672271936540000 : ℝ) * (x ^ 2 + (2044181953631470716 / 12069956708170110467 : ℝ) * (x ^ 3)) ^ 2 + (61342021179635422044697 / 90524675311275828502500 : ℝ) * (x ^ 3) ^ 2
  have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  have hSE : 0 ≤ S * ((1 / 2 : ℝ) + (-1 : ℝ) * (x ^ 2)) := mul_nonneg hS_nn hE
  have h_id : S * ((1 / 2 : ℝ) + (-1 : ℝ) * (x ^ 2)) + W = (254901919 / 251553750 : ℝ) * (x ^ 2) + (1155299 / 3885000 : ℝ) * (x ^ 3) + (-3176536511 / 6037290000 : ℝ) * (x ^ 4) + (-1 / 48 : ℝ) * (x ^ 6) := by dsimp only [S, W]; ring
  have hT_nn : 0 ≤ (254901919 / 251553750 : ℝ) * (x ^ 2) + (1155299 / 3885000 : ℝ) * (x ^ 3) + (-3176536511 / 6037290000 : ℝ) * (x ^ 4) + (-1 / 48 : ℝ) * (x ^ 6) := by rw [← h_id]; exact add_nonneg hSE hW_nn
  have h_alg : ((-((2 * (1 : ℝ) * x))) * ((4993 / 5000 : ℝ) * x - (261 / 5000 : ℝ) / 2 * x ^ 2 - (4993 / 5000 : ℝ) / 6 * x ^ 3) + (3 / 40000 : ℝ) * ((-((2 * (1 : ℝ) * x)))) ^ 2 + (1 / 20000 : ℝ) * x ^ 2 + (1 / 30000 : ℝ) * x ^ 4 + ((1 / 24 : ℝ) + (1 / 120000 : ℝ)) * ((-((2 * (1 : ℝ) * x)))) ^ 2 * x ^ 2 + (1 / 96 : ℝ) * x ^ 6) + (((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x))) * (-(261 / 5000 : ℝ) * x - (4993 / 5000 : ℝ) / 2 * x ^ 2 + (261 / 5000 : ℝ) / 6 * x ^ 3) + (3 / 40000 : ℝ) * (((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x)))) ^ 2 + (1 / 20000 : ℝ) * x ^ 2 + (1 / 30000 : ℝ) * x ^ 4 + ((1 / 24 : ℝ) + (1 / 120000 : ℝ)) * (((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x)))) ^ 2 * x ^ 2 + (1 / 96 : ℝ) * x ^ 6) + (1 : ℝ) * ((1 : ℝ) * x ^ 2) + ((254901919 / 251553750 : ℝ) * (x ^ 2) + (1155299 / 3885000 : ℝ) * (x ^ 3) + (-3176536511 / 6037290000 : ℝ) * (x ^ 4) + (-1 / 48 : ℝ) * (x ^ 6)) = -(1 / 50 : ℝ) * x ^ 2 := by ring
  have h_lhs : (2 * (1 : ℝ) * x) * f_b6 x = (-((2 * (1 : ℝ) * x))) * (Real.sin ((261 / 5000 : ℝ) + x) - Real.sin (261 / 5000 : ℝ)) + ((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x))) * (Real.cos ((261 / 5000 : ℝ) + x) - Real.cos (261 / 5000 : ℝ)) := by
    unfold f_b6; ring
  clear_value S W
  linarith only [h_lhs, hb1, hb2, hT_nn, h_alg]

set_option maxHeartbeats 800000 in
private lemma branch7_decay (x : ℝ) (hE : 0 ≤ (1 / 2 : ℝ) + (-1 : ℝ) * (x ^ 2)) :
    (2 * (1 : ℝ) * x) * f_b7 x + (1 : ℝ) * ((1 : ℝ) * x ^ 2) ≤ -(1 / 50 : ℝ) * x ^ 2 := by
  have hb1 := sin_diff_poly_bound (-((2 * (1 : ℝ) * x))) (261 / 5000 : ℝ) x (261 / 5000 : ℝ) (4993 / 5000 : ℝ) hs_b7 hc_b7
  have hb2 := cos_diff_poly_bound ((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x))) (261 / 5000 : ℝ) x (261 / 5000 : ℝ) (4993 / 5000 : ℝ) hs_b7 hc_b7
  let S : ℝ := (9887 / 10000 : ℝ) * (x + (194 / 9887 : ℝ) * (x ^ 2)) ^ 2 + (16094441 / 19774000 : ℝ) * (x ^ 2) ^ 2
  let W : ℝ := (2088741163 / 4024860000 : ℝ) * (x + (559403740 / 2088741163 : ℝ) * (x ^ 2) + (-926522772 / 2088741163 : ℝ) * (x ^ 3)) ^ 2 + (12069956708170110467 / 25220672271936540000 : ℝ) * (x ^ 2 + (2044181953631470716 / 12069956708170110467 : ℝ) * (x ^ 3)) ^ 2 + (61342021179635422044697 / 90524675311275828502500 : ℝ) * (x ^ 3) ^ 2
  have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  have hSE : 0 ≤ S * ((1 / 2 : ℝ) + (-1 : ℝ) * (x ^ 2)) := mul_nonneg hS_nn hE
  have h_id : S * ((1 / 2 : ℝ) + (-1 : ℝ) * (x ^ 2)) + W = (254901919 / 251553750 : ℝ) * (x ^ 2) + (1155299 / 3885000 : ℝ) * (x ^ 3) + (-3176536511 / 6037290000 : ℝ) * (x ^ 4) + (-1 / 48 : ℝ) * (x ^ 6) := by dsimp only [S, W]; ring
  have hT_nn : 0 ≤ (254901919 / 251553750 : ℝ) * (x ^ 2) + (1155299 / 3885000 : ℝ) * (x ^ 3) + (-3176536511 / 6037290000 : ℝ) * (x ^ 4) + (-1 / 48 : ℝ) * (x ^ 6) := by rw [← h_id]; exact add_nonneg hSE hW_nn
  have h_alg : ((-((2 * (1 : ℝ) * x))) * ((4993 / 5000 : ℝ) * x - (261 / 5000 : ℝ) / 2 * x ^ 2 - (4993 / 5000 : ℝ) / 6 * x ^ 3) + (3 / 40000 : ℝ) * ((-((2 * (1 : ℝ) * x)))) ^ 2 + (1 / 20000 : ℝ) * x ^ 2 + (1 / 30000 : ℝ) * x ^ 4 + ((1 / 24 : ℝ) + (1 / 120000 : ℝ)) * ((-((2 * (1 : ℝ) * x)))) ^ 2 * x ^ 2 + (1 / 96 : ℝ) * x ^ 6) + (((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x))) * (-(261 / 5000 : ℝ) * x - (4993 / 5000 : ℝ) / 2 * x ^ 2 + (261 / 5000 : ℝ) / 6 * x ^ 3) + (3 / 40000 : ℝ) * (((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x)))) ^ 2 + (1 / 20000 : ℝ) * x ^ 2 + (1 / 30000 : ℝ) * x ^ 4 + ((1 / 24 : ℝ) + (1 / 120000 : ℝ)) * (((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x)))) ^ 2 * x ^ 2 + (1 / 96 : ℝ) * x ^ 6) + (1 : ℝ) * ((1 : ℝ) * x ^ 2) + ((254901919 / 251553750 : ℝ) * (x ^ 2) + (1155299 / 3885000 : ℝ) * (x ^ 3) + (-3176536511 / 6037290000 : ℝ) * (x ^ 4) + (-1 / 48 : ℝ) * (x ^ 6)) = -(1 / 50 : ℝ) * x ^ 2 := by ring
  have h_lhs : (2 * (1 : ℝ) * x) * f_b7 x = (-((2 * (1 : ℝ) * x))) * (Real.sin ((261 / 5000 : ℝ) + x) - Real.sin (261 / 5000 : ℝ)) + ((272 / 777 : ℝ) * ((2 * (1 : ℝ) * x))) * (Real.cos ((261 / 5000 : ℝ) + x) - Real.cos (261 / 5000 : ℝ)) := by
    unfold f_b7; ring
  clear_value S W
  linarith only [h_lhs, hb1, hb2, hT_nn, h_alg]

/-! ### Region facts -/

lemma omega_net_denom_bounds (e : RD) (h : inOmegaNet e) :
    (1 / 5 : ℝ) ≤ L_net e ∧ L_net e ≤ (5 / 2 : ℝ) := by
  have hE : 0 ≤ E_net e := h
  unfold E_net L_net N_net at hE
  have hq : 0 ≤ (1 / 5 : ℝ) + (-2 / 5 : ℝ) * (e 0) + (-1 : ℝ) * ((e 0) ^ 2) := by linarith [sq_nonneg (e 1), sq_nonneg (e 2), sq_nonneg (e 3), sq_nonneg (e 4), sq_nonneg (e 5), sq_nonneg (e 6), sq_nonneg (e 7)]
  unfold L_net
  constructor <;> nlinarith [sq_nonneg (e 0 - (2 / 5 : ℝ)), sq_nonneg (e 0 - (-3 / 4 : ℝ))]

private lemma sumsq_net (e : RD) : (∑ i : Fin 8, (e i) ^ 2) = (e 0) ^ 2 + (e 1) ^ 2 + (e 2) ^ 2 + (e 3) ^ 2 + (e 4) ^ 2 + (e 5) ^ 2 + (e 6) ^ 2 + (e 7) ^ 2 := by
  rw [Fin.sum_univ_eight]

/-! ### Derivative of `V_net` along trajectories of `f_net` -/

theorem V_net_hasDerivAt {φ : ℝ → RD} {t : ℝ} (hL : 0 < L_net (φ t))
    (h_ode : ∀ i : Fin 8, HasDerivAt (fun s => φ s i) (f_net (φ t) i) t) :
    HasDerivAt (fun s => V_net (φ s)) (Vdot_net (φ t)) t := by
  have hN : HasDerivAt (fun s => N_net (φ s)) (Ndot_net (φ t)) t := by
    unfold N_net Ndot_net
    have h0 := ((h_ode 0).pow 2).const_mul (1 : ℝ)
    have h1 := ((h_ode 1).pow 2).const_mul (1 : ℝ)
    have h2 := ((h_ode 2).pow 2).const_mul (1 : ℝ)
    have h3 := ((h_ode 3).pow 2).const_mul (1 : ℝ)
    have h4 := ((h_ode 4).pow 2).const_mul (1 : ℝ)
    have h5 := ((h_ode 5).pow 2).const_mul (1 : ℝ)
    have h6 := ((h_ode 6).pow 2).const_mul (1 : ℝ)
    have h7 := ((h_ode 7).pow 2).const_mul (1 : ℝ)
    convert (((((((h0).add h1).add h2).add h3).add h4).add h5).add h6).add h7 using 1
    ring
  have hD : HasDerivAt (fun s => L_net (φ s)) (Ldot_net (φ t)) t := by
    unfold L_net Ldot_net
    convert (hasDerivAt_const t (1 : ℝ)).sub ((h_ode 0).const_mul (2 : ℝ)) using 1; ring
  unfold V_net Vdot_net Phi_net
  exact hN.div hD (ne_of_gt hL)

/-! ### Decay of the full numerator on `Ω_c` -/

set_option maxHeartbeats 1600000 in
theorem phi_net_le_neg_decay (e : RD) (h : inOmegaNet e) :
    Phi_net e ≤ -(1 / 250 : ℝ) * (∑ i : Fin 8, (e i) ^ 2) := by
  have hL_ge := (omega_net_denom_bounds e h).1
  have hL_pos : 0 < L_net e := by linarith
  have hE : 0 ≤ E_net e := h
  have hE0 : 0 ≤ (1 / 5 : ℝ) + (-2 / 5 : ℝ) * (e 0) + (-1 : ℝ) * ((e 0) ^ 2) := by
    unfold E_net L_net N_net at hE; linarith [sq_nonneg (e 1), sq_nonneg (e 2), sq_nonneg (e 3), sq_nonneg (e 4), sq_nonneg (e 5), sq_nonneg (e 6), sq_nonneg (e 7)]
  have hst : ((2 : ℝ) * f_b0 (e 0)) ≤ (1 : ℝ) * L_net e := by
    have := star_coupling (e 0) hE0
    unfold L_net; linarith
  have hh := head_decay (e 0) hE0
  have hE1 : 0 ≤ (1 / 2 : ℝ) + (-1 : ℝ) * ((e 1) ^ 2) := by
    have hLl := (omega_net_denom_bounds e h).2
    unfold E_net L_net N_net at hE; unfold L_net at hLl; linarith [sq_nonneg (e 0), sq_nonneg (e 2), sq_nonneg (e 3), sq_nonneg (e 4), sq_nonneg (e 5), sq_nonneg (e 6), sq_nonneg (e 7)]
  have hb1 := branch1_decay (e 1) hE1
  have ht1 : L_net e * (2 * (1 : ℝ) * e 1 * f_b1 (e 1)) + ((2 : ℝ) * f_b0 (e 0)) * ((1 : ℝ) * (e 1) ^ 2) ≤
      (1 / 5 : ℝ) * (-(1 / 50 : ℝ) * (e 1) ^ 2) := by
    have h1 : ((2 : ℝ) * f_b0 (e 0)) * ((1 : ℝ) * (e 1) ^ 2) ≤ ((1 : ℝ) * L_net e) * ((1 : ℝ) * (e 1) ^ 2) :=
      mul_le_mul_of_nonneg_right hst (by positivity)
    have h2 : L_net e * ((2 * (1 : ℝ) * e 1) * f_b1 (e 1) + (1 : ℝ) * ((1 : ℝ) * (e 1) ^ 2)) ≤
        L_net e * (-(1 / 50 : ℝ) * (e 1) ^ 2) := mul_le_mul_of_nonneg_left hb1 hL_pos.le
    have h3 : L_net e * (-(1 / 50 : ℝ) * (e 1) ^ 2) ≤ (1 / 5 : ℝ) * (-(1 / 50 : ℝ) * (e 1) ^ 2) :=
      mul_le_mul_of_nonpos_right hL_ge (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
    linarith [h1, h2, h3]
  have hE2 : 0 ≤ (1 / 2 : ℝ) + (-1 : ℝ) * ((e 2) ^ 2) := by
    have hLl := (omega_net_denom_bounds e h).2
    unfold E_net L_net N_net at hE; unfold L_net at hLl; linarith [sq_nonneg (e 0), sq_nonneg (e 1), sq_nonneg (e 3), sq_nonneg (e 4), sq_nonneg (e 5), sq_nonneg (e 6), sq_nonneg (e 7)]
  have hb2 := branch2_decay (e 2) hE2
  have ht2 : L_net e * (2 * (1 : ℝ) * e 2 * f_b2 (e 2)) + ((2 : ℝ) * f_b0 (e 0)) * ((1 : ℝ) * (e 2) ^ 2) ≤
      (1 / 5 : ℝ) * (-(1 / 50 : ℝ) * (e 2) ^ 2) := by
    have h1 : ((2 : ℝ) * f_b0 (e 0)) * ((1 : ℝ) * (e 2) ^ 2) ≤ ((1 : ℝ) * L_net e) * ((1 : ℝ) * (e 2) ^ 2) :=
      mul_le_mul_of_nonneg_right hst (by positivity)
    have h2 : L_net e * ((2 * (1 : ℝ) * e 2) * f_b2 (e 2) + (1 : ℝ) * ((1 : ℝ) * (e 2) ^ 2)) ≤
        L_net e * (-(1 / 50 : ℝ) * (e 2) ^ 2) := mul_le_mul_of_nonneg_left hb2 hL_pos.le
    have h3 : L_net e * (-(1 / 50 : ℝ) * (e 2) ^ 2) ≤ (1 / 5 : ℝ) * (-(1 / 50 : ℝ) * (e 2) ^ 2) :=
      mul_le_mul_of_nonpos_right hL_ge (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
    linarith [h1, h2, h3]
  have hE3 : 0 ≤ (1 / 2 : ℝ) + (-1 : ℝ) * ((e 3) ^ 2) := by
    have hLl := (omega_net_denom_bounds e h).2
    unfold E_net L_net N_net at hE; unfold L_net at hLl; linarith [sq_nonneg (e 0), sq_nonneg (e 1), sq_nonneg (e 2), sq_nonneg (e 4), sq_nonneg (e 5), sq_nonneg (e 6), sq_nonneg (e 7)]
  have hb3 := branch3_decay (e 3) hE3
  have ht3 : L_net e * (2 * (1 : ℝ) * e 3 * f_b3 (e 3)) + ((2 : ℝ) * f_b0 (e 0)) * ((1 : ℝ) * (e 3) ^ 2) ≤
      (1 / 5 : ℝ) * (-(1 / 50 : ℝ) * (e 3) ^ 2) := by
    have h1 : ((2 : ℝ) * f_b0 (e 0)) * ((1 : ℝ) * (e 3) ^ 2) ≤ ((1 : ℝ) * L_net e) * ((1 : ℝ) * (e 3) ^ 2) :=
      mul_le_mul_of_nonneg_right hst (by positivity)
    have h2 : L_net e * ((2 * (1 : ℝ) * e 3) * f_b3 (e 3) + (1 : ℝ) * ((1 : ℝ) * (e 3) ^ 2)) ≤
        L_net e * (-(1 / 50 : ℝ) * (e 3) ^ 2) := mul_le_mul_of_nonneg_left hb3 hL_pos.le
    have h3 : L_net e * (-(1 / 50 : ℝ) * (e 3) ^ 2) ≤ (1 / 5 : ℝ) * (-(1 / 50 : ℝ) * (e 3) ^ 2) :=
      mul_le_mul_of_nonpos_right hL_ge (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
    linarith [h1, h2, h3]
  have hE4 : 0 ≤ (1 / 2 : ℝ) + (-1 : ℝ) * ((e 4) ^ 2) := by
    have hLl := (omega_net_denom_bounds e h).2
    unfold E_net L_net N_net at hE; unfold L_net at hLl; linarith [sq_nonneg (e 0), sq_nonneg (e 1), sq_nonneg (e 2), sq_nonneg (e 3), sq_nonneg (e 5), sq_nonneg (e 6), sq_nonneg (e 7)]
  have hb4 := branch4_decay (e 4) hE4
  have ht4 : L_net e * (2 * (1 : ℝ) * e 4 * f_b4 (e 4)) + ((2 : ℝ) * f_b0 (e 0)) * ((1 : ℝ) * (e 4) ^ 2) ≤
      (1 / 5 : ℝ) * (-(1 / 50 : ℝ) * (e 4) ^ 2) := by
    have h1 : ((2 : ℝ) * f_b0 (e 0)) * ((1 : ℝ) * (e 4) ^ 2) ≤ ((1 : ℝ) * L_net e) * ((1 : ℝ) * (e 4) ^ 2) :=
      mul_le_mul_of_nonneg_right hst (by positivity)
    have h2 : L_net e * ((2 * (1 : ℝ) * e 4) * f_b4 (e 4) + (1 : ℝ) * ((1 : ℝ) * (e 4) ^ 2)) ≤
        L_net e * (-(1 / 50 : ℝ) * (e 4) ^ 2) := mul_le_mul_of_nonneg_left hb4 hL_pos.le
    have h3 : L_net e * (-(1 / 50 : ℝ) * (e 4) ^ 2) ≤ (1 / 5 : ℝ) * (-(1 / 50 : ℝ) * (e 4) ^ 2) :=
      mul_le_mul_of_nonpos_right hL_ge (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
    linarith [h1, h2, h3]
  have hE5 : 0 ≤ (1 / 2 : ℝ) + (-1 : ℝ) * ((e 5) ^ 2) := by
    have hLl := (omega_net_denom_bounds e h).2
    unfold E_net L_net N_net at hE; unfold L_net at hLl; linarith [sq_nonneg (e 0), sq_nonneg (e 1), sq_nonneg (e 2), sq_nonneg (e 3), sq_nonneg (e 4), sq_nonneg (e 6), sq_nonneg (e 7)]
  have hb5 := branch5_decay (e 5) hE5
  have ht5 : L_net e * (2 * (1 : ℝ) * e 5 * f_b5 (e 5)) + ((2 : ℝ) * f_b0 (e 0)) * ((1 : ℝ) * (e 5) ^ 2) ≤
      (1 / 5 : ℝ) * (-(1 / 50 : ℝ) * (e 5) ^ 2) := by
    have h1 : ((2 : ℝ) * f_b0 (e 0)) * ((1 : ℝ) * (e 5) ^ 2) ≤ ((1 : ℝ) * L_net e) * ((1 : ℝ) * (e 5) ^ 2) :=
      mul_le_mul_of_nonneg_right hst (by positivity)
    have h2 : L_net e * ((2 * (1 : ℝ) * e 5) * f_b5 (e 5) + (1 : ℝ) * ((1 : ℝ) * (e 5) ^ 2)) ≤
        L_net e * (-(1 / 50 : ℝ) * (e 5) ^ 2) := mul_le_mul_of_nonneg_left hb5 hL_pos.le
    have h3 : L_net e * (-(1 / 50 : ℝ) * (e 5) ^ 2) ≤ (1 / 5 : ℝ) * (-(1 / 50 : ℝ) * (e 5) ^ 2) :=
      mul_le_mul_of_nonpos_right hL_ge (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
    linarith [h1, h2, h3]
  have hE6 : 0 ≤ (1 / 2 : ℝ) + (-1 : ℝ) * ((e 6) ^ 2) := by
    have hLl := (omega_net_denom_bounds e h).2
    unfold E_net L_net N_net at hE; unfold L_net at hLl; linarith [sq_nonneg (e 0), sq_nonneg (e 1), sq_nonneg (e 2), sq_nonneg (e 3), sq_nonneg (e 4), sq_nonneg (e 5), sq_nonneg (e 7)]
  have hb6 := branch6_decay (e 6) hE6
  have ht6 : L_net e * (2 * (1 : ℝ) * e 6 * f_b6 (e 6)) + ((2 : ℝ) * f_b0 (e 0)) * ((1 : ℝ) * (e 6) ^ 2) ≤
      (1 / 5 : ℝ) * (-(1 / 50 : ℝ) * (e 6) ^ 2) := by
    have h1 : ((2 : ℝ) * f_b0 (e 0)) * ((1 : ℝ) * (e 6) ^ 2) ≤ ((1 : ℝ) * L_net e) * ((1 : ℝ) * (e 6) ^ 2) :=
      mul_le_mul_of_nonneg_right hst (by positivity)
    have h2 : L_net e * ((2 * (1 : ℝ) * e 6) * f_b6 (e 6) + (1 : ℝ) * ((1 : ℝ) * (e 6) ^ 2)) ≤
        L_net e * (-(1 / 50 : ℝ) * (e 6) ^ 2) := mul_le_mul_of_nonneg_left hb6 hL_pos.le
    have h3 : L_net e * (-(1 / 50 : ℝ) * (e 6) ^ 2) ≤ (1 / 5 : ℝ) * (-(1 / 50 : ℝ) * (e 6) ^ 2) :=
      mul_le_mul_of_nonpos_right hL_ge (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
    linarith [h1, h2, h3]
  have hE7 : 0 ≤ (1 / 2 : ℝ) + (-1 : ℝ) * ((e 7) ^ 2) := by
    have hLl := (omega_net_denom_bounds e h).2
    unfold E_net L_net N_net at hE; unfold L_net at hLl; linarith [sq_nonneg (e 0), sq_nonneg (e 1), sq_nonneg (e 2), sq_nonneg (e 3), sq_nonneg (e 4), sq_nonneg (e 5), sq_nonneg (e 6)]
  have hb7 := branch7_decay (e 7) hE7
  have ht7 : L_net e * (2 * (1 : ℝ) * e 7 * f_b7 (e 7)) + ((2 : ℝ) * f_b0 (e 0)) * ((1 : ℝ) * (e 7) ^ 2) ≤
      (1 / 5 : ℝ) * (-(1 / 50 : ℝ) * (e 7) ^ 2) := by
    have h1 : ((2 : ℝ) * f_b0 (e 0)) * ((1 : ℝ) * (e 7) ^ 2) ≤ ((1 : ℝ) * L_net e) * ((1 : ℝ) * (e 7) ^ 2) :=
      mul_le_mul_of_nonneg_right hst (by positivity)
    have h2 : L_net e * ((2 * (1 : ℝ) * e 7) * f_b7 (e 7) + (1 : ℝ) * ((1 : ℝ) * (e 7) ^ 2)) ≤
        L_net e * (-(1 / 50 : ℝ) * (e 7) ^ 2) := mul_le_mul_of_nonneg_left hb7 hL_pos.le
    have h3 : L_net e * (-(1 / 50 : ℝ) * (e 7) ^ 2) ≤ (1 / 5 : ℝ) * (-(1 / 50 : ℝ) * (e 7) ^ 2) :=
      mul_le_mul_of_nonpos_right hL_ge (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
    linarith [h1, h2, h3]
  have hsplit : Phi_net e =
      (2 * (1 : ℝ) * e 0 - (2 : ℝ) * (e 0) ^ 2) * f_b0 (e 0) +
      (L_net e * (2 * (1 : ℝ) * e 1 * f_b1 (e 1)) + ((2 : ℝ) * f_b0 (e 0)) * ((1 : ℝ) * (e 1) ^ 2)) +
      (L_net e * (2 * (1 : ℝ) * e 2 * f_b2 (e 2)) + ((2 : ℝ) * f_b0 (e 0)) * ((1 : ℝ) * (e 2) ^ 2)) +
      (L_net e * (2 * (1 : ℝ) * e 3 * f_b3 (e 3)) + ((2 : ℝ) * f_b0 (e 0)) * ((1 : ℝ) * (e 3) ^ 2)) +
      (L_net e * (2 * (1 : ℝ) * e 4 * f_b4 (e 4)) + ((2 : ℝ) * f_b0 (e 0)) * ((1 : ℝ) * (e 4) ^ 2)) +
      (L_net e * (2 * (1 : ℝ) * e 5 * f_b5 (e 5)) + ((2 : ℝ) * f_b0 (e 0)) * ((1 : ℝ) * (e 5) ^ 2)) +
      (L_net e * (2 * (1 : ℝ) * e 6 * f_b6 (e 6)) + ((2 : ℝ) * f_b0 (e 0)) * ((1 : ℝ) * (e 6) ^ 2)) +
      (L_net e * (2 * (1 : ℝ) * e 7 * f_b7 (e 7)) + ((2 : ℝ) * f_b0 (e 0)) * ((1 : ℝ) * (e 7) ^ 2)) := by
    unfold Phi_net Ndot_net Ldot_net N_net
    simp only [f_net_0, f_net_1, f_net_2, f_net_3, f_net_4, f_net_5, f_net_6, f_net_7]
    unfold L_net; ring
  rw [hsplit, sumsq_net]
  linarith [hh, ht1, ht2, ht3, ht4, ht5, ht6, ht7, sq_nonneg (e 0), sq_nonneg (e 1), sq_nonneg (e 2), sq_nonneg (e 3), sq_nonneg (e 4), sq_nonneg (e 5), sq_nonneg (e 6), sq_nonneg (e 7)]

/-! ### Region of attraction for the model ODE -/

theorem omega_net_iff_sublevel (e : RD) : inOmegaNet e ↔ 0 < L_net e ∧ V_net e ≤ (1 / 5 : ℝ) := by
  constructor
  · intro h
    have hL : 0 < L_net e := by have := (omega_net_denom_bounds e h).1; linarith
    refine ⟨hL, ?_⟩
    unfold V_net; rw [div_le_iff₀ hL]
    unfold inOmegaNet E_net at h; linarith
  · rintro ⟨hL, hV⟩
    unfold V_net at hV; rw [div_le_iff₀ hL] at hV
    unfold inOmegaNet E_net; linarith

theorem vdot_net_le_neg_decay (e : RD) (h : inOmegaNet e) :
    Vdot_net e ≤ -(2 / 3125 : ℝ) * (∑ i : Fin 8, (e i) ^ 2) := by
  have hb := omega_net_denom_bounds e h
  have hL_pos : 0 < L_net e := by linarith [hb.1]
  have hL_sq_pos : 0 < (L_net e) ^ 2 := by positivity
  have hL_sq_le : (L_net e) ^ 2 ≤ (25 / 4 : ℝ) := by nlinarith [hb.1, hb.2]
  have hPhi := phi_net_le_neg_decay e h
  have hsum_nn : 0 ≤ ∑ i : Fin 8, (e i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  unfold Vdot_net; rw [div_le_iff₀ hL_sq_pos]
  nlinarith [mul_nonneg (sub_nonneg.2 hL_sq_le) hsum_nn]

theorem auto_net_roa_theorem
    (φ : ℝ → RD)
    (h_cont : Continuous φ)
    (h_ode : ∀ t, 0 ≤ t → inOmegaNet (φ t) → ∀ i : Fin 8, HasDerivAt (fun s => φ s i) (f_net (φ t) i) t)
    (h0 : inOmegaNet (φ 0)) :
    (∀ t, 0 ≤ t → inOmegaNet (φ t)) ∧ Tendsto φ atTop (nhds 0) := by
  have hL_cont : Continuous L_net := by
    unfold L_net; exact continuous_const.sub (continuous_const.mul (continuous_apply 0))
  have hN_cont : Continuous N_net := by
    unfold N_net; fun_prop
  have h_closed : IsClosed {e : RD | inOmegaNet e} := by
    have hc : Continuous E_net := by unfold E_net; exact (continuous_const.mul hL_cont).sub hN_cont
    exact isClosed_le continuous_const hc
  have hV_cont : ContinuousOn V_net {e : RD | 0 < L_net e} :=
    hN_cont.continuousOn.div hL_cont.continuousOn (fun _ hp => ne_of_gt hp)
  have h_lo : ∀ e : RD, inOmegaNet e → (2 / 5 : ℝ) * (∑ i : Fin 8, (e i) ^ 2) ≤ V_net e := by
    intro e he
    have hb := omega_net_denom_bounds e he
    have hL_pos : 0 < L_net e := by linarith [hb.1]
    have hN_ge : (∑ i : Fin 8, (e i) ^ 2) ≤ N_net e := by
      rw [sumsq_net]; unfold N_net; nlinarith [sq_nonneg (e 0), sq_nonneg (e 1), sq_nonneg (e 2), sq_nonneg (e 3), sq_nonneg (e 4), sq_nonneg (e 5), sq_nonneg (e 6), sq_nonneg (e 7)]
    unfold V_net; rw [le_div_iff₀ hL_pos]
    have hsum_nn : 0 ≤ ∑ i : Fin 8, (e i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    nlinarith [hb.2]
  have h_hi : ∀ e : RD, inOmegaNet e → V_net e ≤ (5 : ℝ) * (∑ i : Fin 8, (e i) ^ 2) := by
    intro e he
    have hb := omega_net_denom_bounds e he
    have hL_pos : 0 < L_net e := by linarith [hb.1]
    have hN_le : N_net e ≤ (1 : ℝ) * (∑ i : Fin 8, (e i) ^ 2) := by
      rw [sumsq_net]; unfold N_net; nlinarith [sq_nonneg (e 0), sq_nonneg (e 1), sq_nonneg (e 2), sq_nonneg (e 3), sq_nonneg (e 4), sq_nonneg (e 5), sq_nonneg (e 6), sq_nonneg (e 7)]
    have hN_nn : 0 ≤ N_net e := by unfold N_net; positivity
    unfold V_net; rw [div_le_iff₀ hL_pos]
    have hsum_nn : 0 ≤ ∑ i : Fin 8, (e i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    nlinarith [hb.1]
  have hres := sparse_projective_roa_theorem (d := 8)
    (V := V_net) (L := L_net) (Vdot := Vdot_net) (inOmega := inOmegaNet)
    (c := (1 / 5 : ℝ)) (κ_lo := (2 / 5 : ℝ)) (κ_hi := (5 : ℝ)) (μ := (2 / 3125 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h_closed omega_net_iff_sublevel hL_cont hV_cont h_lo h_hi vdot_net_le_neg_decay
    φ h_cont (fun t ht hΩ => V_net_hasDerivAt ((omega_net_iff_sublevel _).mp hΩ).1 (h_ode t ht hΩ)) h0
  exact hres

theorem omega_net_sumsq_le (e : RD) (h : inOmegaNet e) :
    (∑ i : Fin 8, (e i) ^ 2) ≤ (1 / 2 : ℝ) := by
  have hb := omega_net_denom_bounds e h
  have hN_ge : (∑ i : Fin 8, (e i) ^ 2) ≤ N_net e := by
    rw [sumsq_net]; unfold N_net; nlinarith [sq_nonneg (e 0), sq_nonneg (e 1), sq_nonneg (e 2), sq_nonneg (e 3), sq_nonneg (e 4), sq_nonneg (e 5), sq_nonneg (e 6), sq_nonneg (e 7)]
  have hE : 0 ≤ E_net e := h
  unfold E_net at hE
  nlinarith [hb.2]

/-- **Existence.** From every point of `Ω_c` the model ODE has a solution for `t ≥ 0`; it stays
in `Ω_c` and converges to the equilibrium (Picard–Lindelöf via `TrajectoryExistence`). -/
theorem auto_net_solution_exists (x₀ : RD) (hx₀ : inOmegaNet x₀) :
    ∃ φ : ℝ → RD, φ 0 = x₀ ∧ Continuous φ ∧
      (∀ t, 0 ≤ t → HasDerivAt φ (f_net (φ t)) t) ∧
      (∀ t, 0 ≤ t → inOmegaNet (φ t)) ∧ Tendsto φ atTop (nhds 0) := by
  have hM : (0 : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
  have hf : ContDiff ℝ 1 (fun e : RD => f_net e) := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i <;> simp only [f_net, f_b0, f_b1, f_b2, f_b3, f_b4, f_b5, f_b6, f_b7] <;> fun_prop
  obtain ⟨φ, h0, hc, hφ⟩ := exists_solution_in_omega (inOmega := inOmegaNet)
    (BoxRetract.pi _ (by linarith : (0 : ℝ) ≤ (1 / 2 : ℝ) + 1)) hf
    (fun e he => mem_pi_of_sumsq_le hM (omega_net_sumsq_le e he))
    (fun ψ hψc hψd hψ0 => (auto_net_roa_theorem ψ hψc
      (fun s hs hΩ i => hasDerivAt_pi.1 (hψd s hs hΩ) i) hψ0).1)
    x₀ hx₀
  have hres := auto_net_roa_theorem φ hc (fun s hs _ i => hasDerivAt_pi.1 (hφ s hs).2 i) (h0 ▸ hx₀)
  exact ⟨φ, h0, hc, fun t ht => (hφ t ht).2, hres.1, hres.2⟩

#print axioms DroopMicrogrid.AutoChordalCert_case9_radial.V_net_hasDerivAt
#print axioms DroopMicrogrid.AutoChordalCert_case9_radial.phi_net_le_neg_decay
#print axioms DroopMicrogrid.AutoChordalCert_case9_radial.vdot_net_le_neg_decay
#print axioms DroopMicrogrid.AutoChordalCert_case9_radial.auto_net_roa_theorem
#print axioms DroopMicrogrid.AutoChordalCert_case9_radial.auto_net_solution_exists

end DroopMicrogrid.AutoChordalCert_case9_radial
