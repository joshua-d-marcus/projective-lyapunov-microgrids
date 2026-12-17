import Case9RadialAutoCert

/-!
# A boundary test for transferring the generated case9 envelope

Use examples/case9_radial.m at unit voltage, bus 1 fixed, D₂ = 1/10 and
D₃ through D₉ equal to one. The file supplies no damping. Coordinates are
child minus parent angles, offset by the centres in Case9RadialAutoCert.
Order: 1–2, 1–6, 1–7, 1–8, 1–9, 2–3, 2–4, 2–5.

This field retains both directed lossy flows at each shared bus. It is
distinct from f_net. The trajectory statement is conditional on the
instantaneous velocities. Local existence is proved below. No operational guarantee follows.
-/

namespace DroopMicrogrid.Case9Coupled

open DroopMicrogrid.AutoChordalCert_case9_radial DroopMicrogrid.SinBounds

noncomputable section

def flow (a : ℝ) : ℝ :=
  let r : ℝ := 1095 / 10000
  let x : ℝ := 3128 / 10000
  (x * Real.sin a + r * (1 - Real.cos a)) / (r ^ 2 + x ^ 2)

def hub (e : RD) : ℝ :=
  (2 / 5 - flow (753 / 2500 + e 0) - flow (-(347 / 5000 + e 5)) -
    flow (-(261 / 5000 + e 6)) - flow (-(261 / 5000 + e 7))) / (1 / 10)

def coupledField (e : RD) : RD :=
  ![hub e,
    1 / 10 - flow (349 / 10000 + e 1), 1 / 10 - flow (349 / 10000 + e 2),
    1 / 10 - flow (349 / 10000 + e 3), 1 / 10 - flow (349 / 10000 + e 4),
    1 / 5 - flow (347 / 5000 + e 5) - hub e,
    3 / 20 - flow (261 / 5000 + e 6) - hub e,
    3 / 20 - flow (261 / 5000 + e 7) - hub e]

def witness : RD := ![6 / 25, 0, 0, 0, 0, 2 / 25, 3 / 25, 4 / 25]

/-- The cleared boundary identity with denominator 25². -/
theorem witness_boundary : E_net witness = 0 := by
  have h : (5 * (25 - 2 * 6) : ℤ) = 6 ^ 2 + 2 ^ 2 + 3 ^ 2 + 4 ^ 2 := by decide
  have hr : (5 * (25 - 2 * 6) : ℝ) = 6 ^ 2 + 2 ^ 2 + 3 ^ 2 + 4 ^ 2 := by exact_mod_cast h
  change (1 / 5 : ℝ) * (1 - 2 * (6 / 25)) -
    (1 * (6 / 25) ^ 2 + 1 * 0 ^ 2 + 1 * 0 ^ 2 + 1 * 0 ^ 2 + 1 * 0 ^ 2 +
      1 * (2 / 25) ^ 2 + 1 * (3 / 25) ^ 2 + 1 * (4 / 25) ^ 2) = 0
  linear_combination hr / 625

/-- Gradient of the committed E_net at the witness dotted with the coupled field. -/
def boundaryRate : ℝ :=
  let v := coupledField witness;
  -(22 * v 0 + 4 * v 5 + 6 * v 6 + 8 * v 7) / 25

set_option maxHeartbeats 1000000 in
theorem boundaryRate_neg : boundaryRate < -(1 / 125 : ℝ) := by
  have ha : (0 : ℝ) ≤ 1353 / 2500 := by norm_num
  have hb : (0 : ℝ) ≤ 747 / 5000 := by norm_num
  have hc : (0 : ℝ) ≤ 861 / 5000 := by norm_num
  have hd : (0 : ℝ) ≤ 1061 / 5000 := by norm_num
  have expand : boundaryRate =
      (-(189 / 10) + 40 * flow (1353 / 2500) +
       40 * flow (-(747 / 5000)) + 4 * flow (747 / 5000) +
       40 * flow (-(861 / 5000)) + 6 * flow (861 / 5000) +
       40 * flow (-(1061 / 5000)) + 8 * flow (1061 / 5000)) / 25 := by
    change -(22 * hub witness +
      4 * (1 / 5 - flow (347 / 5000 + 2 / 25) - hub witness) +
      6 * (3 / 20 - flow (261 / 5000 + 3 / 25) - hub witness) +
      8 * (3 / 20 - flow (261 / 5000 + 4 / 25) - hub witness)) / 25 = _
    unfold hub
    rw [show witness 0 = 6 / 25 from rfl, show witness 5 = 2 / 25 from rfl,
        show witness 6 = 3 / 25 from rfl, show witness 7 = 4 / 25 from rfl]
    norm_num
    ring
  rw [expand]
  norm_num [flow, Real.sin_neg, Real.cos_neg]
  linarith only [sin_le_self_of_nonneg ha, sin_ge_p3 hb, sin_ge_p3 hc, sin_ge_p3 hd,
    cos_ge_c2 ha, cos_ge_c2 hb, cos_ge_c2 hc, cos_ge_c2 hd]

/-- Any differentiable path with the stated velocities here points out of E_net ≥ 0. -/
theorem coupled_boundary_derivative (φ : ℝ → RD) (t : ℝ) (hp : φ t = witness)
    (hv : ∀ i : Fin 8, HasDerivAt (fun s => φ s i) (coupledField (φ t) i) t) :
    HasDerivAt (fun s => E_net (φ s)) boundaryRate t := by
  rw [hp] at hv
  have term := fun i : Fin 8 => ((hv i).pow 2).const_mul (1 : ℝ)
  have hN := (((((((term 0).add (term 1)).add (term 2)).add (term 3)).add
    (term 4)).add (term 5)).add (term 6)).add (term 7)
  have hL := (hasDerivAt_const t (1 : ℝ)).sub ((hv 0).const_mul 2)
  unfold E_net N_net L_net
  convert (hL.const_mul (1 / 5 : ℝ)).sub hN using 1
  all_goals try rfl
  -- Lean 4.16 does not simplify all projections of an eight-entry vector.
  simp only [hp, show witness 0 = 6 / 25 from rfl, show witness 1 = 0 from rfl,
    show witness 2 = 0 from rfl, show witness 3 = 0 from rfl,
    show witness 4 = 0 from rfl, show witness 5 = 2 / 25 from rfl,
    show witness 6 = 3 / 25 from rfl, show witness 7 = 4 / 25 from rfl]
  norm_num [boundaryRate] <;> ring

open Filter Topology

/-- Every supplied path with these instantaneous velocities leaves the closed
    envelope for all sufficiently small positive time increments. -/
theorem immediate_exit (φ : ℝ → RD) (t : ℝ) (hp : φ t = witness)
    (hv : ∀ i : Fin 8, HasDerivAt (fun s => φ s i) (coupledField (φ t) i) t) :
    inOmegaNet (φ t) ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), ¬ inOmegaNet (φ (t + h)) := by
  have hzero : E_net (φ t) = 0 := hp.symm ▸ witness_boundary
  have hneg : boundaryRate < 0 := lt_trans boundaryRate_neg (by norm_num)
  have hs : ∀ᶠ h in 𝓝[>] (0 : ℝ), h⁻¹ * (E_net (φ (t + h)) - E_net (φ t)) < 0 :=
    (coupled_boundary_derivative φ t hp hv).tendsto_slope_zero_right.eventually
      (Iio_mem_nhds hneg)
  refine ⟨le_of_eq hzero.symm, ?_⟩
  filter_upwards [hs, self_mem_nhdsWithin] with h hlt hpos
  intro hin
  change 0 < h at hpos
  exact (not_lt_of_ge (mul_nonneg (inv_pos.mpr hpos).le
    (sub_nonneg.mpr (hzero.le.trans hin)))) hlt

attribute [local fun_prop] Real.contDiff_sin Real.contDiff_cos

set_option maxHeartbeats 1000000 in
/-- The exit test is nonvacuous. A local solution of this particular coupled
    ODE starts in the generated envelope and leaves it immediately. -/
theorem exists_exiting_solution :
    ∃ φ : ℝ → RD, φ 0 = witness ∧ inOmegaNet (φ 0) ∧
      (∃ ε > (0 : ℝ), ∀ t ∈ Set.Ioo (0 - ε) (0 + ε), HasDerivAt φ (coupledField (φ t)) t) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ¬ inOmegaNet (φ t) := by
  have hf : ContDiff ℝ 1 coupledField := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · change ContDiff ℝ 1 (fun e : RD => hub e)
      norm_num [hub, flow] <;> fun_prop
    · change ContDiff ℝ 1 (fun e : RD => 1 / 10 - flow (349 / 10000 + e 1))
      norm_num [flow] <;> fun_prop
    · change ContDiff ℝ 1 (fun e : RD => 1 / 10 - flow (349 / 10000 + e 2))
      norm_num [flow] <;> fun_prop
    · change ContDiff ℝ 1 (fun e : RD => 1 / 10 - flow (349 / 10000 + e 3))
      norm_num [flow] <;> fun_prop
    · change ContDiff ℝ 1 (fun e : RD => 1 / 10 - flow (349 / 10000 + e 4))
      norm_num [flow] <;> fun_prop
    · change ContDiff ℝ 1 (fun e : RD => 1 / 5 - flow (347 / 5000 + e 5) - hub e)
      norm_num [hub, flow] <;> fun_prop
    · change ContDiff ℝ 1 (fun e : RD => 3 / 20 - flow (261 / 5000 + e 6) - hub e)
      norm_num [hub, flow] <;> fun_prop
    · change ContDiff ℝ 1 (fun e : RD => 3 / 20 - flow (261 / 5000 + e 7) - hub e)
      norm_num [hub, flow] <;> fun_prop
  obtain ⟨φ, h0, ε, hε, hφ⟩ :=
    exists_forall_hasDerivAt_Ioo_eq_of_contDiffAt (x₀ := witness) 0 hf.contDiffAt
  have hv := hφ 0 ⟨by linarith, by linarith⟩
  obtain ⟨hin, hout⟩ := immediate_exit φ 0 h0 (fun i => hasDerivAt_pi.1 hv i)
  exact ⟨φ, h0, hin, ⟨ε, hε, hφ⟩, by simpa only [zero_add] using hout⟩

end
end DroopMicrogrid.Case9Coupled

#print axioms DroopMicrogrid.Case9Coupled.witness_boundary
#print axioms DroopMicrogrid.Case9Coupled.boundaryRate_neg
#print axioms DroopMicrogrid.Case9Coupled.coupled_boundary_derivative
#print axioms DroopMicrogrid.Case9Coupled.immediate_exit
#print axioms DroopMicrogrid.Case9Coupled.exists_exiting_solution
