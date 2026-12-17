import TrajectoryExistence
import TrajectoryStability
import NineBusSparseSOS
import CoupledPQVfCert
import NMinus1ContingencyCert

/-!
# Existence of solutions for the smooth benchmarks (issue #12)

For each smooth benchmark, from every initial point of `Ω_c` there is a solution of the
benchmark ODE on `t ≥ 0`; it stays in `Ω_c` and in the safe set and converges to the
equilibrium. The solution is built by `TrajectoryExistence.exists_solution_in_omega`
(Picard–Lindelöf for the field composed with a box clamp) and the benchmark's own
trajectory theorem, which only needs the ODE at times the path is in `Ω_c`.
-/

open Filter Topology
open DroopMicrogrid.TrajectoryExistence

namespace DroopMicrogrid.SolutionExistence

attribute [local fun_prop] Real.contDiff_sin Real.contDiff_cos

section Bench1
open DroopMicrogrid DroopMicrogrid.Benchmark3Bus DroopMicrogrid.TrajectoryStability

/-- Benchmark 1 (3-bus ring): existence of a solution from every point of `Ω_c`. -/
theorem benchmark1_solution_exists (x₀ : ℝ × ℝ) (hx₀ : inOmega x₀.1 x₀.2) :
    ∃ φ : ℝ → ℝ × ℝ, φ 0 = x₀ ∧ Continuous φ ∧
      (∀ t, 0 ≤ t → HasDerivAt φ
        (f1 benchmarkParams (φ t).1 (φ t).2, f2 benchmarkParams (φ t).1 (φ t).2) t) ∧
      (∀ t, 0 ≤ t → inOmega (φ t).1 (φ t).2 ∧ inSafePolytope benchmarkParams (φ t).1 (φ t).2) ∧
      Tendsto φ atTop (nhds (u1s, u2s)) := by
  have hB : (0 : ℝ) ≤ 10 := by norm_num
  have hf : ContDiff ℝ 1
      (fun p : ℝ × ℝ => (f1 benchmarkParams p.1 p.2, f2 benchmarkParams p.1 p.2)) := by
    unfold f1 f2; simp only [div_eq_mul_inv]; fun_prop
  obtain ⟨φ, h0, hc, hφ⟩ := exists_solution_in_omega
    (inOmega := fun p : ℝ × ℝ => inOmega p.1 p.2)
    (BoxRetract.prod (BoxRetract.real 10 hB) (BoxRetract.real 10 hB)) hf
    (fun p hp => by
      have hs := omega_subset_safe hp
      unfold inSafePolytope benchmarkParams gmax at hs; dsimp at hs
      have h1 := abs_le.mp hs.1; have h2 := abs_le.mp hs.2.1
      exact ⟨mem_real_S hB (abs_le.mpr ⟨by linarith, by linarith⟩),
        mem_real_S hB (abs_le.mpr ⟨by linarith, by linarith⟩)⟩)
    (fun ψ hψc hψd hψ0 t ht =>
      ((benchmark1_roa_theorem ψ hψc (fun s hs hΩ => (hψd s hs hΩ).fst)
        (fun s hs hΩ => (hψd s hs hΩ).snd) hψ0).1 t ht).1)
    x₀ hx₀
  have hres := benchmark1_roa_theorem φ hc (fun s hs _ => (hφ s hs).2.fst)
    (fun s hs _ => (hφ s hs).2.snd) (h0 ▸ hx₀)
  exact ⟨φ, h0, hc, fun t ht => (hφ t ht).2, hres.1, hres.2⟩

end Bench1

section Bench2
open DroopMicrogrid DroopMicrogrid.SecondOrder DroopMicrogrid.TrajectoryStability

/-- Benchmark 2 (second-order droop): existence of a solution from every point of `Ω_c`. -/
theorem benchmark2_solution_exists (x₀ : ℝ × ℝ) (hx₀ : inOmega2 x₀.1 x₀.2) :
    ∃ φ : ℝ → ℝ × ℝ, φ 0 = x₀ ∧ Continuous φ ∧
      (∀ t, 0 ≤ t → HasDerivAt φ (f1_2nd (φ t).1 (φ t).2, f2_2nd (φ t).1 (φ t).2) t) ∧
      (∀ t, 0 ≤ t → inOmega2 (φ t).1 (φ t).2 ∧ inSafeBox2 (φ t).1 (φ t).2) ∧
      Tendsto φ atTop (nhds (ds, 0)) := by
  have hB : (0 : ℝ) ≤ 10 := by norm_num
  have hf : ContDiff ℝ 1 (fun p : ℝ × ℝ => (f1_2nd p.1 p.2, f2_2nd p.1 p.2)) := by
    unfold f1_2nd f2_2nd; simp only [div_eq_mul_inv]; fun_prop
  obtain ⟨φ, h0, hc, hφ⟩ := exists_solution_in_omega
    (inOmega := fun p : ℝ × ℝ => inOmega2 p.1 p.2)
    (BoxRetract.prod (BoxRetract.real 10 hB) (BoxRetract.real 10 hB)) hf
    (fun p hp => by
      have hs := omega2_subset_safe hp
      unfold inSafeBox2 gmax2 at hs
      have h1 := abs_le.mp hs.1; have h2 := abs_le.mp hs.2
      exact ⟨mem_real_S hB (abs_le.mpr ⟨by linarith, by linarith⟩),
        mem_real_S hB (abs_le.mpr ⟨by linarith, by linarith⟩)⟩)
    (fun ψ hψc hψd hψ0 t ht =>
      ((benchmark2_roa_theorem ψ hψc (fun s hs hΩ => (hψd s hs hΩ).fst)
        (fun s hs hΩ => (hψd s hs hΩ).snd) hψ0).1 t ht).1)
    x₀ hx₀
  have hres := benchmark2_roa_theorem φ hc (fun s hs _ => (hφ s hs).2.fst)
    (fun s hs _ => (hφ s hs).2.snd) (h0 ▸ hx₀)
  exact ⟨φ, h0, hc, fun t ht => (hφ t ht).2, hres.1, hres.2⟩

end Bench2

section Bench3
open DroopMicrogrid DroopMicrogrid.LossyRing DroopMicrogrid.TrajectoryStability

/-- Benchmark 3 (lossy 3-bus ring): existence of a solution from every point of `Ω_c`. -/
theorem benchmark3_solution_exists (x₀ : ℝ × ℝ) (hx₀ : inOmega3 x₀.1 x₀.2) :
    ∃ φ : ℝ → ℝ × ℝ, φ 0 = x₀ ∧ Continuous φ ∧
      (∀ t, 0 ≤ t → HasDerivAt φ (f1_lossy (φ t).1 (φ t).2, f2_lossy (φ t).1 (φ t).2) t) ∧
      (∀ t, 0 ≤ t → inOmega3 (φ t).1 (φ t).2 ∧ inSafe3 (φ t).1 (φ t).2) ∧
      Tendsto φ atTop (nhds (u1s, u2s)) := by
  have hB : (0 : ℝ) ≤ 10 := by norm_num
  have hf : ContDiff ℝ 1 (fun p : ℝ × ℝ => (f1_lossy p.1 p.2, f2_lossy p.1 p.2)) := by
    unfold f1_lossy f2_lossy; simp only [div_eq_mul_inv]; fun_prop
  obtain ⟨φ, h0, hc, hφ⟩ := exists_solution_in_omega
    (inOmega := fun p : ℝ × ℝ => inOmega3 p.1 p.2)
    (BoxRetract.prod (BoxRetract.real 10 hB) (BoxRetract.real 10 hB)) hf
    (fun p hp => by
      have hs := omega3_subset_safe hp
      unfold inSafe3 gmax3 at hs
      have h1 := abs_le.mp hs.1; have h2 := abs_le.mp hs.2.1
      exact ⟨mem_real_S hB (abs_le.mpr ⟨by linarith, by linarith⟩),
        mem_real_S hB (abs_le.mpr ⟨by linarith, by linarith⟩)⟩)
    (fun ψ hψc hψd hψ0 t ht =>
      ((benchmark3_roa_theorem ψ hψc (fun s hs hΩ => (hψd s hs hΩ).fst)
        (fun s hs hΩ => (hψd s hs hΩ).snd) hψ0).1 t ht).1)
    x₀ hx₀
  have hres := benchmark3_roa_theorem φ hc (fun s hs _ => (hφ s hs).2.fst)
    (fun s hs _ => (hφ s hs).2.snd) (h0 ▸ hx₀)
  exact ⟨φ, h0, hc, fun t ht => (hφ t ht).2, hres.1, hres.2⟩

end Bench3

section Bench4
open DroopMicrogrid DroopMicrogrid.FiveBusLossySOS DroopMicrogrid.TrajectoryStability

/-- Benchmark 4 (lossy 5-bus ring): existence of a solution from every point of `Ω_c`. -/
theorem benchmark4_solution_exists (x₀ : R4)
    (hx₀ : inOmega4 x₀.1 x₀.2.1 x₀.2.2.1 x₀.2.2.2) :
    ∃ φ : ℝ → R4, φ 0 = x₀ ∧ Continuous φ ∧
      (∀ t, 0 ≤ t → HasDerivAt φ (f4_1 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2, f4_2 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2, f4_3 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2, f4_4 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2) t) ∧
      (∀ t, 0 ≤ t → inOmega4 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2 ∧ inSafe4 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2) ∧
      Tendsto φ atTop (nhds (uStar1, uStar2, uStar3, uStar4)) := by
  have hB : (0 : ℝ) ≤ 10 := by norm_num
  have hf : ContDiff ℝ 1 (fun p : R4 => (f4_1 p.1 p.2.1 p.2.2.1 p.2.2.2, f4_2 p.1 p.2.1 p.2.2.1 p.2.2.2, f4_3 p.1 p.2.1 p.2.2.1 p.2.2.2, f4_4 p.1 p.2.1 p.2.2.1 p.2.2.2)) := by
    unfold f4_1 f4_2 f4_3 f4_4; simp only [div_eq_mul_inv]; fun_prop
  let R1 := BoxRetract.real 10 hB
  obtain ⟨φ, h0, hc, hφ⟩ := exists_solution_in_omega
    (inOmega := fun p : R4 => inOmega4 p.1 p.2.1 p.2.2.1 p.2.2.2)
    (BoxRetract.prod R1 (BoxRetract.prod R1 (BoxRetract.prod R1 R1))) hf
    (fun p hp => by
      have hs := omega4_subset_safe _ _ _ _ hp
      unfold inSafe4 gmax at hs
      obtain ⟨a1, a2, a3, a4, a5⟩ := hs
      have b1 := abs_le.mp a1; have b2 := abs_le.mp a2; have b3 := abs_le.mp a3
      have b4 := abs_le.mp a4; have b5 := abs_le.mp a5
      exact ⟨mem_real_S hB (abs_le.mpr ⟨by linarith, by linarith⟩),
        mem_real_S hB (abs_le.mpr ⟨by linarith, by linarith⟩),
        mem_real_S hB (abs_le.mpr ⟨by linarith, by linarith⟩),
        mem_real_S hB (abs_le.mpr ⟨by linarith, by linarith⟩)⟩)
    (fun ψ hψc hψd hψ0 t ht =>
      ((benchmark4_roa_theorem ψ hψc (fun s hs hΩ => (hψd s hs hΩ).fst)
        (fun s hs hΩ => (hψd s hs hΩ).snd.fst) (fun s hs hΩ => (hψd s hs hΩ).snd.snd.fst)
        (fun s hs hΩ => (hψd s hs hΩ).snd.snd.snd) hψ0).1 t ht).1)
    x₀ hx₀
  have hres := benchmark4_roa_theorem φ hc (fun s hs _ => (hφ s hs).2.fst)
    (fun s hs _ => (hφ s hs).2.snd.fst) (fun s hs _ => (hφ s hs).2.snd.snd.fst)
    (fun s hs _ => (hφ s hs).2.snd.snd.snd) (h0 ▸ hx₀)
  exact ⟨φ, h0, hc, fun t ht => (hφ t ht).2, hres.1, hres.2⟩

end Bench4

section Bench5
open DroopMicrogrid DroopMicrogrid.ThreeMachineLossySOS DroopMicrogrid.TrajectoryStability

/-- Benchmark 5 (3-machine lossy network): existence of a solution from every point of `Ω_c`. -/
theorem benchmark5_solution_exists (x₀ : R4)
    (hx₀ : inOmega5 x₀.1 x₀.2.1 x₀.2.2.1 x₀.2.2.2) :
    ∃ φ : ℝ → R4, φ 0 = x₀ ∧ Continuous φ ∧
      (∀ t, 0 ≤ t → HasDerivAt φ (f5_1 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2, f5_2 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2, f5_3 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2, f5_4 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2) t) ∧
      (∀ t, 0 ≤ t → inOmega5 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2 ∧ inSafe5 (φ t).1 (φ t).2.1 (φ t).2.2.1 (φ t).2.2.2) ∧
      Tendsto φ atTop (nhds (uStar1, uStar2, 0, 0)) := by
  have hB : (0 : ℝ) ≤ 10 := by norm_num
  have hf : ContDiff ℝ 1 (fun p : R4 => (f5_1 p.1 p.2.1 p.2.2.1 p.2.2.2, f5_2 p.1 p.2.1 p.2.2.1 p.2.2.2, f5_3 p.1 p.2.1 p.2.2.1 p.2.2.2, f5_4 p.1 p.2.1 p.2.2.1 p.2.2.2)) := by
    unfold f5_1 f5_2 f5_3 f5_4; simp only [div_eq_mul_inv]; fun_prop
  let R1 := BoxRetract.real 10 hB
  obtain ⟨φ, h0, hc, hφ⟩ := exists_solution_in_omega
    (inOmega := fun p : R4 => inOmega5 p.1 p.2.1 p.2.2.1 p.2.2.2)
    (BoxRetract.prod R1 (BoxRetract.prod R1 (BoxRetract.prod R1 R1))) hf
    (fun p hp => by
      have hs := omega5_subset_safe _ _ _ _ hp
      unfold inSafe5 gmax at hs
      obtain ⟨a1, a2, a3, a4, a5⟩ := hs
      have b1 := abs_le.mp a1; have b2 := abs_le.mp a2; have b3 := abs_le.mp a3
      have b4 := abs_le.mp a4; have b5 := abs_le.mp a5
      exact ⟨mem_real_S hB (abs_le.mpr ⟨by linarith, by linarith⟩),
        mem_real_S hB (abs_le.mpr ⟨by linarith, by linarith⟩),
        mem_real_S hB (abs_le.mpr ⟨by linarith, by linarith⟩),
        mem_real_S hB (abs_le.mpr ⟨by linarith, by linarith⟩)⟩)
    (fun ψ hψc hψd hψ0 t ht =>
      ((benchmark5_roa_theorem ψ hψc (fun s hs hΩ => (hψd s hs hΩ).fst)
        (fun s hs hΩ => (hψd s hs hΩ).snd.fst) (fun s hs hΩ => (hψd s hs hΩ).snd.snd.fst)
        (fun s hs hΩ => (hψd s hs hΩ).snd.snd.snd) hψ0).1 t ht).1)
    x₀ hx₀
  have hres := benchmark5_roa_theorem φ hc (fun s hs _ => (hφ s hs).2.fst)
    (fun s hs _ => (hφ s hs).2.snd.fst) (fun s hs _ => (hφ s hs).2.snd.snd.fst)
    (fun s hs _ => (hφ s hs).2.snd.snd.snd) (h0 ▸ hx₀)
  exact ⟨φ, h0, hc, fun t ht => (hφ t ht).2, hres.1, hres.2⟩

end Bench5

section Bench7
open DroopMicrogrid.NineBusSparseSOS

/-- Benchmark 7 (9-bus radial lossy network, `d = 8`): existence of a solution from every
point of `Ω_c`. -/
theorem benchmark7_solution_exists (x₀ : R8) (hx₀ : inOmega7 x₀) :
    ∃ φ : ℝ → R8, φ 0 = x₀ ∧ Continuous φ ∧
      (∀ t, 0 ≤ t → HasDerivAt φ (f7 (φ t)) t) ∧
      (∀ t, 0 ≤ t → inOmega7 (φ t) ∧ inSafe7 (φ t)) ∧ Tendsto φ atTop (nhds 0) := by
  have hB : (0 : ℝ) ≤ 10 := by norm_num
  have hf : ContDiff ℝ 1 (fun e : R8 => f7 e) := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i <;> simp only [f7, fPlus, fMinus] <;> fun_prop
  have hdS : ∀ i : Fin 8, |dStar i| ≤ 1 := by
    intro i; fin_cases i <;> simp [dStar, abs_le] <;> norm_num
  obtain ⟨φ, h0, hc, hφ⟩ := exists_solution_in_omega (inOmega := inOmega7)
    (BoxRetract.pi 10 hB) hf
    (fun e he => by
      have hs := omega7_subset_safe e he
      have hb : ∀ i, -10 ≤ e i ∧ e i ≤ 10 := fun i => by
        have h1 := abs_le.mp (hs i); have h2 := abs_le.mp (hdS i)
        unfold gmax at h1; constructor <;> linarith
      exact ⟨fun i => (hb i).1, fun i => (hb i).2⟩)
    (fun ψ hψc hψd hψ0 t ht =>
      (benchmark7_9bus_roa_theorem ψ hψc
        (fun s hs hΩ i => hasDerivAt_pi.1 (hψd s hs hΩ) i) hψ0).1 t ht |>.1)
    x₀ hx₀
  have hres := benchmark7_9bus_roa_theorem φ hc
    (fun s hs _ i => hasDerivAt_pi.1 (hφ s hs).2 i) (h0 ▸ hx₀)
  exact ⟨φ, h0, hc, fun t ht => (hφ t ht).2, hres.1, hres.2⟩

end Bench7

section PQVf
open DroopMicrogrid.CoupledPQVfCert

/-- Coupled `P–ω / Q–V` inverter benchmark: existence of a solution from every point of
`Ω_c`. -/
theorem coupled_pqvf_solution_exists (x₀ : ℝ × ℝ × ℝ)
    (hx₀ : inOmegaPQVf x₀.1 x₀.2.1 x₀.2.2) :
    ∃ φ : ℝ → ℝ × ℝ × ℝ, φ 0 = x₀ ∧ Continuous φ ∧
      (∀ t, 0 ≤ t → HasDerivAt φ (f_z (φ t).1 (φ t).2.1 (φ t).2.2,
        f_om (φ t).1 (φ t).2.1 (φ t).2.2, f_v (φ t).1 (φ t).2.1 (φ t).2.2) t) ∧
      (∀ t, 0 ≤ t → inOmegaPQVf (φ t).1 (φ t).2.1 (φ t).2.2 ∧
        inSafePQVf (φ t).1 (φ t).2.1 (φ t).2.2) ∧
      Tendsto φ atTop (nhds (0, 0, 0)) := by
  have hB : (0 : ℝ) ≤ 10 := by norm_num
  have hf : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ =>
      (f_z p.1 p.2.1 p.2.2, f_om p.1 p.2.1 p.2.2, f_v p.1 p.2.1 p.2.2)) := by
    unfold f_z f_om f_v Pe_diff Qe_diff; fun_prop
  let R1 := BoxRetract.real 10 hB
  obtain ⟨φ, h0, hc, hφ⟩ := exists_solution_in_omega
    (inOmega := fun p : ℝ × ℝ × ℝ => inOmegaPQVf p.1 p.2.1 p.2.2)
    (BoxRetract.prod R1 (BoxRetract.prod R1 R1)) hf
    (fun p hp => by
      have hs := omega_pqvf_subset_safe _ _ _ hp
      unfold inSafePQVf uStar gmaxAngle dvMax at hs
      have b1 := abs_le.mp hs.1; have b2 := abs_le.mp hs.2.1; have b3 := abs_le.mp hs.2.2
      exact ⟨mem_real_S hB (abs_le.mpr ⟨by linarith, by linarith⟩),
        mem_real_S hB (abs_le.mpr ⟨by linarith, by linarith⟩),
        mem_real_S hB (abs_le.mpr ⟨by linarith, by linarith⟩)⟩)
    (fun ψ hψc hψd hψ0 t ht =>
      ((coupled_pqvf_roa_theorem ψ hψc (fun s hs hΩ =>
        ⟨(hψd s hs hΩ).fst, (hψd s hs hΩ).snd.fst, (hψd s hs hΩ).snd.snd⟩) hψ0).1 t ht).1)
    x₀ hx₀
  have hres := coupled_pqvf_roa_theorem φ hc (fun s hs _ =>
    ⟨(hφ s hs).2.fst, (hφ s hs).2.snd.fst, (hφ s hs).2.snd.snd⟩) (h0 ▸ hx₀)
  exact ⟨φ, h0, hc, fun t ht => (hφ t ht).2, hres.1, hres.2⟩

end PQVf

section NMinus1
open DroopMicrogrid.NMinus1ContingencyCert

/-- N-1 contingency benchmark: for every contingency mode, existence of a solution of that
mode's ODE from every point of the common `Ω_c`. -/
theorem n_minus_1_solution_exists (m : ContingencyMode) (x₀ : ℝ × ℝ)
    (hx₀ : inOmegaN1 x₀.1 x₀.2) :
    ∃ φ : ℝ → ℝ × ℝ, φ 0 = x₀ ∧ Continuous φ ∧
      (∀ t, 0 ≤ t → HasDerivAt φ
        (f1_mode (modeCoeffs m).1 (modeCoeffs m).2.2 (φ t).1 (φ t).2,
         f2_mode (modeCoeffs m).2.1 (modeCoeffs m).2.2 (φ t).1 (φ t).2) t) ∧
      (∀ t, 0 ≤ t → inOmegaN1 (φ t).1 (φ t).2 ∧ inSafeN1 (φ t).1 (φ t).2) ∧
      Tendsto φ atTop (nhds (0, 0)) := by
  have hB : (0 : ℝ) ≤ 10 := by norm_num
  have hf : ContDiff ℝ 1 (fun p : ℝ × ℝ =>
      (f1_mode (modeCoeffs m).1 (modeCoeffs m).2.2 p.1 p.2,
       f2_mode (modeCoeffs m).2.1 (modeCoeffs m).2.2 p.1 p.2)) := by
    unfold f1_mode f2_mode; fun_prop
  obtain ⟨φ, h0, hc, hφ⟩ := exists_solution_in_omega
    (inOmega := fun p : ℝ × ℝ => inOmegaN1 p.1 p.2)
    (BoxRetract.prod (BoxRetract.real 10 hB) (BoxRetract.real 10 hB)) hf
    (fun p hp => by
      have hs := omega_n1_subset_safe _ _ hp
      unfold inSafeN1 at hs
      have b1 := abs_le.mp hs.1; have b2 := abs_le.mp hs.2.1
      exact ⟨mem_real_S hB (abs_le.mpr ⟨by linarith, by linarith⟩),
        mem_real_S hB (abs_le.mpr ⟨by linarith, by linarith⟩)⟩)
    (fun ψ hψc hψd hψ0 t ht =>
      ((n_minus_1_simultaneous_roa_theorem m ψ hψc (fun s hs hΩ =>
        ⟨(hψd s hs hΩ).fst, (hψd s hs hΩ).snd⟩) hψ0).1 t ht).1)
    x₀ hx₀
  have hres := n_minus_1_simultaneous_roa_theorem m φ hc (fun s hs _ =>
    ⟨(hφ s hs).2.fst, (hφ s hs).2.snd⟩) (h0 ▸ hx₀)
  exact ⟨φ, h0, hc, fun t ht => (hφ t ht).2, hres.1, hres.2⟩

end NMinus1

#print axioms DroopMicrogrid.SolutionExistence.benchmark1_solution_exists
#print axioms DroopMicrogrid.SolutionExistence.benchmark2_solution_exists
#print axioms DroopMicrogrid.SolutionExistence.benchmark3_solution_exists
#print axioms DroopMicrogrid.SolutionExistence.benchmark4_solution_exists
#print axioms DroopMicrogrid.SolutionExistence.benchmark5_solution_exists
#print axioms DroopMicrogrid.SolutionExistence.benchmark7_solution_exists
#print axioms DroopMicrogrid.SolutionExistence.coupled_pqvf_solution_exists
#print axioms DroopMicrogrid.SolutionExistence.n_minus_1_solution_exists

end DroopMicrogrid.SolutionExistence
