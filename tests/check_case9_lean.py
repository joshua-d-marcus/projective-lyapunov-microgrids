"""Check the type of the coupled derivative witness after a full lake build."""
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
SOURCE = """import Case9CoupledBoundary
open DroopMicrogrid.AutoChordalCert_case9_radial DroopMicrogrid.Case9Coupled
example : E_net witness = 0 := witness_boundary
example : boundaryRate < -(1 / 125 : ℝ) := boundaryRate_neg
example (φ : ℝ → RD) (t : ℝ) (hp : φ t = witness)
    (hv : ∀ i : Fin 8, HasDerivAt (fun s => φ s i) (coupledField (φ t) i) t) :
    HasDerivAt (fun s => E_net (φ s)) boundaryRate t :=
  coupled_boundary_derivative φ t hp hv
open Filter Topology
example : ∃ φ : ℝ → RD, φ 0 = witness ∧ inOmegaNet (φ 0) ∧
    (∃ ε > (0 : ℝ), ∀ t ∈ Set.Ioo (0 - ε) (0 + ε), HasDerivAt φ (coupledField (φ t)) t) ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ¬ inOmegaNet (φ t) := exists_exiting_solution
"""

if __name__ == "__main__":
    if not (ROOT / "Case9CoupledBoundary.lean").is_file():
        raise SystemExit("Missing Case9CoupledBoundary.lean")
    subprocess.run(["lake", "env", "lean", "--stdin"], input=SOURCE, text=True, cwd=ROOT, check=True)
