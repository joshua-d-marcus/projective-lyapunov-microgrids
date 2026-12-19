"""Contract for the network importer's model boundary. Run directly or via unittest."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
CASE = ROOT / "examples/case9_radial.m"
CLI = ROOT / "scripts/projective_verify.py"
sys.path.insert(0, str(CLI.parent))
import network_import as ni


class FeederImport(unittest.TestCase):
    def run_cli(self, *args):
        return subprocess.run([sys.executable, str(CLI), *args], cwd=ROOT,
                              capture_output=True, text=True, timeout=120)

    def test_default_and_coupled_refuse_before_writing(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "keep.lean"
            for source in (["--matpower", CASE], ["--pypsa-dir", tmp]):
                for model in ([], ["--network-model", "coupled"]):
                    with self.subTest(source=source, model=model):
                        out.write_text("existing")
                        result = self.run_cli(*source, *model, "--emit-lean", out)
                        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
                        self.assertIn("coupled network dynamics is unsupported", result.stderr)
                        self.assertEqual(out.read_text(), "existing")

    def test_no_silent_model_choice_in_library(self):
        net = ni.parse_matpower_m(CASE)
        for kwargs in ({}, {"model": "coupled"}):
            with self.subTest(kwargs=kwargs):
                with self.assertRaisesRegex(ValueError, "coupled network dynamics is unsupported"):
                    ni.synthesize_chordal_network(net, **kwargs)
                with self.assertRaisesRegex(ValueError, "coupled network dynamics is unsupported"):
                    ni.emit_lean_chordal(net, {}, None, **kwargs)

    def test_reproduction_opt_in(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "Case9.lean"
            result = self.run_cli("--matpower", CASE, "--network-model", "decoupled", "--emit-lean", out)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("decoupled", result.stdout.lower())
            self.assertIn("decoupled", out.read_text())
            self.assertIn("auto_net_roa_theorem", out.read_text())

    def test_explicit_csv_surrogate(self):
        # Reuse case9 in the importer's restricted per-unit CSV convention.
        net = ni.parse_matpower_m(CASE)
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp) / "case9"
            folder.mkdir()
            (folder / "buses.csv").write_text("name,control\n" + "".join(
                f"{i},{'Slack' if i == 0 else 'PV'}\n" for i in range(net["n_bus"])))
            (folder / "generators.csv").write_text("bus,p_set\n" + "".join(
                f"{i},{p * net['base_mva']}\n" for i, p in enumerate(net["P_net"])))
            (folder / "lines.csv").write_text("bus0,bus1,r,x\n" + "".join(
                f"{e['u']},{e['v']},{e['r']},{e['x']}\n" for e in net["edges"]))
            out = folder / "Surrogate.lean"
            result = self.run_cli("--pypsa-dir", folder, "--network-model", "decoupled", "--emit-lean", out)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("Generator and line limits are unchecked", result.stdout)
            self.assertIn("decoupled", out.read_text())

    def test_model_option_cannot_be_silently_overridden(self):
        for args in (["--matpower", CASE, "--network-model", "coupled", "--network-model", "decoupled"],
                     ["examples/gfm_lossy_valid.json", "--network-model", "decoupled"]):
            with self.subTest(args=args):
                result = self.run_cli(*args)
                self.assertEqual(result.returncode, 2, result.stdout + result.stderr)

    def test_exclusive_inputs(self):
        for extra in (["examples/gfm_lossy_valid.json"], ["--pypsa-dir", "."], ["--skip-sos"],
                      ["--robust-box", "1,2,3,4"], ["--eps", "1/50"]):
            with self.subTest(extra=extra):
                result = self.run_cli("--matpower", CASE, "--network-model", "decoupled", *extra)
                self.assertEqual(result.returncode, 2, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
