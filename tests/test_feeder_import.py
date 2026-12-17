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
                        self.assertIn("coupled", result.stderr.lower())
                        self.assertEqual(out.read_text(), "existing")

    def test_no_silent_model_choice_in_library(self):
        net = ni.parse_matpower_m(CASE)
        with self.assertRaisesRegex(ValueError, "coupled"):
            ni.synthesize_chordal_network(net)
        with self.assertRaisesRegex(ValueError, "coupled"):
            ni.emit_lean_chordal(net, {}, None)

    def test_reproduction_opt_in(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "Case9.lean"
            result = self.run_cli("--matpower", CASE, "--network-model", "decoupled", "--emit-lean", out)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("decoupled", result.stdout.lower())
            self.assertIn("decoupled", out.read_text())
            self.assertIn("auto_net_roa_theorem", out.read_text())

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
