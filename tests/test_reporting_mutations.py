"""Adversarial checks of the comparison pipeline using only in-memory mutations."""
import csv
from fractions import Fraction
from io import StringIO
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import paper_numbers as pn


class TestManuscriptMutations(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = {r["id"]: r for r in pn.build_rows(numeric=False)}
        cls.tex = pn.tex_lines()
        with (ROOT / "results/family_sweep/sweep.csv").open(newline="") as fh:
            cls.sweep = list(csv.DictReader(fh))

    def test_exact_regeneration_is_rational_and_checks_equality(self):
        exact = [r for r in self.rows.values() if r["cmp"] == "exact"]
        self.assertIn(self.rows["b6_mode_gap"], exact)
        for row in exact:
            with self.subTest(row=row["id"]):
                bad = dict(row, regen=Fraction(row["paper"]) + Fraction(1, 10**20))
                self.assertEqual(pn.finalize([bad], self.tex)[0]["status"], "mismatched")
                self.assertIsInstance(row["regen"], Fraction)
                self.assertEqual(row["regen"], Fraction(row["paper"]))
        wrong = dict(self.rows["b6_mode_gap"], regen=0.5)
        self.assertEqual(pn.finalize([wrong], self.tex)[0]["status"], "mismatched")

    def test_changed_printed_denominator_cannot_match_a_prefix(self):
        row = self.rows["b6_mode_gap"].copy()
        lines = self.tex.copy()
        index = row["tex_line"] - 1
        self.assertIn("1/20", lines[index])
        lines[index] = lines[index].replace("1/20", "1/200")
        lines[index+1] += " unrelated 1/20"
        result = pn.finalize([row], lines)[0]
        self.assertFalse(result["tex_found"])

    def test_comments_extra_digits_and_negated_percentages(self):
        for rid, old, new in (
            ("b6_mode_gap", "differ by $1/20$", "differ by $1/200$ % differ by $1/20$"),
            ("b2_vsq", "+117.65", "+117.659"),
            ("t1_proj_vsos", r"$+36.0\%$", r"$-(+36.0\%)$"),
        ):
            with self.subTest(rid=rid):
                row = self.rows[rid].copy()
                lines = self.tex.copy()
                index = row["tex_line"] - 1
                self.assertIn(old, lines[index])
                lines[index] = lines[index].replace(old, new)
                result = pn.finalize([row], lines)[0]
                self.assertFalse(result["tex_found"])
                self.assertEqual(result["status"], "mismatched")

    def test_reversed_table_sign_with_nearby_decoy(self):
        row = self.rows["t1_proj_vsq"].copy()
        lines = self.tex.copy()
        index = row["tex_line"] - 1
        self.assertIn("+471.85", lines[index])
        lines[index] = lines[index].replace("+471.85", "-471.85")
        lines[index+1] += " unrelated +471.85"
        result = pn.finalize([row], lines)[0]
        self.assertFalse(result["tex_found"] and result["status"] == "matched")

    def changed_sweep(self, **changes):
        rows = [r.copy() for r in self.sweep]
        test = next(r for r in rows if r["varied"] != "baseline" and float(r["quad_sec_entry_ms"] or 0) > 0)
        test.update(changes)
        buf = StringIO()
        writer = csv.DictWriter(buf, fieldnames=rows[0].keys())
        writer.writeheader()
        writer.writerows(rows)
        buf.seek(0)
        return patch("builtins.open", return_value=buf)

    def test_saved_label_is_checked_against_both_quadratics(self):
        for changes in (dict(winner_entry="quadratic"), dict(proj_grid_entry_ms="0"),
                        dict(quad_grid_entry_ms="1000000")):
            with self.subTest(changes=changes), self.changed_sweep(**changes):
                with self.assertRaisesRegex(ValueError, "winner_entry"):
                    pn.load_family_sweep()

    def test_nonbaseline_loss_changes_manuscript_evidence(self):
        with self.changed_sweep(proj_grid_entry_ms="0", winner_entry="quadratic"):
            summary = pn.load_family_sweep()
        self.assertEqual(summary["n_points"], len(self.sweep))
        self.assertEqual(summary.get("projective_wins"), len(self.sweep)-1)
        with patch.object(pn, "load_family_sweep", return_value=summary):
            rows = pn.finalize(pn.build_rows(numeric=False), self.tex)
        self.assertTrue(any(r["id"].startswith("n1_sweep") and r["status"] == "mismatched"
                            for r in rows))


if __name__ == "__main__":
    unittest.main()
