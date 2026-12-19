"""Benchmark 7 Gram-size counts (issue #37).

The counts printed in Section 7 must follow from dimension and degree, match
the Gram blocks that NineBusSparseSOS.lean actually uses, and be caught by the
manuscript checker when the formula or the ratio is changed.
"""
from itertools import combinations_with_replacement
from pathlib import Path
import re
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import paper_numbers as pn

B7_ROWS = ("b7_basis4", "b7_basis8", "b7_vars4", "b7_vars8", "b7_formula", "b7_dense_ratio",
           "b7_lateral_vars", "b7_star_vars", "b7_gram_red", "b7_total_vars", "b7_total_ratio")


def enumerate_basis(d, deg, constant):
    lo = 0 if constant else 1
    return sum(1 for k in range(lo, deg + 1) for _ in combinations_with_replacement(range(d), k))


def lean_gram_sizes():
    """Number of squares in each `set W` block of NineBusSparseSOS.lean, by lemma."""
    sizes, lemma, counting, n = {}, None, False, 0
    for line in (ROOT / "NineBusSparseSOS.lean").read_text(encoding="utf-8").splitlines():
        m = re.match(r"private lemma (\w+)", line)
        if m:
            lemma = m.group(1)
        if "set W : ℝ :=" in line:
            counting, n = True, 0
            continue
        if counting and ") ^ 2" in line:
            n += 1
        if counting and "have hW_nn" in line:
            sizes[lemma], counting = n, False
    return sizes


class TestBenchmark7Counts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = {r["id"]: r for r in pn.build_rows(numeric=False)}
        cls.tex = pn.tex_lines()

    def test_basis_size_from_dimension_and_degree(self):
        for d, expected in ((1, 3), (2, 9), (4, 34), (8, 164)):
            with self.subTest(d=d):
                self.assertEqual(enumerate_basis(d, 3, False), expected)
                self.assertEqual(pn.monomial_basis_size(d, 3, constant=False), expected)
        self.assertEqual(pn.monomial_basis_size(2, 3, constant=True), 10)
        self.assertEqual(pn.monomial_basis_size(2, 3, constant=False), 9)

    def test_counts_match_the_lean_certificate(self):
        sizes = lean_gram_sizes()
        self.assertEqual(sizes, {"clique1_head_decay": 9, "star_coupling_bound": 10,
                                 "clique23_lateral_decay": 9, "clique4_lateral_decay": 9})
        self.assertEqual(self.rows["b7_lateral_vars"]["regen"], pn.gram_entries(9))
        self.assertEqual(self.rows["b7_star_vars"]["regen"], pn.gram_entries(10))

    def test_rows_match_the_manuscript(self):
        rows = pn.finalize([dict(self.rows[rid]) for rid in B7_ROWS], self.tex)
        for r in rows:
            with self.subTest(row=r["id"]):
                self.assertEqual(r["status"], "matched", r)
        self.assertFalse(any(r["id"].startswith("b7_") and r["cmp"] == "ge" for r in self.rows.values()))

    def mutated(self, rid, old, new):
        row = dict(self.rows[rid])
        lines = self.tex.copy()
        index = pn.finalize([dict(row)], lines)[0]["tex_line_found"] - 1
        self.assertIn(old, lines[index])
        lines[index] = lines[index].replace(old, new)
        return pn.finalize([row], lines)[0]

    def test_formula_mutation_is_detected(self):
        result = self.mutated("b7_formula", r"\binom{d+3}{3}-1", r"\binom{d+3}{3}")
        self.assertEqual(result["status"], "mismatched")

    def test_ratio_mutation_is_detected(self):
        for new in ("23.3", "23.0", "246.0"):
            with self.subTest(new=new):
                self.assertEqual(self.mutated("b7_dense_ratio", "22.7", new)["status"], "mismatched")


if __name__ == "__main__":
    unittest.main()
