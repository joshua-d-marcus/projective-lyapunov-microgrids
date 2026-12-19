# Checking manuscript comparisons

[Issue #28](https://github.com/joshua-d-marcus/projective-lyapunov-microgrids/issues/28)

The manuscript checker at 4bf86e8 accepts a regenerated 0.5 for the exact fraction 1/20, misses a sign reversal in the Table 1 gain, and reports the same sweep summary when a nonbaseline winner changes. See scripts/paper_numbers.py, especially load_family_sweep, locate and finalize.

Acceptance for twig/microgrids-reporting under #25

- Compute the exact rows as rational values and compare to the printed fractions.
- Reject a reversed Table 1 gain even if an unrelated copy of the target number is nearby.
- Recompute the projective entry wins across all saved sweep rows with the generator's 0.5% threshold. Detect disagreements with the winner column.
- Run the mutation tests and the unchanged manuscript checks. The current saved results should pass. A false match leaves the task open. Existing tests verify the unmodified values, which does not exercise these mutations.

Limits include the saved solver outputs and the fixed set of manuscript rows. This work does not assert optimality or add a Lean result.

Run `python3 -m unittest discover -s tests -v` with the pinned dependencies.
Check the unchanged manuscript with `python3 scripts/paper_numbers.py --require-logs --out /tmp/paper_numbers.csv`
using the saved logs. Keep this comparison distinct from a fresh solver run.
