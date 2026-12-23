# Rules for agents working in this repository

These rules bind every agent (commander, workers, reviewers) and every
human contributor. If a rule here conflicts with a task brief, this
file wins; stop and tell the owner.

## 1. What this repository is

Lean 4 formalizations of Lyapunov certificates for specified microgrid
models, with numerical experiments and generators. CLAIMS.md records
the evidence and scope. Always distinguish a mathematical model from
operational feasibility, and a supplied trajectory from its existence.

## 2. Honesty rules

- State only what was checked. Every claim in `README.md` or
  `CLAIMS.md` names its evidence: a Lean theorem, a script, or a
  source that was opened.
- No claim of novelty unless a prior-art survey with opened sources
  supports it. "We did not find it elsewhere" is not novelty.
- Counts are not results. Never headline how many instances, files or
  commits exist.
- Before adding examples, check they are not corollaries of something
  already in the repository. Record the comparison in the contract.
  Redundant examples are not added.
- A failed heuristic search is not evidence of nonexistence. Say so
  wherever a negative search is reported.
- Preprints and maintained tables are labelled as such. Do not present
  an unrefereed bound as established.
- Before working on a target statement, check it is true: look for a
  small counterexample and for the exact statement in the literature.
- Plain wording. No praise adjectives, no "frontier", "breakthrough",
  "record", "novel", "revived".
- Any change to theorems, examples or statuses updates `CLAIMS.md` and
  `README.md` in the same leaf.

## 3. Evidence standard for Lean

- Kernel-checked proofs only: no `sorry`, no `native_decide`, no new
  `axiom` declarations. `#print axioms` must be a subset of
  `propext`, `Classical.choice`, `Quot.sound`.
- Hypotheses are explicit in the statement. A conditional theorem is
  described as conditional everywhere it is mentioned.
- A finite object is accepted only with a kernel `decide` proof and an
  independent recomputation in a stdlib Python script.
- Run the full `lake build` before integrating. A single-module build
  does not detect name collisions between files.

## 4. Branching (arbor convention, four levels)

Each level merges only into its parent, always through a GitHub pull
request. The commander merges leaf -> twig and twig -> branch pull
requests after verification. A branch merges into `main` only when
the problem's generalized layer is complete (see rule 4); until
then its pull request stays open for the owner. Agents never
force-push or rebase by hand.

| Level | Name | Parent | Purpose |
|---|---|---|---|
| Trunk | `main` | - | verified, reviewed results only |
| Branch | `branch/<problem>` | `main` | one problem area; backed by one GitHub issue acting as the epic |
| Twig | `twig/<problem>-<approach>` | its branch | one line of attack or sub-result; maps to one GitHub issue |
| Leaf | `leaf/<twig>-<step>` | its twig | smallest reviewable change |

Flow: leaf -> twig -> branch -> main, each step by pull request.

The approved problem areas are `microgrids` (inverter and network
models, certificates and verification) and `repo` (cross-cutting
build, CI, documentation and policy). Adding a problem area needs the
owner's agreement and an edit to this list.

A twig proceeds in order:

1. **Contract leaf** (`-01-contract`): the exact statement to prove or
   compute, written down (in the twig issue and, where useful, in a
   document in the repo), with the check that will decide success.
2. **Red-test leaf** (`-02-red-tests`): the tests written first,
   failing: a verifier script that imports or checks for the result
   and fails, or an equivalent failing check. `sorry` is never used,
   not even as a red test.
3. **Implementation leaves** (`-03-...`, `-04-...`): the work that
   turns the tests green, one reviewable step at a time. A twig is
   proposed for merging into its branch only when its tests are green
   and the full build passes.

Rules:

1. Nobody commits directly on `main`, on a branch or on a twig. All
   commits are made on a leaf.
2. A leaf branches from its twig and holds one reviewable change.
   If the description needs "and", split it.
3. A leaf merges into its twig and a twig into its branch by pull
   request opened and merged by the commander after verification.
   Merge commits only: no squash, no rebase merges.
4. A branch merges into `main`, by pull request, only when the
   problem is complete: every canonical generalized theorem for
   that problem is proved gaplessly (section 3), every conditional
   step is discharged or explicitly labelled in CLAIMS.md, the full
   build is green, and CLAIMS.md/README.md are updated. Until then
   `main` does not move for that problem and the pull request stays
   open for the owner. The commander merges the pull request only
   when these criteria are met and recorded in the pull-request
   body.
5. Keep twigs and branches current by pull requests from `main`
   (merge `main` down through the levels), never by moving refs.
   Never use `git branch -f` on `main`, a branch or a twig.
6. Leaves and twigs are pushed to the remote while open. After a
   merge is accepted the owner or commander deletes the source
   branch.
7. Agents must never rewrite pushed history (rebase, reset, force-push).
8. `.githooks/pre-push` enforces the naming and merge-only rules. `.githooks/pre-commit` additionally requires a
   CLAIMS.md or README.md change in any commit that changes
   `*.lean` (escape hatch `ALLOW_NO_DOCS=1`, noted in the
   commit message).
   Enable it once per clone with `git config core.hooksPath
   .githooks`. Do not bypass it with `--no-verify`.

## 5. Commit and pull-request messages

Leaf commit:

```
<kind>(<problem>): <what changed, in plain words>

Why: <one or two sentences>
Checks: <command> -> <result>
Limits: <what this does not show>
```

Pull-request titles (they become the merge commit subject):

- leaf into twig: `Merge leaf/<twig>-<step> into twig/<twig>`
- twig into branch: `Merge twig/<twig> into branch/<problem>`
- branch into main: `Merge branch/<problem>: <milestone>`

The pull-request body repeats the checks that were run and their
results, and the limits. Only list checks actually run on that tree.

## 6. Roles

- **Commander** owns design, target selection, verification, opening
  pull requests and everything reported to the owner. The commander
  commits on leaves, pushes leaf, twig and branch refs, and merges
  leaf -> twig and twig -> branch pull requests after verification.
  Branch -> main merges only under rule 4 above.
- **Workers** edit only the files named in their brief, in the leaf's
  worktree. Workers never commit, merge, push, rebase, delete data
  outside their brief, or start other agents.
- **Reviewers** are independent of whoever produced the change and
  only report.
- Every brief has: Mission, End state, Own, Do, Follow, Don't, Verify,
  Report, Stop if. No dispatch without End state and Verify.
- When more than one worker edits at the same time, each works in its
  own git worktree on its own leaf, with disjoint files.
- At most 25 workers run at the same time. Work beyond that queues and
  starts as slots free. (Owner decision, 14 Dec 2026. A commander
  session whose own instructions impose a lower cap still obeys the
  lower cap.)
- A worker report is a claim. Before opening a pull request, the
  commander reads the diff, re-runs the checks, recomputes
  mathematical objects independently and runs the full build.
- Deleting data, rewriting history and anything else irreversible
  waits for the owner.

## 7. Tools

- Run third-party solvers and services in Docker where possible:
  pinned image digest, no privileged mode, only the mounts needed.
- Where Docker is not possible, verify the source and checksum, pin
  the version and install into an isolated environment.
- Record tool, version, command and seed with any result that depends
  on them.

## 8. Before starting work on a problem

1. Read `CLAIMS.md` and the problem's entry in `open_problems.md`.
2. Open the primary sources for the exact case. Find out which known
   method stops there and why.
3. Check small cases by hand or by script.
4. Write down what a positive result, a negative result and a
   redundant result would each look like, and how each would be
   checked.
5. Only then create the twig (contract first), then its leaves.
