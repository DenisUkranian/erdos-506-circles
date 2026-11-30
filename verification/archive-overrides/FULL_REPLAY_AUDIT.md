# Full replay semantics — v1.0.3

```bash
python3 verify.py --full --lean-source /path/to/prepared-upstream
# Optional cache-safe isolated worktree and additional kernel replay:
python3 verify.py --full --lean-source /path/to/prepared-upstream \
  --lean-work-dir /path/to/isolated-worktree --lean-fresh
```

Full verification checks manifests, executes the independent formal verifier,
and invokes every remaining supported computational package. The source and
worktree may also be selected through `ERDOS506_LEAN_SOURCE` and
`ERDOS506_LEAN_WORK_DIR`. Full verification fails without the prepared source,
if the formal subprocess fails, or if its current stdout lacks the exact
`ERDOS506_FORMAL_REPLAY=PASSED` line. Retained formal logs cannot satisfy this
requirement.

## Required formal stage

`formal/verify.py` pins Rafał Wrona's upstream commit and Mathlib version,
checks that the explicit import patch preserves original proof bodies,
builds the endpoints, checks independent Euclidean statement wrappers, and
inspects their transitive axiom lists. Its n=14 endpoint replaces the withdrawn
historical computation; its full endpoint independently proves the entire
numerical result. This verifies a distinct mathematical proof, not the
archive's Python/C++/SAT algorithms.

`--lean-fresh` additionally asks `leanchecker --fresh` to replay the Canonical
environment through the same Lean kernel into an empty environment. It is an
extra kernel replay, not an independently implemented kernel. The ordinary
required stage already performs the live build and axiom checks. The
worktree verifier checks source pins and accepted changes before reuse;
`--lean-work-dir` is not permission to accept unrelated cached source.

## Computational stages

The dispatcher executes n=8, all n=9 branches, both sets of 61 AA/AB n=10 SAT
branches, the three n=11 phases, the corrected complete n=12 runner, the four
active n=13 packages, n=15, n=16, and the n>=17 verifier. The old n=14 fast and
extended runners are never dispatched. Their 86 sigma-one NO logs and
incomplete rooted quota searches cannot establish the current theorem.

For n=12, the fresh runner compiles sources, classifies all 120 local
candidates (including 514 negative rooted searches), regenerates all 39
corrected degree tables, checks the complete 920-profile domain reduction,
replays both final terminals, and counts an exact rational 51-circle
construction. Historical fixed-order terminals are not called and cannot
certify impossibility. The nested and retained outer n12 audit logs record
this repaired route.

The n=15 guarded orbit reader requires files for `t=17,16,15,14` containing
respectively `1,2,1,9` distinct valid families, for a total of 13. Missing,
empty, truncated, malformed, duplicate, and out-of-range input fails instead
of silently skipping cases. It does not replace the separate orbit coverage
argument or manifest checks.

Some unchanged n=13 checkers consume retained exhaustive-search output
ledgers rather than regenerate the underlying search or independently check
a proof-assistant certificate for each NO claim. Their successful invocation
must not be described as fresh exhaustive recomputation of every n=13 case.
The n=10 SAT replay also trusts its pinned solver; no independently checked
DRAT/LRAT certificate is claimed. The independent formal endpoint supplies a
separate proof route with different dependencies.

## Other entrypoints

`verify_fresh_critical.py --lean-source PATH` performs the mandatory formal
stage, then freshly replays n=9 and the complete n=10 SAT branches. It preserves
nested shell executable modes by extracting with `unzip`. It no longer
invokes the withdrawn n=14 computation and does not claim to replay every
other package. It accepts the same optional worktree and fresh-kernel flags.

`verify.py` without `--full` checks integrity, retained audit markers, values,
and the supported complete n=12 proof. `verify_v102.py` checks the preserved
package/vendor structure. `verify_v103.py` checks formal bundle presence,
missing-source rejection, executable extraction, retired n=14 exit codes,
and failed/missing-input regressions. None of these three commands alone is
a live verification of the independent Lean theorem.
