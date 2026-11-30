# Reproducing the Erdős 506 Lean verification

This bundle checks the separately authored formalization by Rafał Wrona at
`rafalwronapl/erdos506-review-package-2026-08-16`, commit
`f647646e77e48c10cf7928d5203214b520537506`.

It preserves the original theorem statements and proof bodies. The explicit
`import-only.patch` replaces five `import Mathlib` statements with specific
imports and supplies imports in three downstream files that previously
obtained them transitively. `import-only-verification.json` records the
SHA-256 digest of the unchanged body of every affected file. The full upstream
development is fetched from its repository rather than copied into this bundle.

## What is checked

- `IndependentN12.euclidean_lower_bound`: every finite set of 12 points of
  the real Euclidean plane, not all collinear and not cospherical, determines
  at least 51 circles containing at least three selected points. Its statement
  uses `EuclideanSpace ℝ (Fin 2)`, actual Mathlib spheres, and `Set.ncard`.
- `Erdos506.Audit.n12_restored_kappa_nonnegative`: the restored-centre
  inequality `0 ≤ 11 + σ_p − ∑_s s ℓ_s(p)` for an admissible real
  12-point configuration. Real-plane Melchior is constructed internally.
- `Erdos506.erdos_506`: the full exact `IsLeast` endpoint for all `n ≥ 4`.
- `Independent506Audit.exact_all` and `exact_from_eight`: separately written
  statements in primitive Euclidean terms, with the numerical target stated
  independently of the upstream target definition.
- `Independent506Audit.n14_euclidean_lower`: every admissible finite set of
  14 real Euclidean points determines at least 73 circles, in the same
  literal sphere-count formulation. It follows from the full exact theorem.

The target is 8, 11, and 17 for `n = 6, 7, 8`, respectively; otherwise it is
`1 + Nat.choose (n - 1) 2 - (n - 1) / 2`. The second wrapper restricts to
`n ≥ 8`, leaving only the exceptional value at 8 and the uniform formula.

These statements do not assume finite-case solver results or geometric
principle callbacks. They do not certify Denis Paliy's Python/C++/SAT archive,
its generators, or its release files. The new wrappers attribute and use
Wrona's distinct proof.

## Run with a prepared source and dependency cache

Use Python 3, Git, and an installation of `elan`/Lean able to run the pinned
Lean **4.30.0** toolchain. Mathlib is pinned to
`c5ea00351c28e24afc9f0f84379aa41082b1188f`.

```bash
python3 verify.py --source /path/to/lean506-review --jobs 2
```

`--source` is the **repository root**, at the exact commit above. Its
`formalization/.lake/packages` must already contain the pinned dependencies
and their Lean 4.30.0 cache. The script creates an isolated detached worktree
next to that source. It applies the explicit import patch there and leaves
the prepared source's proof files unchanged. The dependency cache is shared
by a symlink; an existing project build is copied when preparing a new
worktree. The script does not request a cache download in this mode.

To reuse an existing isolated worktree, including its compiled project
modules, supply its path explicitly:

```bash
python3 verify.py --source /path/to/lean506-review \
  --work-dir /path/to/lean506-verified --jobs 2
```

The worktree must differ from the source. A previous worktree is accepted
only at the pinned commit with exactly the expected tracked import changes
and identical wrapper files. Reusing it avoids copying a second project
build. No workspace-specific path is required by the script.

The script checks the Lean release version and commit, all nine dependency
Git commits and clean tracked files, the patch SHA-256, the exact new import
blocks, and byte equality of all affected proof bodies with their frozen
Git blobs. It builds both endpoints, checks the literal wrappers in new
Lean invocations, and requires all eleven requested transitive axiom
reports to contain only `propext`, `Classical.choice`, and `Quot.sound`.
Unexpected source changes, missing reports, an extra axiom, or a nonzero
command exit prevent success.

After all required stages and any requested optional stage pass, the live
process prints exactly:

```text
ERDOS506_FORMAL_REPLAY=PASSED
```

Integrating verifiers must require both exit code 0 and that marker from
the current invocation. Stored logs document a past run and do not replace
a current invocation.

## Run from a new checkout

With network access, Git, and the pinned Lean toolchain available:

```bash
python3 verify.py --checkout /path/to/new-lean506-review --jobs 2
```

The path may be new or a previous checkout created by this script. This
mode clones the upstream repository when needed and fetches its pinned
dependencies/cache. It refuses to reset an existing checkout at a different
commit, overwrite different wrapper files, or accept unexpected tracked
changes. `--work-dir` is specific to the prepared `--source` mode.

## Optional fresh environment replay

Add `--fresh` to either command to invoke the bundled Lean 4.30 tool
`leanchecker --fresh Erdos506.Canonical`. This replays the imported environment
through the same Lean kernel into an empty environment. It is a further
kernel replay, not an independent kernel implementation. Without `--fresh`,
that extra replay is omitted and recorded as not requested. This optional
stage can take substantially longer than an incremental project build; a
requested replay must complete successfully before the success marker is
printed. The ordinary endpoint compilation and printed axiom audits are
still required in both modes.

Logs, commands, exit codes, elapsed times, source pins, and axiom lists are
written to a timestamped directory under `runs/`. The original audit's
confirmed outputs are under `verified_logs/`; see `STATUS.json` for exactly
which stages have completed. The recorded optional `leanchecker --fresh`
attempt was deliberately stopped at an approximately 20-minute time cap,
exit 130, without a completed replay or a proof-error diagnostic. It is
marked incomplete; the ordinary builds, literal wrappers, and all axiom
audits completed successfully.

`--jobs` sets `LEAN_NUM_THREADS`; memory usage and internal compiler
parallelism also depend on the toolchain and individual modules. The
recorded successful full build used a 9.7 GiB machine and a setting of 2,
after reducing the broad imports. The bundle contains source patches and
small proof wrappers, not a Lean installation or the large dependency cache.

## Source and licensing

The count bridge in `overlay/Erdos506/Audit/N12Euclidean.lean` is adapted from
the frozen upstream `Canonical.lean`, under a separate namespace. The
configuration proof assembly specializes the frozen upstream `V1/Main.lean`.
The package's Apache 2.0 license is included as
`LICENSE-Wrona-Apache-2.0.txt`. The import patch and small wrappers are included
for review; they do not replace attribution to the upstream author.
