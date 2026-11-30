# Complete Lean formalization of Erdős problem 506

This directory contains the complete mathematical source needed to prove the
finite Euclidean circle problem, including the universal lower bound and an
attaining configuration for every `n >= 4`. The geometric proof is
**Rafał Wrona's independent Lean formalization**, integrated at the frozen
commit recorded in [PROVENANCE.md](PROVENANCE.md). The public interface added
here makes the original point-set statement, finiteness, positive circle
radius, and numerical specializations explicit.

The proof source is included in this repository. After cloning this project,
reproduction requires the pinned Lean toolchain and pinned general-purpose
dependencies, principally Mathlib. It does **not** fetch the geometric proof
from Wrona's repository.

## Mathematical statement

Let `P` be a finite set of `n` distinct points in the real Euclidean plane,
neither all collinear nor all concyclic. Count distinct circles of positive
radius containing at least three points of `P`. Collinear triples are allowed.
For every `n >= 4`, the minimum is

\[
f(n)=\begin{cases}
8,& n=6,\\
11,& n=7,\\
17,& n=8,\\
1+\binom{n-1}{2}-\left\lfloor\frac{n-1}{2}\right\rfloor,&\text{otherwise}.
\end{cases}
\]

The uniform expression therefore applies to all `n >= 9`, and also to 4 and
5. In particular, the exact minimum at 12 is **51**, at 13 is **61**, and at
14 is **73**. Each exact minimum includes both the inequality for every
admissible point set and the existence of a configuration attaining it.

The completely expanded statement is
`Erdos506.Complete.problem506` in
[CompleteSolution.lean](Erdos506/CompleteSolution.lean). Its type contains the
ordinary `EuclideanSpace ℝ (Fin 2)`, explicit `P.Finite`, exact point
cardinality, both nondegeneracy conditions, positive radius, and the numerical
answer. It has no assumed classification, incidence bound, solver output,
or existence theorem as a hypothesis.

The two exclusions are part of the precise interpretation of the problem;
they are the hypotheses of the
[Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/506.lean).
See [PROOF_MAP.md](PROOF_MAP.md) for the original-problem convention and the
full route from Euclidean geometry to the lower bound and sharpness.

## Public interface

Import the public root:

```lean
import Erdos506

#check Erdos506.Complete.problem506
#check Erdos506.Complete.exactMinimum
#check Erdos506.Complete.universalLowerBound
#check Erdos506.Complete.attainingConfiguration
#check Erdos506.Complete.minimumTwelve
```

All names below are in the `Erdos506.Complete` namespace.

| Declaration | Meaning |
| --- | --- |
| `problem506` | Fully expanded exact minimum for every `n >= 4`. |
| `exactMinimum`, `exactMinimum_finset` | The same result for finite `Set` and `Finset` interfaces. |
| `universalLowerBound` | Every admissible point set has at least `minimum n` circles. |
| `attainingConfiguration` | An admissible Euclidean point set attains the minimum for every allowed `n`. |
| `uniformMinimum` | Uniform formula for all `n >= 9`. |
| `smallMinimumValues`, `exceptionEight` | Values 3, 5, 8, 11, 17 for sizes 4 through 8. |
| `minimumTwelve`, `minimumThirteen`, `minimumFourteen` | Exact minima 51, 61, 73, each with sharpness. |
| `circles_finite`, `richSpheres_finite` | The counted families really are finite. |
| `circleCount_eq_canonical`, `attainableCounts_eq_finset` | The public definitions and the canonical proof count exactly the same objects. |
| `cospherical_iff_contained_in_properCircle` | On the theorem domain, concyclicity means containment in a positive-radius Euclidean circle. |

The finiteness theorems address the convention that `Set.ncard` returns zero
on an infinite set. No such convention is used to obtain a minimum here:
the relevant sets of points and counted circles are proved finite.

## Reproduce the verification

Requirements are Python 3.11 or later, Git, and Lean's `elan` toolchain
manager or an equivalent installation of the exact pinned Lean compiler.
The `lean-toolchain` file pins `leanprover/lean4:v4.30.0`; the verifier also
checks its compiler commit. Dependency URLs and exact commits are recorded in
[PINNED_DEPENDENCIES.json](PINNED_DEPENDENCIES.json) and
[lake-manifest.json](lake-manifest.json).

From this directory, prepare the dependencies and run the complete check:

```bash
python3 verify.py --prepare --jobs 1
```

`--prepare` explicitly allows the dependency and cache downloads. The cache
request is restricted to the external modules imported by the included
proof and their dependencies. The mathematical `Erdos506` sources already
reside here. This first run can take appreciable time and several gigabytes
of storage; it builds the full project source closure.

Once the pinned toolchain and dependencies are prepared, repeat the check
without the preparation/download stage:

```bash
python3 verify.py --jobs 1
```

The default mode checks that every dependency checkout is present and at
its recorded commit before invoking Lake, and passes `--no-cache` to Lake.
It fails on missing dependencies instead of preparing them automatically.
Use a locally installed pinned compiler when running without network access.

Successful completion prints exactly:

```text
ERDOS506_COMPLETE_FORMALIZATION=PASSED
```

Each invocation creates `runs/<timestamp>-<pid>/validation.json` and
individual command logs. A specific new output directory can be selected
with `--log-dir PATH`. The JSON records source hashes, the import closure,
dependency commits, actual commands, exit codes, timings, log hashes, and
all 20 transitive axiom reports. A failed stage records a failure and exits
nonzero without printing the success marker.

The repository's
[Complete Lean proof workflow](../.github/workflows/lean-complete.yml)
uses this command and preserves the run evidence as a workflow artifact.
It restores dependency caches, then builds the project sources. The
committed validation evidence is in
[validation/validation.json](validation/validation.json); its recorded
source-manifest digest identifies exactly which source snapshot was checked.

## What the verifier actually checks

The [verifier](verify.py) performs all of these gates:

1. Checks the exact source inventory and SHA-256 hashes in
   [SOURCE_MANIFEST.json](SOURCE_MANIFEST.json), including the toolchain,
   Lake configuration, dependency pins, original license, provenance,
   verification scripts, public source, and every imported proof source.
2. Reconstructs the original upstream source bytes from each of the eight
   recorded import-only modifications and its integration notice. Every
   original theorem statement and proof body must retain its frozen hash.
3. Traverses imports from `Erdos506.lean`. All 419 original canonical
   modules, the new public endpoint, and the public root must be present;
   the separate axiom-audit file is the only additional Lean source.
4. Rejects project-source proof holes, `axiom` declarations,
   `native_decide`, unsafe declarations, and the kernel-check bypass option.
   This lexical check excludes comments and strings and supplements the
   actual kernel and axiom checks; it does not replace them.
5. Checks all nine dependency revisions and rejects tracked dependency
   modifications or untracked Lean source files. Confirms the exact Lean
   version and compiler commit.
6. Actually runs `lake --no-cache --rehash build Erdos506` and elaborates
   [CompleteAxioms.lean](CompleteAxioms.lean) with warnings treated as errors.
   Every one of the 20 public declarations must have a transitive axiom
   report; only `propext`, `Classical.choice`, and `Quot.sound` are allowed.
7. Rechecks source and dependency integrity after the commands complete.

The main theorems do not depend on `sorryAx`, an assumed geometric result,
or a native-evaluation axiom. The three permitted axioms are Lean's usual
classical foundations: propositional extensionality, choice, and quotient
soundness. The definitional equality `minimum_eq_v1Target` needs no axioms.

## Additional kernel replay

For an extra check against manipulated compiled environments, run:

```bash
python3 verify.py --jobs 1 --fresh
```

This repeats the ordinary verification and additionally executes
`leanchecker --fresh Erdos506`. Lean's checker replays all constants in the
public root's imported environment into an empty environment. It is an
additional use of the same Lean kernel, not an independent proof assistant
or a verified implementation of that kernel. It can take substantially
longer than checking the project sources using prepared dependencies.

The optional replay has a separate recorded stage and only counts as
completed if its process exits successfully. A stopped or timed-out replay
is incomplete. A replay of `Erdos506.Canonical` checks that named upstream
environment; it must not be described as a replay of the later
`Erdos506.CompleteSolution` or `Erdos506` root.

## Source layout and maintenance

The imported canonical proof has 419 modules. The public endpoint and
root bring the compiled project closure to 421 modules; the separate
audit file makes 422 project `.lean` files in this directory. The original
broad upstream root imported additional experimental developments. Those
unused modules are outside this canonical proof closure and are not
needed to reproduce the theorem.

The retained `FanoBV` LRAT file is a historical upstream artifact. The
current included `FanoBV.lean` proof does not read it and does not use
`bv_decide` or `native_decide`; its proof steps are checked by Lean's kernel.
The artifact's bytes and provenance are nevertheless recorded.

After deliberately changing reviewed project inputs, a maintainer can run
`python3 freeze_manifest.py --write` to refresh the source hashes. This
command refuses changes to the frozen upstream proof bodies and dependency
pins. It neither verifies the modified mathematical proof nor authorizes
its publication: rerun `verify.py` afterward. CI never regenerates the
manifest automatically.

The earlier `verification/lean/` and release-archive verification bundles
remain as the frozen v1.0.3 material. This complete in-repository source
tree does not rename or replace those existing paths.

## Attribution and limits

The full geometric development is credited to Rafał Wrona under
[Apache License 2.0](LICENSE). [PROVENANCE.md](PROVENANCE.md) separates the
original proof, the eight import adjustments, and the new interface and
verification tooling. The original accompanying document is retained as
[UPSTREAM_README.md](UPSTREAM_README.md).

A passing run is an executable proof-checking result for the displayed
formal statement, conditional on Lean's kernel and its stated foundations.
It is not a numerical probability such as “99.9%”. The correspondence
between the informal wording and the explicit hypotheses still needs the
mathematical reading documented in [PROOF_MAP.md](PROOF_MAP.md). This
integration proves the geometric result using the credited independent
development; it does not assert that every paragraph of a separate paper
has been translated line by line into Lean.
