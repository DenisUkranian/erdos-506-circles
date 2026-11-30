# Recorded validation evidence

The complete in-repository proof is verified by `../verify.py`. Each retained
record describes an actual process result; a stored log is not a substitute
for running that verifier again.

## Source build and public axiom audit

The complete local verifier finished successfully on 30 November 2026.
The project build completed 3,538 Lake jobs with exit code 0; this incremental
run rebuilt 318 project modules and reused compatible outputs for unchanged
sources. The separate public audit checked all 20 required declarations.
The source build took 2,573.223 seconds, and the public axiom audit took
4.122 seconds. The live invocation printed
`ERDOS506_COMPLETE_FORMALIZATION=PASSED` only after every required gate passed.

`validation.json` and its referenced logs record the complete project build,
source/dependency integrity checks, and all 20 public theorem types and axiom
reports. Its source-manifest digest identifies the exact checked inputs.
The accompanying log may contain upstream style-linter warnings. They are
retained verbatim, and do not constitute a proof hole or compilation error.
The new public audit is elaborated with warnings treated as errors.

## Fresh canonical environment replay

`fresh-canonical-status.json` records a successful invocation of:

```bash
lake env leanchecker --fresh Erdos506.Canonical
```

The command finished with exit code 0 on 30 November 2026, after 1363.746
seconds. Its quiet log, `fresh-canonical.log`, is empty, as expected for a
successful nonverbose checker invocation. The process result, not the absence
of diagnostic text alone, establishes completion.

This run used the frozen upstream proof at commit
`f647646e77e48c10cf7928d5203214b520537506` with the previously disclosed eight
import adjustments, Lean 4.30.0, and the pinned dependencies. Every original
mathematical declaration in the newly included canonical dependency closure
has the same frozen body. The integration notices added to eight files do
not change those declarations.

The checker replayed the entire imported canonical environment, including
its library declarations, into an empty Lean kernel environment. This is an
additional check by Lean's kernel, not a different kernel implementation.
This result concerns `Erdos506.Canonical`; it is not described as a fresh
replay of the later public wrapper or `Erdos506` root. The new wrapper's
source compilation and transitive axiom audit are separate required checks.

## Additional public-module kernel replay

`public-kernel-status.json` and `public-kernel.log` record:

```bash
lake --no-cache env leanchecker -v Erdos506.CompleteSolution
```

This command completed with exit code 0 in 5.150 seconds. It rechecks the new
public module's declarations against its imported environment. The fresh
canonical replay and this public-module replay are distinct stages; together
with the complete source build and axiom audit, they cover the old geometric
proof and the new semantic interface. This is not described as a single
`leanchecker --fresh Erdos506` invocation. That complete-root mode is also
available through `../verify.py --fresh`.

## Negative controls

`negative-controls.json` and its referenced logs record three deliberately
invalid scratch examples. Their source text is preserved inside the JSON;
none of the invalid examples is a project Lean source.

| Control | Expected rejection actually observed |
| --- | --- |
| Assumed `fabricatedGeometry : False` | Lean permits explicit axioms, but the verifier's axiom gate rejects this custom result axiom. |
| `by sorry` | Lean returns exit code 1 with warnings treated as errors, and the axiom gate separately rejects `sorryAx`. |
| Twelve-point minimum changed to 52 | Lean returns exit code 1 because the proved type has minimum 51 and does not match 52. |

The production source manifest was checked before and after these controls
and remained unchanged. These expected failures check the verification
boundaries; they are not failures of the production theorem.

## Clean project build on GitHub

[GitHub Actions run 46505033349](https://github.com/DenisUkranian/erdos-506-circles/actions/runs/46505033349)
completed successfully for source commit
`5d89602b80f3000c2e966fff99eba2a9ea715bce`.
The fresh runner prepared the pinned library caches, built the included
project proof sources, and ran the complete verifier with `--prepare --jobs 2`.
No project build artifacts were restored. The live job log contains
`ERDOS506_COMPLETE_FORMALIZATION=PASSED`.

`github-actions.json` records the actual run and job conclusions, checked
commit, workflow steps, and artifact metadata. `github-actions.log` is the
retrieved completed job log. The downloadable workflow artifact contains the
CI run's detailed validation JSON and command logs. The receipt records the
artifact's server digest, without claiming a separate local download of its
binary ZIP.

The complete-root fresh replay option was not requested in this push run
and was correctly skipped. The successful local canonical and public-module
kernel replays are recorded separately above. The final evidence-only commit
does not change any proof source, verifier input, or dependency pin from the
successfully checked source commit.
