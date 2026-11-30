# Recorded validation evidence

The complete in-repository proof is verified by `../verify.py`. Each retained
record describes an actual process result; a stored log is not a substitute
for running that verifier again.

## Source build and public axiom audit

The source build recorded in the initial integration commit is still running.
A `running` JSON status is not a successful verification result. Its final
record and logs will be published when the process completes. The separately
recorded fresh canonical kernel replay below has already completed.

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
