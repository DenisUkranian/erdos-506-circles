# Source provenance and verification scope

Upstream author: Rafał Wrona. Repository:
https://github.com/rafalwronapl/erdos506-review-package-2026-08-16

Frozen source commit: `f647646e77e48c10cf7928d5203214b520537506`.
The upstream Apache 2.0 license is included unchanged as
`LICENSE-Wrona-Apache-2.0.txt`. The upstream project is fetched for verification,
not vendored in this small bundle.

The eight-file `import-only.patch` changes imports only. It replaces five
broad Mathlib imports with selected dependencies and supplies three downstream
import lists. Every byte after each initial import block equals the frozen
upstream Git blob, checked by `verify.py` as well as the recorded digest file.

The small audit modules `N12Lower.lean` and `N12Euclidean.lean` adapt proof
assembly and the Euclidean count bridge from upstream `V1/Main.lean` and
`Canonical.lean`. `RestoredKappa.lean` specializes the upstream restored-centre
inequality and constructs its real-plane premise internally. The source-derived
material is distributed with the upstream Apache 2.0 license and attribution.
`IndependentEndpointAudit.lean` separately writes the original Euclidean
statement, its numerical target, and an explicit n=14 lower-bound statement,
and derives them from Wrona's checked canonical theorem. `N12Axioms.lean`
requests the corresponding theorem types and transitive axiom reports.

This bundle's replay was performed on 2026-11-30. Raw successful logs and
machine-readable pins are retained under `verified_logs/`. The original
unmodified source checkout remained unchanged; only a detached worktree
received the explicit import patch and new wrapper files.

These results concern Wrona's independent complete mathematical proof. They
do not formalize or validate Denis Paliy's older Python/C++/SAT generators,
searches, finite-case logs, or release archive. In particular, the literal
n=14 endpoint gives a distinct proof route; it is not a certificate for the
withdrawn legacy root-local engine.

The optional `leanchecker --fresh` stage, when requested, is an extra replay
with Lean's own kernel into an empty environment. It is not a second,
independently implemented kernel. `STATUS.json` records its actual status
separately from the already successful compilation and axiom audits.
