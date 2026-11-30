# Provenance of the complete formal proof

## Original mathematical development

The included geometric proof is **Rafał Wrona's independent Lean
formalization**, sourced from:

- Repository: [rafalwronapl/erdos506-review-package-2026-08-16](https://github.com/rafalwronapl/erdos506-review-package-2026-08-16).
- Frozen commit: [`f647646e77e48c10cf7928d5203214b520537506`](https://github.com/rafalwronapl/erdos506-review-package-2026-08-16/tree/f647646e77e48c10cf7928d5203214b520537506).
- Original formal target: `Erdos506.erdos_506` in `Erdos506/Canonical.lean`.
- Original project license: Apache License 2.0, preserved verbatim as [LICENSE](LICENSE).
- Original formalization README: preserved verbatim as [UPSTREAM_README.md](UPSTREAM_README.md).

The canonical theorem already proves the exact minimum for every `n >= 4`,
including lower bounds and attaining Euclidean configurations. The present
integration does not claim authorship of that underlying proof.

## Exactly what is included

Starting at `Erdos506.Canonical`, following every internal `Erdos506.*`
import yields **419 source modules**. All of them are included in this
directory. Every referenced internal proof module is available locally.
Only Lean, Mathlib, and their pinned general-purpose libraries remain
external dependencies.

The frozen source inventory is in [UPSTREAM_FILES.json](UPSTREAM_FILES.json).
It records the original repository path and SHA-256 for each of these
419 modules, the original license and formalization README, and the one
retained LRAT artifact. Thus 422 original tracked files have independently
recorded provenance. The original broad upstream `Erdos506.lean` root is
not copied: it also imported unused experimental developments. The local
root imports the canonical proof through the new complete public endpoint.

The LRAT artifact is
`Erdos506/Finite/FanoBV.lean-Erdos506.Finite.fanoBV_classification-60-2.lrat`.
It is retained for source history. The current included `FanoBV.lean`
contains an ordinary kernel proof and does not reference that file or
invoke `bv_decide`. No external SAT certificate is silently required by
the public theorem. The unused upstream module containing `native_decide`
is outside the canonical closure and is not included.

## Import-only integration changes

Eight original modules have narrowed or completed import declarations.
These changes were first audited in the v1.0.3 verification bundle. The
complete original theorem statements and proof bodies are unchanged.
Each modified file now carries a prominent integration notice describing
the import adjustment and referring to this document.

| Source module | Import adjustment |
| --- | --- |
| `Finite/BitVecCounts.lean` | Replaces broad `Mathlib` import with explicit bit-vector, finite-cardinality, and finite-sum dependencies. |
| `Finite/FanoBV.lean` | Replaces broad `Mathlib` import with the bit-vector and tactic dependencies actually needed. |
| `Finite/FanoDesign.lean` | Adds the `FinCases` tactic import. |
| `Finite/SixFiveBV.lean` | Replaces broad `Mathlib` import with the required core bit-vector lemmas. |
| `Finite/SixFiveClassification.lean` | Makes finite-enumeration, finite-sum, and tactic imports explicit. |
| `Finite/UngarSixWeightedIntervals.lean` | Replaces broad `Mathlib` import with matrix notation and `FinCases`. |
| `Incidence/MelchiorCombinatorics.lean` | Replaces broad `Mathlib` import with the required finite-sum, finite-cardinality, and arithmetic dependencies. |
| `Incidence/RealProjectiveArrangementTopology.lean` | Adds `Mathlib.Data.Real.StarOrdered`. |

All paths in the table are relative to `Erdos506/`.

[UPSTREAM_FILES.json](UPSTREAM_FILES.json) records the exact old import
prefix, new import prefix, integration notice, original proof-body hash,
and original whole-file hash for each changed file. During verification,
the notice is removed, the exact original import prefix is restored in
memory, and the reconstructed bytes must match the frozen original hash.
The remaining original source files must match their original bytes
directly. This procedure requires no network request or upstream checkout.

The earlier import-only patch remains at
[`verification/lean/import-only.patch`](../verification/lean/import-only.patch)
with SHA-256
`1653b84a8ff6914c1d05067f56b6d4d753343fd7c3242966f29657202bdef905`.
That frozen v1.0.3 bundle is not rewritten by this integration.

## New material in this repository

The following files are local additions around the credited proof:

| File | Purpose |
| --- | --- |
| [Erdos506/CompleteSolution.lean](Erdos506/CompleteSolution.lean) | Explicit original-problem interface; positive-radius, finiteness, and finite-set bridges; expanded exact theorem and numerical corollaries. |
| [Erdos506.lean](Erdos506.lean) | Public library root importing the complete endpoint. |
| [CompleteAxioms.lean](CompleteAxioms.lean) | Actual type checks and transitive axiom reports for 20 public declarations. |
| [verify.py](verify.py) | Source/pin/provenance checks, full project build, required axiom audit, optional fresh kernel replay, and machine-readable evidence. |
| [freeze_manifest.py](freeze_manifest.py) | Explicit maintenance command for source hashes; not run automatically during verification. |
| [SOURCE_MANIFEST.json](SOURCE_MANIFEST.json) | Exact included proof, license, configuration, provenance, and verification-script inputs. |
| [PINNED_DEPENDENCIES.json](PINNED_DEPENDENCIES.json) | Lean compiler and dependency revisions. |
| [PROOF_MAP.md](PROOF_MAP.md) | Mathematical statement review and map of the lower-bound and sharpness proof. |

The public bridges add no geometric assumption. In particular, the complete
theorem does not take the lower bound, a finite case classification, or
attainment as an input hypothesis. They are proved in the included source
closure and used through the canonical theorem.

The Lake configuration was also adjusted to pin Mathlib directly to its
exact commit, instead of only naming its release tag. The committed
`lake-manifest.json` preserves all nine exact dependency revisions, with
the direct Mathlib `inputRev` made consistent with the configuration.

The integration additions in this `formalization/` directory are supplied
under the same Apache License 2.0. The original copyright and author
notices present in the source are retained. The repository's other
materials keep their existing provenance and licensing.

## Pinned environment

| Component | Exact pin |
| --- | --- |
| Lean toolchain | `leanprover/lean4:v4.30.0` |
| Lean compiler commit | `d024af099ca4bf2c86f649261ebf59565dc8c622` |
| Mathlib | `c5ea00351c28e24afc9f0f84379aa41082b1188f` |
| Plausible | `a456461b368b71d2accd95234832cd9c174b5437` |
| LeanSearchClient | `c5d5b8fe6e5158def25cd28eb94e4141ad97c843` |
| ImportGraph | `515cf9d0c00ece5e661f6de4326a53dedc1e8ea1` |
| ProofWidgets | `a84b3e2475d5c5ab979567b1ad8aea21b764bcf8` |
| Aesop | `558915ae105bfd8074e22d597613d1961822adc2` |
| Qq | `a6e6c34c4ef182f83b219a3a5a385f51f44bdc4c` |
| Batteries | `32dc18cde3684679f3c003de608743b57498c56f` |
| Cli | `6b907cf12b2e445ccb7c24bc208ef04a1f39e84c` |

Repository URLs for every dependency are included in
[PINNED_DEPENDENCIES.json](PINNED_DEPENDENCIES.json). Their own licenses
remain in their upstream checkouts; they are not relicensed by this
integration.

## Interpreting validation evidence

The [README](README.md) documents the reproducible commands. A successful
run records the exact source-manifest hash and each actual process result.
All 20 required public axiom reports must be present and can contain only
`propext`, `Classical.choice`, and `Quot.sound`. A missing report,
`sorryAx`, a custom assumed-result axiom, a modified source input, or a
different dependency pin causes failure.

The additional `--fresh` check replays the specified compiled environment
through Lean's kernel. A separate replay of `Erdos506.Canonical` concerns
that precise imported environment; the new wrapper and root require their
own checked build and axiom reports. Run records distinguish these targets
and do not report interrupted work as completed verification.

Formal correctness here concerns the theorem and hypotheses visible in
the Lean source. This integration is a complete proof of that geometric
statement using Wrona's credited development. It is not a claim that the
independent development reproduces every intermediate argument of this
repository's separate paper.
