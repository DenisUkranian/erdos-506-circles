# Third-party notices

## Independent Lean formalization

The formal replacement uses the separately authored development by **Rafał
Wrona**, repository
`https://github.com/rafalwronapl/erdos506-review-package-2026-08-16`, pinned at
commit `f647646e77e48c10cf7928d5203214b520537506`, under the Apache License 2.0.
The license is included as `formal/LICENSE-Wrona-Apache-2.0.txt`.

The bundle provides an explicit import-only patch and audit wrappers, not a
copy or authorship claim over the whole upstream proof. The Euclidean
circle-count bridge wrapper adapts the frozen upstream `Canonical.lean`
under a separate namespace, and the n=12 configuration assembly specializes
the frozen upstream `V1/Main.lean`. The original proof bodies are checked for
byte identity after the import changes. This distinct formal proof does not
certify the historical Python/C++/SAT implementation in this archive.

Lean 4.30.0 and pinned Mathlib and its dependencies are obtained separately
under their respective upstream licenses. They are not bundled as source or
compiled libraries here. See `formal/README.md` for exact pins and preparation.

## SAT runtime

The n=10 complete replay includes `cadical-wasm@0.1.2` under the MIT License.
Its upstream LICENSE and metadata are included unchanged in `packages/base.zip`.
The replay trusts this SAT backend; it does not claim an independently checked
DRAT/LRAT certificate for the reported UNSAT results.

## Python symbolic runtime

SymPy 1.14.0 and mpmath 1.3.0 are redistributed under their BSD-style licenses.
Their wheel metadata and license files are retained under
`packages/base.zip` in `third_party/python/`.
