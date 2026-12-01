# Third-party notices

The manuscript cites mathematical results by Erdős, Elliott, Purdy–Smith, Burr–Grünbaum–Sloane, Kelly–Moser, Csima–Sawyer, Langer, de Zeeuw, Cuntz, Shnurnikov, Dumnicki et al., Kühne–Szemberg–Tutaj-Gasińska, and others. Citations do not transfer copyright. The archive does not intentionally redistribute journal articles.

## Independent Lean formalization

Rafał Wrona’s [erdos506-review-package-2026-08-16](https://github.com/rafalwronapl/erdos506-review-package-2026-08-16), pinned to commit `f647646e77e48c10cf7928d5203214b520537506`, is separately authored and licensed under Apache 2.0. The reproduction bundle retains that attribution and includes [the license](verification/lean/LICENSE-Wrona-Apache-2.0.txt). Its imported or adapted code remains subject to that license, irrespective of this repository’s MIT software license.

The disclosed patch changes imports in eight upstream files; no original proof body or theorem statement is changed. The small audit wrappers make the real Euclidean statement and numerical formula explicit and use Wrona’s independently developed proof. They do not imply that the original computational archive was formalized or independently certified by its author.

The full upstream repository, Lean toolchain, and Mathlib dependencies are fetched separately using pinned versions. Their own licenses apply. See `verification/lean/README.md` for exact provenance.

## Vendored computational dependencies

The historical base package retains checksummed `cadical-wasm@0.1.2`, SymPy 1.14.0, and mpmath 1.3.0, with their existing package license and notice files. This correction does not change their source or remove their notices. Exact dependency provenance remains in the nested package.
