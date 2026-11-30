# Requirements

Use a Unix-like system with Python 3.10+, Bash, `sha256sum`, `unzip`, and GNU
C++ supporting C++17/C++20. Even `python3 verify.py` (the historical quick
entrypoint) executes the complete repaired n=12 source checks and therefore
needs the C++ compiler. `verify_v103.py` also compiles a small guarded n=15
terminal for its negative controls.

The full and fresh-critical computational replay additionally need Node.js
18+. SymPy 1.14.0, mpmath 1.3.0, and cadical-wasm 0.1.2 are vendored and
checksummed inside the archive. The unchanged computational packages do not
require a package download during replay.

## Required independent Lean stage

Full and fresh-critical verification require Git, the pinned Lean **4.30.0**
toolchain (`lake` and `lean` on PATH, normally through `elan`), and a prepared
checkout of Rafał Wrona's upstream formalization at commit
`f647646e77e48c10cf7928d5203214b520537506`. Mathlib is pinned to
`c5ea00351c28e24afc9f0f84379aa41082b1188f`. Its dependencies and Mathlib cache
must already be available when using `--lean-source PATH`.

The formal source and dependencies are not vendored in the computational ZIP.
Initial source/cache preparation may require network access. Follow
`formal/README.md`; an offline replay is possible only after those dependencies
have been prepared. The formal verifier creates or validates an isolated
worktree rather than modifying the prepared source's proof files.

Pass `--lean-work-dir PATH` (or `ERDOS506_LEAN_WORK_DIR`) to choose that
worktree. Existing contents must satisfy the formal verifier's pin and change
checks. `--lean-fresh` additionally requires the toolchain's `leanchecker` and
replays the imported Canonical environment through the same kernel. This
extra replay is optional; the ordinary build and axiom audit are mandatory.

Long SAT branches can make the full computational replay take several hours.
An interrupted, failed, unknown or timed-out run is incomplete and cannot
produce the current full success marker.
