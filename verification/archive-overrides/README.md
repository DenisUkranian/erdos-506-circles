# Erdős Problem 506 — corrected verification archive v1.0.3

This archive contains a repaired computer-assisted proof for **n=12** and a
reproducible **independent Lean proof of the full numerical theorem**. The
previous n=14 computational certificate is withdrawn. Its filenames and
historical source remain available for inspection, but its old global
entrypoints terminate with a noncertifying error.

## Run the checks

```bash
python3 verify.py
python3 verify_v102.py
python3 verify_v103.py
python3 verify.py --full --lean-source /path/to/prepared-upstream
python3 verify_fresh_critical.py --lean-source /path/to/prepared-upstream
```

The first command checks archive integrity, retained audit evidence, the value
table, and the complete supported n=12 proof. Its historical “quick” name does
not mean a hash-only check: it compiles C++ and regenerates the n=12 domain.
`verify_v102.py` retains its original filename for package and vendoring
checks. `verify_v103.py` checks extraction modes, the withdrawn n=14
entrypoints, formal bundle presence, and failed/missing-input regressions.
These structural checks do not perform a live Lean proof build.

Both full and fresh-critical verification require the pinned prepared Lean
source described in `formal/README.md`. `ERDOS506_LEAN_SOURCE` is the equivalent
environment variable. `--lean-work-dir PATH` (or `ERDOS506_LEAN_WORK_DIR`) selects
an isolated worktree whose sources and reusable caches are checked by the
formal verifier. The prepared source's proof files are not overwritten.
`--lean-fresh` additionally requests `leanchecker --fresh`; ordinary full
verification already requires the live Lean build and transitive axiom audit.
A retained transcript, an exit code without the live success marker, or a
missing source cannot complete either full entrypoint.

The full replay can take several hours. It executes the remaining active
computational packages and the independent formal endpoint. See
`FULL_REPLAY_AUDIT.md` for exactly what is regenerated and what remains a
retained-output check. The formal dependency cache is prepared separately;
see `REQUIREMENTS.md` before attempting an offline replay.

## What was corrected

The n=12 proof restores the realizable local row `(7,8,4,0)` and replaces
invalid fixed-initial-order exclusions with the restored-centre Melchior
argument. The complete domain has 920 raw profiles and two final profiles,
both excluded by fresh checked terminals. The independent corrected frontier
control regenerates 37,850 vectors. See `CHANGELOG_V103.md` and the n12
package's `FULL_PROOF.md`, `COMPLETE_DOMAIN_PROOF.md`, and `PROOF_DEPENDENCIES.md`.

The n=14 sigma-one computation counted initial crossings twice; corrected
search produces a verified positive pseudoline trace. Separate rooted quota
searches also lack complete cyclic-order coverage. These findings invalidate
the old computational certificate; they do not refute the value `f(14)=73`.
The current formal route uses Rafał Wrona's distinct proof over actual finite
sets in the real Euclidean plane, with explicit attribution and source pins.
It does not certify this archive's historical Python/C++/SAT implementation.

The n=15 orbit reader now rejects missing, incomplete, malformed, duplicate,
and out-of-range input, and requires the expected 13 orbit terminals. The
valid canonical inputs and mathematical search are unchanged.

## Historical provenance

See `HISTORICAL_WIP_NOTICE.md`. The n=13 WIP directory in the base recovery
package, the predecessor n=12 fixed-order engines, and the withdrawn n=14
computation are historical material. Their standalone old markers are not
current theorem certificates. All current source and data are covered by the
nested and outer manifests; hashes establish byte integrity, not mathematical
soundness. Existing archive roots and file paths are preserved.
