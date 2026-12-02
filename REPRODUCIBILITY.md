# Reproducibility protocol

## Available ten-point proof data

The 1 December run checked all 122 canonical cases. Its twelve group ZIPs contain all formulas, case records and checker logs. The runner removed 65 large LRAT traces. Its per-case records mark the other 57 as retained locally, but the packaging filter excluded all 57. Two earlier samples with the original formulas and LRAT bytes are available in the [sample archive](verification/audit/2026-12-01/finite/n10_certificate_samples.tar.gz). The [2 December audit](verification/audit/2026-12-02/README.md) records which checks were repeated.

## 1 December independent checks

The recently vendored full formalization has been removed. The corrected earlier
repository structure and frozen release bytes remain available. The new
[individual-case checks](verification/independent/README.md) and
[fresh audit record](verification/audit/2026-12-01/README.md) supplement that release.
The new `n=13,14,15` geometric arguments do not depend on an external all-`n`
formalization. Their Lean file proves explicitly conditional integer consequences.

The [repository-wide follow-up](verification/audit/2026-12-01/full-recheck/README.md)
records the later coverage corrections and separates newly executed work from
authenticated earlier evidence. The [47-stage finite replay guide](verification/independent/replay/FINITE_REPLAY.md)
includes the eight-point leave census, complete eleven-point domains and
membership linkage, both fifteen-point terminal runs and their rejection
controls. It does not include the separately certified 122 ten-point SAT cases.

```bash
python3 verification/independent/run_checks.py \
  --lean /path/to/lean-4.30.0-linux/bin/lean --n11-seven \
  --output /tmp/erdos506-independent
```

Omit `--lean` for the Python arithmetic checks, and omit `--n11-seven` if the
additional C++ rooted replay is not requested. The reported scope distinguishes
these modes. The older full dispatcher below deliberately retains the protocol
of its immutable release, including its external formal comparison.

### Fresh native n10 certificates and n13 searches

The [checker correction](verification/audit/2026-12-01/LRAT_CHECKER_CORRECTION.md) supersedes the previous C LRAT gate. Its old success messages are insufficient independent validation. The [completed replacement replay](verification/audit/2026-12-01/n10-cake-ci/46702530753-1/REPORT.md) checks all 122 canonical cases with native UNSAT, two DRAT stages and exact CakeML acceptance. The CI preparation and independent aggregate validator authenticate the sources, binaries, formulas, commands, logs and complete case inventory.

The [n10/n11 replay guide](verification/independent/replay/CERTIFIED_REPLAY.md)
provides pinned native solver/checker builds, geometric and case-coverage notes,
the complete 122-case certificate replay, and the M3 support regeneration.

The expanded [finite replay report](verification/audit/2026-12-01/finite-ci/46710284268-1/REPORT.md) records 47 fresh command stages and all 19 additional validation checks. It adds the complete eight-point leave census, the eleven-point B49--B54 domain, and the B51 membership census to the earlier successful [42-stage replay](verification/audit/2026-12-01/finite-ci/46705885601-1/REPORT.md). To reproduce the current supplement from the repository root, use new work and output directories:

```bash
python3 -I -B verification/independent/replay/run_finite_reaudit_ci.py \
  --work /tmp/erdos506-finite-work \
  --output /tmp/erdos506-finite-results --repo .
```

This command downloads and authenticates the immutable release, runs n8, n9,
the non-SAT n10 core, the three n11 phases and M3 linkage, full n15 regeneration,
the independent D0 census, strict h6/h7 checks and rejection controls, n16 and
the uniform tail. It records source integrity and preserves failed observations.
It does not repeat the separate n10 SAT sweep, n12, n13 or Lean checks.
The two dedicated workflows are `.github/workflows/n10-certificates.yml` and
`.github/workflows/finite-replay.yml`. Their publication steps prepare new review
branches; they do not overwrite main or historical release assets.

For all B80--B83 and local-v63 n13 searches, run from the repository root:

```bash
python3 verification/audit/2026-12-01/n13/scripts/prepare_fresh_n13.py \
  --archive verification/Erdos506.zip --workdir /tmp/erdos506-n13-fresh
python3 /tmp/erdos506-n13-fresh/scripts/run_all_fresh.py
```

The work directory must be new or empty. Source and input authentication runs
before and after the searches. The [n13 guide](verification/audit/2026-12-01/n13/patches/README.md)
also documents strict terminal wrappers and their regression controls. This
fresh replay is distinct from the frozen aggregate verifier below. It does not
claim to rerun the historical `B<=79` engines, whose mathematical role is
superseded by the independent restored-centre proof.

## Corrected object

Use `Erdos506.zip` from [release v1.0.3](https://github.com/DenisUkranian/erdos-506-circles/releases/tag/v1.0.3), SHA-256:

```text
851dbe38d070b2df1f877a4409eefb5a2933d586a7fa8511f58083c9851536fd
```

The predecessor `v1.0.2` archive remains unchanged with SHA-256 `100316dcf37b1f424cf93df9e36ab539a3e97c3fdb05c87d641fd181bffd6298`. Its twelve- and fourteen-point proof defects are explained in [ERRATA.md](ERRATA.md).

## Integrity and structural checks

Place the corrected archive at `verification/Erdos506.zip` and run:

```bash
bash verify_repository.sh
```

Expected markers include `ERDOS506_QUICK_AUDIT=PASSED`, `ERDOS506_V102_AUDIT=PASSED`, `ERDOS506_V103_AUDIT=PASSED`, and `ERDOS506_REPOSITORY_QUICK=PASSED`. The historical v1.0.2 script name is retained as a compatibility check. These markers do not mean all finite searches have just been rerun.

## Independent formal replay

Follow [verification/lean/README.md](verification/lean/README.md). The source is Rafał Wrona’s project at `f647646e77e48c10cf7928d5203214b520537506`, with Lean 4.30.0 and Mathlib `c5ea00351c28e24afc9f0f84379aa41082b1188f`. The disclosed eight-file patch changes imports only. No original proof body is changed.

```bash
python3 verification/lean/verify.py --checkout /path/to/lean506-review --jobs 2
```

This prepares the pinned project and builds the real Euclidean endpoints and their axiom audits. Network access may be needed to prepare the toolchain, source, and dependency cache. The full upstream development and toolchain are not vendored in `Erdos506.zip`. An already prepared pinned source can be used with `--source`; see the script’s help for reuse of an isolated worktree. `--fresh` requests an additional environment replay through Lean’s kernel.

## Frozen v1.0.3 full replay

```bash
bash verify_repository.sh --full --lean-source /path/to/lean506-review
```

Equivalently, after extracting the archive:

```bash
cd Erdos506
python3 verify.py --full --lean-source /path/to/lean506-review
```

In this frozen-release protocol, the formal stage must actually execute before `ERDOS506_FULL_REPLAY=PASSED` can be issued. No retained log substitutes for it. The legacy fourteen-point scripts explicitly stop as noncertifying; their old successful outputs are historical execution records. That protocol uses the separate Lean proof for fourteen points. The current independent manuscript instead establishes the result through the restored-centre argument in `verification/independent/n14-restored-centre-proof.md`.

The computational stages require Python 3, a C++ compiler, Node.js, Bash, and `unzip`. The archive retains the checksummed `cadical-wasm@0.1.2`, SymPy 1.14.0, and mpmath 1.3.0 dependencies. After Lean preparation, these replays can run offline. Do not use Python `-O`: required assertions must remain enabled. The current outer dispatchers and supplied audit helpers reject optimized execution; some archived inner helpers rely on assertions without such a guard.

The full path runs all 61 AA and 61 AB ten-point branches and the complete new twelve-point domain and terminal checks. Thirteen-point packages audit exact retained certificates at their documented scope; this is not a new billion-node search. Retain stdout, commands, source hashes, tool versions, and exit codes. A timeout, missing input, nonzero solver exit, or unrecognized solver response is not an impossibility certificate.

## Twelve-point proof alone

```bash
cd verification/n12
bash run_full.sh --regenerate
```

Expected final marker:

```text
ERDOS506_N12_COMPLETE=PASSED f12=51 proof=restored_melchior_complete_domain
```

This checks the full arithmetic domain, the restored-centre reduction, fresh B65 and B66 terminals, the exact 51-circle construction, corrected local classification, and compatibility degree tables. `--frontier-only` checks a strict subset and cannot emit the complete theorem marker. Legacy filenames such as `n12_allowed96.tsv` remain unchanged, although the corrected file has 97 rows.

## Deterministic archive reconstruction

```bash
python3 tools/build_repaired_archive.py \
  --source /path/to/v1.0.2/Erdos506.zip \
  --output /path/to/rebuilt/Erdos506.zip
```

The builder authenticates the predecessor, uses the frozen n12 manifest as an allowlist, applies reviewed base and outer overrides, preserves archive roots and executable modes, and refreshes active manifests. Compare the resulting hash with the corrected archive checksum above. Source ZIP reconstruction is documented in [paper/README.md](paper/README.md).

## What the audit establishes

The current completed runs and their boundaries are recorded in the [1 December audit](verification/audit/2026-12-01/README.md). [FINAL_RELEASE_AUDIT.md](FINAL_RELEASE_AUDIT.md) remains the earlier frozen-release record. Compilation and formal axiom checks, fresh enumeration, retained-certificate validation, historical invalid runs, and packaging checks are reported separately. A numerical probability such as 99.9% is not inferred from a count of successful tests.
