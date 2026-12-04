<a name="reproducibility-protocol"></a>

# Reproducing the results

Run the commands below from the repository root on Linux with Python 3.10+, Bash, a C++17 compiler, `unzip` and `sha256sum`. Use Python with assertions enabled. The paths created with `mktemp` give each run a fresh output directory. [Proofs by case](README.md#proofs-by-case)

## Twelve-point proof alone

```bash
bash verification/n12/run_full.sh --regenerate
```

This runs the corrected local classification, the complete profile reduction, both terminal searches and an exact rational construction of 51 circles. The final line is `ERDOS506_N12_COMPLETE=PASSED f12=51 proof=restored_melchior_complete_domain`. The geometric inputs and their roles are listed in the [proof dependency ledger](verification/n12/PROOF_DEPENDENCIES.md).

<a name="1-december-independent-checks"></a>

## Individual cases and Lean arithmetic

```bash
audit_dir=$(mktemp -d)
python3 verification/independent/run_checks.py --n11-seven \
  --lean /path/to/lean-4.30.0-linux/bin/lean \
  --output "$audit_dir/individual"
```

Supply the path to a Lean 4.30.0 executable. The command checks the integer arguments for 11, 13, 14 and 15 points, runs the 50 additional rooted eleven-point instances and checks the axioms of nine Lean theorems. For the Python-only checks, omit both `--lean` and its path and `--n11-seven`. The geometric reductions and the external incidence theorems used by the arithmetic are specified in the [individual proof notes](verification/independent/README.md).

## Finite replay

```bash
audit_dir=$(mktemp -d)
python3 -I -B verification/independent/replay/run_finite_reaudit_ci.py \
  --work "$audit_dir/work" --output "$audit_dir/results" --repo .
python3 -I -B verification/independent/replay/test_finite_terminal_protocol.py
```

The driver downloads and authenticates the tagged input. Its 47 stages cover 8, 9, the non-SAT core for 10, the eleven-point profiles and membership cases, the fifteen-point enumeration, 16 and the uniform bound. The driver writes `RESULTS.json` with commands, exit codes, checksums and the scope of each check. The uniform argument for infinitely many sizes is in the manuscript. [Replay details](verification/independent/replay/FINITE_REPLAY.md) · [Uniform proof](paper/main-sections/05-the-uniform-range-n-ge17.tex)

<a name="fresh-native-n10-certificates-and-n13-searches"></a>

## Available ten-point proof data

The 122 SAT instances belong to a geometric subproblem for ten points. The proof also needs the case split, the geometric assumptions encoded in the formulas and the other metric branches. [Case coverage](verification/independent/replay/N10_CASE_COVERAGE.md) · [Geometric cuts](verification/independent/replay/N10_METRIC_CUTS.md)

| To check | Input or command |
|---|---|
| Inspect all 61 AA and 61 AB formulas and their recorded solver and checker output | [Twelve group ZIPs in the evidence bundle](verification/audit/2026-12-01/n10-cake-ci/46702530753-1/n10-ci-evidence.zip) · [Case inventory](verification/audit/2026-12-01/n10-cake-ci/46702530753-1/RESULTS.json) |
| Check two downloadable LRAT proofs against their exact CNFs | [Two proof-and-formula pairs from an earlier run](verification/audit/2026-12-01/finite/n10_certificate_samples.tar.gz) |
| Generate and check the proof bytes for all 122 instances | [Pinned native tools and complete replay commands](verification/independent/replay/CERTIFIED_REPLAY.md) |
| Check the complementary $5+5$ metric calculation | [Exact common-pole calculation](verification/independent/replay/FINITE_REPLAY.md#independent-n10-metric-supplement) |

The group ZIPs contain formulas, records and logs. They contain zero canonical LRAT traces. The full 122-case solver and CakeML execution is documented in the [run report](verification/audit/2026-12-01/n10-cake-ci/46702530753-1/REPORT.md). [File inventory and availability](verification/audit/2026-12-02/README.md#what-is-actually-downloadable-for-ten-points)

<a name="corrected-object"></a>
<a name="integrity-and-structural-checks"></a>

## Checking the tagged input archive

Download the tagged `Erdos506.zip` to `verification/`, then run the repository verifier.

```bash
curl --fail --location --output verification/Erdos506.zip \
  https://github.com/DenisUkranian/erdos-506-circles/releases/download/v1.0.3/Erdos506.zip
bash verify_repository.sh
```

The script checks the [published SHA-256](verification/Erdos506.zip.sha256), the internal manifests, the corrected twelve-point proof and the archive’s structural controls. The final marker is `ERDOS506_REPOSITORY_QUICK=PASSED`. Use the finite and SAT protocols above to execute the additional searches.

## Independent formal replay

Rafał Wrona’s full Euclidean proof has its own pinned Lean and Mathlib source, build instructions and axiom reports. [Optional external replay](verification/lean/README.md)

<a name="deterministic-archive-reconstruction"></a>
<a name="frozen-v103-full-replay"></a>
<a name="what-the-audit-establishes"></a>

## Recorded runs and earlier protocols

[Audit evidence by scope](verification/audit/README.md) · [Frozen full dispatcher, archive reconstruction and supplementary thirteen-point searches](history/README.md#replaying-an-earlier-version)
