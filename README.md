# Erdős Problem 506 — minimum circles determined by planar points

[![status](https://img.shields.io/badge/status-corrected%20public%20preprint-blue)](#status)
[![verification](https://img.shields.io/badge/verification-exact%20replay%20%2B%20Lean-brightgreen)](#verification)
[![Complete Lean proof](https://github.com/DenisUkranian/erdos-506-circles/actions/workflows/lean-complete.yml/badge.svg)](https://github.com/DenisUkranian/erdos-506-circles/actions/workflows/lean-complete.yml)
[![release](https://img.shields.io/badge/release-v1.0.3-blue)](https://github.com/DenisUkranian/erdos-506-circles/releases/tag/v1.0.3)

This repository accompanies the preprint **“The Minimum Number of Circles Determined by Planar Point Sets under the Elliott–Purdy–Smith Convention”** by **Denis Paliy** (Independent researcher, Kyiv, Ukraine).

**Correction dated 30 November 2026:** the audit found substantive defects in the previous twelve-point proof and the previous fourteen-point computational certificate. Version `v1.0.3` supplies a replacement twelve-point proof and withdraws the defective fourteen-point certificate from the active verification path. The mathematical values are unchanged. A separately authored full Lean proof by Rafał Wrona was compiled and checked against literal Euclidean statements. Read [ERRATA.md](ERRATA.md) for the errors, witnesses, repair, and verification boundaries.

[Erdős Problem 506](https://www.erdosproblems.com/506) asks for the minimum number of distinct proper circles determined by triples of points when the points are neither all collinear nor all concyclic. The later paper by Stijn Cambie, Denis Paliy and Rafał Wrona gives short proofs for eight points and every size at least fifteen: [Short Proofs for the Minimum Number of Determined Circles](https://arxiv.org/abs/2610.18918). Its reference to the older archive remains a reference to that historical version; this correction must be read alongside it.

[Project page with the nine-point circle construction](https://denisukranian.github.io/erdos-506-circles/).

## Complete Lean proof in this repository

The complete original-problem proof is now included in [`formalization/`](formalization/README.md): the full dependency chain of Rafał Wrona's independently authored geometric proof, an explicit Euclidean public theorem, and reproducible verification. A separate checkout of the proof author's repository is no longer needed for this mathematical proof. The historical `verification/lean/` reproduction bundle remains available unchanged.

The public theorem [`Erdos506.Complete.problem506`](formalization/Erdos506/CompleteSolution.lean) proves the **exact minimum for every `n >= 4`**, including a lower bound for every admissible real point set and an attaining configuration at every size. It explicitly counts distinct positive-radius circles through at least three selected points. Additional theorems prove that the counted circle set is finite and that the finite-set and geometric definitions agree.

With Python 3.11+, Git, and `elan` installed, run:

```bash
cd formalization
python3 verify.py --prepare --jobs 1
```

The toolchain and all dependencies are pinned. After preparation, `python3 verify.py --jobs 1` runs against the local dependencies. The verifier builds the full proof from the included Lean sources and checks the actual transitive axioms of all public statements. The optional `--fresh` flag additionally replays the final imported environment through an empty Lean kernel environment. See the [proof map](formalization/PROOF_MAP.md), [source provenance](formalization/PROVENANCE.md), and [verification instructions](formalization/README.md).

The underlying geometric proof is credited to **Rafał Wrona**, under Apache 2.0. The integration and new semantic bridges do not change authorship of that proof or retroactively certify the withdrawn historical computational argument.

## Result

For distinct planar points that are neither all collinear nor all concyclic, counting proper Euclidean circles containing at least three selected points:

- `f(4) = 3`, `f(5) = 5`, `f(6) = 8`, `f(7) = 11`, and `f(8) = 17`;
- for every `n >= 9`, `f(n) = 1 + C(n-1,2) - floor((n-1)/2)`.

In particular, `f(12) = 51`, `f(13) = 61`, and `f(14) = 73`.

The replacement `n=12` proof starts with all 920 profiles in its stated domain and reduces them to 42, then 13, then two terminal profiles. Both terminals are checked afresh, and an exact rational configuration attains 51. The former fixed-order rejection is not used. See [the complete argument](verification/n12/FULL_PROOF.md) and [its dependency ledger](verification/n12/PROOF_DEPENDENCIES.md).

## Current release

The corrected release is [`v1.0.3`](https://github.com/DenisUkranian/erdos-506-circles/releases/tag/v1.0.3). The existing asset names are preserved:

- [`Erdos506.zip`](https://github.com/DenisUkranian/erdos-506-circles/releases/download/v1.0.3/Erdos506.zip) and [checksum](https://github.com/DenisUkranian/erdos-506-circles/releases/download/v1.0.3/Erdos506.zip.sha256);
- [`erdos506_preprint.pdf`](https://github.com/DenisUkranian/erdos-506-circles/releases/download/v1.0.3/erdos506_preprint.pdf);
- [`erdos506_computational_supplement.pdf`](https://github.com/DenisUkranian/erdos-506-circles/releases/download/v1.0.3/erdos506_computational_supplement.pdf);
- [`arxiv-source.zip`](https://github.com/DenisUkranian/erdos-506-circles/releases/download/v1.0.3/arxiv-source.zip) and [`supplement-source.zip`](https://github.com/DenisUkranian/erdos-506-circles/releases/download/v1.0.3/supplement-source.zip);
- [`Erdos506_AUDIT_v1.0.3.zip`](https://github.com/DenisUkranian/erdos-506-circles/releases/download/v1.0.3/Erdos506_AUDIT_v1.0.3.zip), its checksum, and [`ASSET_SHA256SUMS.txt`](ASSET_SHA256SUMS.txt).

A stable link to the current archive is [releases/latest/download/Erdos506.zip](https://github.com/DenisUkranian/erdos-506-circles/releases/latest/download/Erdos506.zip).

The repository name, manuscript titles, original paths, historical tags, and historical release assets are preserved. Old links remain valid for their historical bytes. In particular, a link pinned to `v1.0.2` does not silently become a link to the corrected proof. The current editable [manuscript](paper/main.tex) and [supplement](paper/supplement.tex) explain the correction.

## Verification

The corrected `Erdos506.zip` SHA-256 is:

```text
851dbe38d070b2df1f877a4409eefb5a2933d586a7fa8511f58083c9851536fd
```

Download it to `verification/Erdos506.zip`, then run the integrity and structural checks:

```bash
bash verify_repository.sh
```

For a complete active replay, prepare the pinned Lean source and dependencies as described in [verification/lean/README.md](verification/lean/README.md), then run:

```bash
bash verify_repository.sh --full --lean-source /path/to/lean506-review
```

The full dispatcher executes the formal verification and the active computational packages. It refuses to certify the full result without the Lean source. The retired fourteen-point entry points stop with a noncertifying error. A retained success log is not accepted in place of a fresh formal invocation.

The quick checks establish integrity and check retained certificates at their stated scope; they are not a fresh proof search. Full replay includes all 61 AA and 61 AB ten-point branches and the complete replacement twelve-point proof. Some thirteen-point packages check retained exact ledgers rather than repeat the original large searches. See [REPRODUCIBILITY.md](REPRODUCIBILITY.md) and the [release audit](FINAL_RELEASE_AUDIT.md) for the exact completed coverage.

## Independent Lean verification

The separately authored formalization originates in [Rafał Wrona’s review package](https://github.com/rafalwronapl/erdos506-review-package-2026-08-16/tree/f647646e77e48c10cf7928d5203214b520537506), pinned to commit `f647646e77e48c10cf7928d5203214b520537506`, Lean 4.30.0, and the recorded Mathlib revision. The complete canonical dependency chain is included in [`formalization/`](formalization/README.md). Eight disclosed import changes and modification notices make the integration explicit; all original theorem statements and proof bodies are unchanged. The new `CompleteSolution` interface adds proved semantic bridges and a fully expanded public statement.

The checked endpoints include the exact minimum for every `n >= 4`, an independently written literal Euclidean formula, the twelve-point lower bound and restored-centre inequality, and a literal fourteen-point lower bound. The transitive axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx` or extra geometric assumption. Source pins, wrappers, commands, and successful outputs are in [verification/lean/](verification/lean/).

This verifies those formal statements and proof terms. It does not certify every Python/C++ program or every sentence of the manuscript, and does not repair the withdrawn computational argument retroactively. Wrona’s formalization remains separately attributed and Apache-2.0 licensed.

## Repository contents

- `paper/` — manuscript and supplement sources, with unchanged names;
- `verification/n12/` — corrected twelve-point source, certificates, and complete proof;
- `formalization/` — complete Lean proof sources, original-problem endpoints, proof map, and verifier;
- `verification/lean/` — historical pinned independent formal replay and statement wrappers;
- `verification/audit/` — evidence, regression controls, and scope records;
- `tools/build_repaired_archive.py` — deterministic reconstruction from the immutable predecessor and reviewed overrides;
- `CITATION.cff`, `codemeta.json`, `.zenodo.json` — release metadata;
- `AI_USAGE_DISCLOSURE.md`, `LICENSE`, `LICENSE-DOCUMENTATION.md`, `THIRD_PARTY_NOTICES.md` — attribution, disclosures, and licenses.

## Status

Corrected public preprint, exact computational checks, and a checked independent formal proof. Journal peer review and adjudicated priority are not claimed. Independent review of the mathematical statement, replacement argument, and implementation remains welcome. The [earlier focused delta cross-check](https://github.com/DenisUkranian/erdos-506-circles/issues/5#issuecomment-5461694383) retains its original limited scope; it did not detect the proof defects documented in this correction.

See also Denis Paliy’s work on [Erdős Problem 634](https://github.com/DenisUkranian/erdos-634-tilings).
