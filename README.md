# Erdős Problem 506 — minimum circles determined by planar points

[![status](https://img.shields.io/badge/status-corrected%20public%20preprint-blue)](#status)
[![verification](https://img.shields.io/badge/verification-independent%20finite%20checks-brightgreen)](#verification)
[![release](https://img.shields.io/badge/release-v1.0.3-blue)](https://github.com/DenisUkranian/erdos-506-circles/releases/tag/v1.0.3)

This repository accompanies the preprint **“The Minimum Number of Circles Determined by Planar Point Sets under the Elliott–Purdy–Smith Convention”** by **Denis Paliy** (Independent researcher, Kyiv, Ukraine).

**[Current manuscript and supplement, 2 December 2026](publication/2026-12-02/README.md).** Paliy's solo manuscript treats eight points and every size from nine onward. It gives an exact computational route for twelve points and a shorter incidence proof for thirteen. The 122 SAT cases belong to the ten-point proof. The joint paper by Cambie, Paliy and Wrona proves the eight-point and ≥15 cases and cites the other finite results. Wrona authored the separate all-size Lean proof. See the [claim-by-claim audit](verification/audit/2026-12-02/README.md).

**Fresh audit dated 1 December 2026:** the recently imported full Wrona development and its integration workflow have been removed, restoring the preceding repository structure. The corrected twelve-point proof, individual checks, error history, filenames, tags and release links are preserved. New [independent finite-case arguments and checks](verification/independent/README.md) supply complete conventional proofs for `n=13,14,15` and repair specific eleven-point terminals. Their small Lean file checks the explicit arithmetic consequences; it is not a formalization of all the geometry. The [fresh audit](verification/audit/2026-12-01/README.md) distinguishes regenerated searches, repaired proof coverage, and historical evidence.

**Completed computational re-audit:** the complete 122-case `n=10` sweep passed fresh native UNSAT, DRAT-trim and CakeML checks. The expanded finite replay passed all 47 required command stages, including the additional lower-bound coverage checks. The [dated audit](verification/audit/2026-12-01/README.md) and its machine-readable inventory link the actual results and state the mathematical and formalization boundaries.

**Repository-wide follow-up:** the [second audit](verification/audit/2026-12-01/full-recheck/README.md)
adds the omitted eight-point lower-bound census, complete eleven-point profile
and membership checks, and strict validation of both fifteen-point terminal
runs. The finite workflow now requires 47 stages. Its observed result, the
independent nine-theorem Lean check and the exact ten-point certificate
checkpoint are recorded with their separate scopes in the audit.

**Certificate-checker correction:** the earlier C LRAT checker accepted invalid proofs. Its old success messages remain superseded. Every canonical n=10 case has now passed the replacement CakeML protocol; see the [reproducer, consequences and completed replay](verification/audit/2026-12-01/LRAT_CHECKER_CORRECTION.md).

**Correction dated 30 November 2026:** the audit found substantive defects in the previous twelve-point proof and the previous fourteen-point computational certificate. Version `v1.0.3` supplies a replacement twelve-point proof and withdraws the defective fourteen-point certificate from the active verification path. The mathematical values are unchanged. A separately authored full Lean proof by Rafał Wrona was compiled and checked against literal Euclidean statements. Read [ERRATA.md](ERRATA.md) for the errors, witnesses, repair, and verification boundaries.

[Erdős Problem 506](https://www.erdosproblems.com/506) asks for the minimum number of distinct proper circles determined by triples of points when the points are neither all collinear nor all concyclic. The later paper by Stijn Cambie, Denis Paliy and Rafał Wrona gives short proofs for eight points and every size at least fifteen: [Short Proofs for the Minimum Number of Determined Circles](https://arxiv.org/abs/2610.18918). Its reference to the older archive remains a reference to that historical version; this correction must be read alongside it.

[Project page with the nine-point circle construction](https://denisukranian.github.io/erdos-506-circles/).

## Result

For distinct planar points that are neither all collinear nor all concyclic, counting proper Euclidean circles containing at least three selected points:

- `f(8) = 17`;
- for every `n >= 9`, `f(n) = 1 + C(n-1,2) - floor((n-1)/2)`.

In particular, `f(12) = 51`, `f(13) = 61`, and `f(14) = 73`.

The replacement `n=12` proof starts with all 920 profiles in its stated domain and reduces them to 42, then 13, then two terminal profiles. Both terminals are checked afresh, and an exact rational configuration attains 51. The former fixed-order rejection is not used. See [the complete argument](verification/n12/FULL_PROOF.md) and [its dependency ledger](verification/n12/PROOF_DEPENDENCIES.md).

The current `n=13` argument uses restored-centre Melchior, Langer, and the stated twelve-line cases of Cuntz's classification. It reduces to two profiles and excludes both by the intersections of four six-blocks. The `n=14` and `n=15` arguments use exact nonnegative linear combinations of Melchior, Langer, and restored-centre inequalities. These arguments do not use Wrona's all-`n` theorem or the withdrawn fourteen-point computation.

## Current release

The corrected release is [`v1.0.3`](https://github.com/DenisUkranian/erdos-506-circles/releases/tag/v1.0.3). The existing asset names are preserved:

- [`Erdos506.zip`](https://github.com/DenisUkranian/erdos-506-circles/releases/download/v1.0.3/Erdos506.zip) and [checksum](https://github.com/DenisUkranian/erdos-506-circles/releases/download/v1.0.3/Erdos506.zip.sha256);
- [`erdos506_preprint.pdf`](https://github.com/DenisUkranian/erdos-506-circles/releases/download/v1.0.3/erdos506_preprint.pdf);
- [`erdos506_computational_supplement.pdf`](https://github.com/DenisUkranian/erdos-506-circles/releases/download/v1.0.3/erdos506_computational_supplement.pdf);
- [`arxiv-source.zip`](https://github.com/DenisUkranian/erdos-506-circles/releases/download/v1.0.3/arxiv-source.zip) and [`supplement-source.zip`](https://github.com/DenisUkranian/erdos-506-circles/releases/download/v1.0.3/supplement-source.zip);
- [`Erdos506_AUDIT_v1.0.3.zip`](https://github.com/DenisUkranian/erdos-506-circles/releases/download/v1.0.3/Erdos506_AUDIT_v1.0.3.zip), its checksum, and [`ASSET_SHA256SUMS.txt`](ASSET_SHA256SUMS.txt).

A stable link to the current archive is [releases/latest/download/Erdos506.zip](https://github.com/DenisUkranian/erdos-506-circles/releases/latest/download/Erdos506.zip).

The [manuscript files dated 1 December 2026](publication/2026-12-01/README.md)
contain the later independent finite-case repairs and have their own PDF/source
checksums. They are separate from the frozen release assets above.

The repository name, manuscript titles, original paths, historical tags, and historical release assets are preserved. Old links remain valid for their historical bytes. In particular, a link pinned to `v1.0.2` does not silently become a link to the corrected proof. The current editable [manuscript](paper/main.tex) and [supplement](paper/supplement.tex) include the later audit additions; their source bytes therefore differ from the frozen `v1.0.3` source ZIPs.

## Verification

The corrected `Erdos506.zip` SHA-256 is:

```text
851dbe38d070b2df1f877a4409eefb5a2933d586a7fa8511f58083c9851536fd
```

Download it to `verification/Erdos506.zip`, then run the integrity and structural checks:

```bash
bash verify_repository.sh
```

For the new independent arithmetic checks, optionally including the standard-distribution Lean proofs and the eleven-point rooted terminal, run:

```bash
python3 verification/independent/run_checks.py \
  --lean /path/to/lean-4.30.0-linux/bin/lean --n11-seven \
  --output /tmp/erdos506-independent
```

The frozen `v1.0.3` full dispatcher remains available for comparison. Its protocol requires the separately prepared external Lean source described in [verification/lean/README.md](verification/lean/README.md):

```bash
bash verify_repository.sh --full --lean-source /path/to/lean506-review
```

That historical dispatcher executes the external formal verification and computational packages. It refuses its full-release success marker without the external source. This does not make that source a dependency of the new finite-case arguments. The retired fourteen-point entry points stop with a noncertifying error. A retained success log is not accepted in place of a fresh formal invocation.

The quick path checks integrity, retained-ledger consistency and the complete fresh twelve-point certificate. It does not rerun every other finite search. The frozen full replay includes all 61 AA and 61 AB ten-point branches; some of its thirteen-point packages check retained exact ledgers rather than repeat the original large searches. The separate [fresh audit](verification/audit/2026-12-01/README.md) records the later native SAT certificates and regenerated B80--B83 searches. See [REPRODUCIBILITY.md](REPRODUCIBILITY.md) for each protocol's exact scope.

## Optional external Lean comparison

The separately authored formalization is [Rafał Wrona’s review package](https://github.com/rafalwronapl/erdos506-review-package-2026-08-16/tree/f647646e77e48c10cf7928d5203214b520537506), pinned to commit `f647646e77e48c10cf7928d5203214b520537506`, Lean 4.30.0, and the recorded Mathlib revision. Eight disclosed import-only changes make the build practical; all original theorem statements and proof bodies are unchanged.

The checked endpoints include the exact minimum for every `n >= 4`, an independently written literal Euclidean formula, the twelve-point lower bound and restored-centre inequality, and a literal fourteen-point lower bound. The transitive axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx` or extra geometric assumption. Source pins, wrappers, commands, and successful outputs are in [verification/lean/](verification/lean/).

This verifies those formal statements and proof terms. It does not certify every Python/C++ program or every sentence of the manuscript, and does not repair the withdrawn computational argument retroactively. Wrona’s formalization remains separately attributed and Apache-2.0 licensed. Its full source is not vendored here; the pre-existing replay scripts and statement wrappers are retained as an optional independent comparison.

## Repository contents

- `paper/` — manuscript and supplement sources, with unchanged names;
- `verification/n12/` — corrected twelve-point source, certificates, and complete proof;
- `verification/independent/` — separate finite-case arguments, arithmetic checks, small Lean proofs and reviewed replay fixes;
- `verification/lean/` — optional pinned external formal replay and statement wrappers;
- `verification/audit/` — evidence, regression controls, and scope records;
- `tools/build_repaired_archive.py` — deterministic reconstruction from the immutable predecessor and reviewed overrides;
- `CITATION.cff`, `codemeta.json`, `.zenodo.json` — release metadata;
- `AI_USAGE_DISCLOSURE.md`, `LICENSE`, `LICENSE-DOCUMENTATION.md`, `THIRD_PARTY_NOTICES.md` — attribution, disclosures, and licenses.

## Status

Corrected public preprint, exact computational checks, and a checked independent formal proof. Journal peer review and adjudicated priority are not claimed. Independent review of the mathematical statement, replacement argument, and implementation remains welcome. The [earlier focused delta cross-check](https://github.com/DenisUkranian/erdos-506-circles/issues/5#issuecomment-5461694383) retains its original limited scope; it did not detect the proof defects documented in this correction.

See also Denis Paliy’s work on [Erdős Problem 634](https://github.com/DenisUkranian/erdos-634-tilings).
