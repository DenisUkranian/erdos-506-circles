# Project history and errata

For the theorem as it stands, use the [current result and proofs by case](../README.md#result). This page identifies earlier versions, changes of proof and the evidence behind each correction.

| Date or version | What changed | Original records |
|---|---|---|
| 4 December 2026 | The repository gained a case-by-case result index. The verification record identifies which computations were repeated and which certificate logs were inspected. | [Verification record](../verification/audit/2026-12-04/README.md) |
| 2 December 2026 | The manuscript clarified authorship, the endpoint arguments at 17 and 18, and which ten-point LRAT files readers can download. | [Manuscript edition](../publication/2026-12-02/README.md) · [Claim and file audit](../verification/audit/2026-12-02/README.md) |
| 1 December 2026 | Independent arguments for 13, 14 and 15 points and repairs for eleven-point terminals were added. The finite replay was expanded to 47 stages. After a C checker accepted invalid LRAT proofs, the 122 ten-point CNFs were checked with CakeML. | [Edition](../publication/2026-12-01/README.md) · [Audit](../verification/audit/2026-12-01/README.md) · [Checker defect and reproducer](../verification/audit/2026-12-01/LRAT_CHECKER_CORRECTION.md) |
| 30 November 2026 · v1.0.3 | The twelve-point proof had omitted a realizable local row and depended on an unjustified fixed root order. The replacement covered the full domain. The fourteen-point search double-counted initial crossings and lacked coverage of root orders. That certificate was withdrawn. | [Erratum and witnesses](../ERRATA.md) · [Fourteen-point counterexample to the search exclusion](../verification/audit/n14/sigma1_positive/README.md) · [Release audit](../FINAL_RELEASE_AUDIT.md) |
| October 2026 | The joint paper cited v1.0.2 as reference [7]. That citation identifies the August archive. | [Cambie, Paliy and Wrona, §1 and references](https://arxiv.org/abs/2610.18918) |
| 28 August 2026 · v1.0.2 | The release revised runner invocation, executable modes and bundled dependencies. The external review recorded at the time covered a limited release delta. | [Release](https://github.com/DenisUkranian/erdos-506-circles/releases/tag/v1.0.2) · [Scope of the external check](https://github.com/DenisUkranian/erdos-506-circles/issues/5#issuecomment-5461694383) |
| 24 August 2026 · v1.0.0 | First public package of the manuscript, verification code and original finite-case records. The November erratum identifies the affected twelve- and fourteen-point steps. | [Release](https://github.com/DenisUkranian/erdos-506-circles/releases/tag/v1.0.0) |

## Replaying an earlier version

| Historical question | Where to look |
|---|---|
| Which bytes were published in v1.0.3? | [Release assets and publication receipt](release-v1.0.3.md) · [Asset checksums](../ASSET_SHA256SUMS.txt) · [Release checklist](../RELEASE_CHECKLIST.md) |
| How do I reconstruct the tagged ZIP or repeat its full external Lean protocol? | [Frozen full dispatcher](https://github.com/DenisUkranian/erdos-506-circles/blob/05314079d06113f2fdbbf519649d2bd34ab74325/REPRODUCIBILITY.md#frozen-v103-full-replay) · [Deterministic archive reconstruction](https://github.com/DenisUkranian/erdos-506-circles/blob/05314079d06113f2fdbbf519649d2bd34ab74325/REPRODUCIBILITY.md#deterministic-archive-reconstruction) · [Build audit for the released PDFs and sources](../SOURCE_BUILD_AUDIT.md) |
| What did the earlier SAT runs check? | [Original ten-point solver execution](../verification/audit/n10/README.md) · [Replacement certificate run](../verification/audit/2026-12-01/n10-cake-ci/46702530753-1/REPORT.md) · [Trace availability](../verification/audit/2026-12-02/README.md#what-is-actually-downloadable-for-ten-points) |
| How were the supplementary thirteen-point block searches rerun? | [Scope of the $B=80,81,82,83$ searches](../verification/audit/2026-12-01/n13/N13_FRESH_AUDIT.md) · [Inputs and commands](../verification/audit/2026-12-01/n13/patches/README.md) |
| Why was the full external Lean source removed from this repository? | [Recorded source restoration](../verification/audit/2026-12-01/README.md#scope-and-repository-restoration) · [External source and attribution](../verification/lean/PROVENANCE.md) |
| What did the project report before the corrections? | [Predecessor release audit](../verification/audit/historical/FINAL_RELEASE_AUDIT_v102.md) · [Version-pinned changelog](https://github.com/DenisUkranian/erdos-506-circles/blob/05314079d06113f2fdbbf519649d2bd34ab74325/CHANGELOG.md) |
