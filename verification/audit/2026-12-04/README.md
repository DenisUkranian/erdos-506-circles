# Verification of the result index, 4 December 2026

The mathematical sources tested were those at [commit 0531407](https://github.com/DenisUkranian/erdos-506-circles/commit/05314079d06113f2fdbbf519649d2bd34ab74325). The [command outputs and receipts](replay-evidence.zip) correspond to local executions on 4 December. The public preprint and software release have their own edition identifiers. [Current results](../../../README.md#proofs-by-case) · [Reproduction commands](../../../REPRODUCIBILITY.md)

| Check | Observed result |
|---|---|
| Tagged input | The public v1.0.3 ZIP matched its published SHA-256. The quick dispatcher passed its archive checks, fresh twelve-point run and rejection controls. |
| Twelve-point proof in the working tree | Running `verification/n12/run_full.sh --regenerate` reproduced the reduction $920\to42\to13\to2$, excluded the $B=65$ and $B=66$ terminals, and counted exactly 51 circles in the rational example. |
| Individual cases | The residue checks and all 50 rooted eleven-point jobs passed. For thirteen points the arithmetic left two profiles with Melchior slack 6 and 7, both below the required 10. The fourteen- and fifteen-point incidence identities gave $-28$ and $-5$. The written proofs supply the geometric hypotheses. |
| Lean arithmetic | Lean 4.30.0 checked all nine local theorems. Their axiom reports contained only standard axioms. |
| Finite replay | All 47 required stages and 19 additional checks passed. The driver recorded 1,892 original sources with matching before-and-after hashes. All 21 terminal-protocol regression tests passed. |
| Ten-point SAT | All 122 canonical CNFs were generated again and matched their recorded hashes. All twelve retained group packages passed the case, command and checker-log checks. The separately downloadable AA and AB LRAT samples each passed a fresh build of the pinned CakeML checker with the required stdout and empty stderr. The complementary exact metric check passed all 72 cases. |
| Attaining construction | A separate exact rational triple count reproduced the standard upper-bound examples for every $n$ from 9 through 19. The counting script and its output are in the evidence ZIP. |
| Manuscript files | Both PDFs and both source ZIPs matched the edition’s SHA-256 manifest. The editable TeX sources reproduced both ZIPs byte for byte. |

The full solver and LRAT executions for the 122 ten-point instances belong to the [1 December run](../2026-12-01/n10-cake-ci/46702530753-1/REPORT.md). On 4 December the proof-file replay covered **two** samples. The supplementary $B=80,81,82,83$ searches for thirteen points and the external full Euclidean Lean build were outside this run. [Thirteen-point search record](../2026-12-01/n13/N13_FRESH_AUDIT.md) · [External formal verification](../../lean/README.md)
