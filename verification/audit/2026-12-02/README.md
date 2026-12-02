# Claim and reproducibility audit, 2 December 2026

**Finding.** The checks support the solo manuscript’s stated values for admissible sets of eight or more points. The concrete corrections in this revision concern attribution, the evidence a reader can reproduce, and the description of the 17- and 18-point bounds. The November erratum and the December replacement proof paths still apply.

The starting snapshot was [dfc93b8](https://github.com/DenisUkranian/erdos-506-circles/commit/dfc93b802be8236f99239f82eb9619ff0282d054), with 751 tracked files on main. The inventory covered the editable manuscript and supplement, dated PDFs and source ZIPs, release metadata, workflows, case packages, public Pages source, tags and archived evidence branches. Git object integrity passed. All 76 tracked Python sources parsed, all 282 JSON files parsed, all nine tracked ZIPs passed CRC checks and all four existing PDFs opened. These are structural checks. Mathematical checks and their boundaries follow separately.

## What Paliy’s contribution covers

| Work | Supported attribution and scope |
|---|---|
| Solo manuscript and archive | Denis Paliy presents a computer-assisted proof for eight points and every size from nine onward. The exact finite-case work includes the twelve-point enumeration and the thirteen-point block searches. The current thirteen-point proof uses incidence inequalities and Cuntz’s classified equality cases. The separate 122-case SAT sweep belongs to ten points. The repository discloses AI assistance. |
| Joint short proofs | Stijn Cambie, Denis Paliy and Rafał Wrona prove the eight-point case and the range from fifteen onward in their joint paper. It cites the other finite cases. Its reference [7] is the historical v1.0.2 release. The paper records other parallel investigations and specifically identifies Paliy’s exact computational approach. [Joint paper, §1](https://arxiv.org/abs/2610.18918) |
| Parallel classification | Liyan Wang gives a parallel classification for every admissible size from four onward. The solo manuscript makes no adjudication of priority. [Wang](https://arxiv.org/abs/2608.19844) |
| Formal proofs | Rafał Wrona authored the separate full Euclidean Lean proof. This repository’s current independent file proves nine integer consequences under explicit hypotheses. Its earlier external compilation receipts and the new arithmetic replay answer different questions. [External source and pinned audit](../../lean/README.md) |

## Checks actually performed in this audit

| Component | Result on 2 December |
|---|---|
| Frozen v1.0.3 | All nine public assets were downloaded and their SHA-256 values matched. The ZIPs passed CRC checks. The quick dispatcher completed from the authenticated archive, including the corrected twelve-point proof and the retired-entry-point controls. |
| Eight through eleven points | The 47-stage finite driver repeated the eight-point construction and leave census, the nine-point packages, the ten-point non-SAT core and the eleven-point frontiers, membership census and terminals. The separate eleven-point residue and rooted checks also passed. |
| Ten-point SAT | All 122 canonical CNFs were regenerated and matched the December 1 hashes. The 12 group archives, all 122 case reports, checker streams, command sequences and fourteen controls in each group were validated from the retained evidence. Two earlier real LRAT samples passed a newly built checker from the pinned CakeML source. The independent complementary metric calculation passed all 72 cases. The full set of solver runs and LRAT checks for all 122 cases is the recorded 1 December execution. |
| Twelve points | The main reduction was reproduced from 920 profiles to 42, then 13, then two. It used the 129-row local domain. The separate 120-row classification had 97 witnesses and 23 exclusions over 514 negative rooted instances. Both terminal checks passed. For B66 there were 31,923 five-block families, eight final inputs and 74 completions, all with maximum line clique at most 15. Sixteen would be required. The rational construction gives exactly 51 circles. |
| Thirteen points | The current arithmetic proof reproduced both profiles, with total Melchior slack 6 and 7. Four six-blocks force at least ten points to contribute positive slack, excluding both. The equality rows agree with Cuntz’s twelve-line table. All 1,989 files indexed in the earlier supplementary search archive matched their hashes. The historical B80–B83 searches were not rerun here. [Cuntz](https://doi.org/10.1007/s00454-012-9423-7) |
| Fourteen and fifteen points | The exact nonnegative-combination arguments reproduced the contradictions −28 and −5. The positive pseudoline trace refuting the former fourteen-point exclusion checked all 78 pairs. The fifteen-point finite dispatcher and its failure controls also passed. |
| Sixteen points and the infinite range | The finite checks and the uniform-range checker passed. The manuscript now gives the integer endpoint at 17, the coarse bound at 18 and the increasing positive cubic from 19 onward. The argument for all orders uses the inequalities and polynomial comparison. |
| Lean and replay protocols | All nine local arithmetic theorems compiled with Lean 4.30.0. The axiom listings contained only standard axioms. The finite replay completed all 47 required stages and 19 further checks with all 1,892 original source files intact. All 21 terminal-protocol regression tests passed. The separate full external Lean development was not rebuilt in this audit. |

## What is actually downloadable for ten points

All 122 formulas and all checker logs are present in the twelve published group ZIPs. The 1 December runner removed 65 LRAT traces after verification and kept 57 compressed samples in the job workspace. The packer filtered out all 57. The per-case phrase “retained compressed sample” describes the runner filesystem. None of the twelve ZIPs contains a canonical LRAT proof file. A reader can regenerate the traces with the documented runner. A [separate archive from an earlier run](../2026-12-01/finite/n10_certificate_samples.tar.gz) contains the two actual samples used in this audit. This corrects the distribution claim and leaves the recorded solver/checker outcomes intact.

[Local replay outputs](replay-evidence.zip) include the finite driver’s result and stage logs, quick verifier output, Lean arithmetic and axiom outputs, and ten-point and thirteen-point checks. [Manuscript and supplement](../../../publication/2026-12-02/README.md) · [Dated error history](../../../ERRATA.md) · [Reproduction commands](../../../REPRODUCIBILITY.md)

This was an AI-assisted repository and source audit. Journal review, exhaustive rerunning of historical experiments, and a new formal proof of every geometric step are outside its evidence.
