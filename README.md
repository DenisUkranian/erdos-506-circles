# Erdős Problem 506

[Manuscript (PDF)](publication/2026-12-02/erdos506_preprint.pdf) · [Computational supplement (PDF)](publication/2026-12-02/erdos506_computational_supplement.pdf) · [Reproduce the checks](REPRODUCIBILITY.md)

## Result

Let $f(n)$ be the minimum number of distinct proper circles through at least three points of a set of $n$ distinct points in the Euclidean plane, neither all collinear nor all concyclic. The manuscript proves $f(8)=17$ and, for every $n\geq9$,

$$
f(n)=1+\binom{n-1}{2}-\left\lfloor\frac{n-1}{2}\right\rfloor.
$$

The values $f(4)=3$, $f(5)=5$, $f(6)=8$ and $f(7)=11$ are from earlier work. [Problem statement](https://www.erdosproblems.com/506) · [Sources for small cases, §1](https://arxiv.org/abs/2610.18918)

To attain the formula, place $n-1$ points on the unit circle in as many antipodal pairs as possible and add the origin. Any proper circle through the origin intersects the unit circle in at most two points. A non-antipodal pair therefore gives one unique circle through the origin, while an antipodal pair is collinear with the origin. The unit circle gives the final circle. [Illustrated nine-point example](https://denisukranian.github.io/erdos-506-circles/)

## Proofs by case

The [proof and verification map](verification/README.md) locates the lower bound for each $n$, including the corrected twelve-point proof and the uniform proof for $n\geq17$.

<a name="repository-contents"></a>

## Verification

- The [4 December replay](verification/audit/2026-12-04/README.md) records the corrected twelve-point proof, 47 finite replay stages and nine local Lean arithmetic theorems. The ten-point audit regenerated 122 formulas and checked two downloadable LRAT proofs. All 122 proof files can be regenerated and checked with the [native replay protocol](verification/independent/replay/CERTIFIED_REPLAY.md).
- The [audit scope](PROOF_GAP_REGISTER.md) identifies the remaining review and reproduction obligations. The manuscript's geometric inputs and computational reductions are documented in the manuscript and linked proofs.

<a name="optional-external-lean-comparison"></a>

[Rafał Wrona’s separately authored Lean formalization](verification/lean/README.md) proves the Euclidean theorem. It has its own source revision and replay instructions.

<a name="current-release"></a>

## Status

[Publication and citation](PUBLICATION_STATUS.md) · [Project history and errata](history/README.md) · [AI-use disclosure](AI_USAGE_DISCLOSURE.md)
