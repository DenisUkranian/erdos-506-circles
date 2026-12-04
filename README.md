# Erdős Problem 506 — minimum circles determined by planar points

[Read the manuscript (PDF)](publication/2026-12-02/erdos506_preprint.pdf) · [Computational supplement (PDF)](publication/2026-12-02/erdos506_computational_supplement.pdf) · [Reproduce the checks](REPRODUCIBILITY.md) · [Project history and errata](history/README.md)

## Result

Take $n$ distinct points in the Euclidean plane. Assume that no single line or circle contains them all. Count each proper circle through at least three of the points once. Let $f(n)$ be the minimum over all such configurations. [Original problem](https://www.erdosproblems.com/506)

Denis Paliy’s solo preprint proves $f(8)=17$ and, for every $n\geq 9$,

$$
f(n)=1+\binom{n-1}{2}-\left\lfloor\frac{n-1}{2}\right\rfloor.
$$

For $n\geq9$ the bound is attained by taking the centre of a circle together with $n-1$ points on it, arranged in as many antipodal pairs as possible. Each non-antipodal pair gives a different circle through the centre. The carrier circle contributes the final one. [Illustrated nine-point example](https://denisukranian.github.io/erdos-506-circles/)

The smaller cases $f(4)=3$, $f(5)=5$, $f(6)=8$ and $f(7)=11$ come from the literature. [Sources for the small cases, §1](https://arxiv.org/abs/2610.18918)

## Proofs by case

| Points | Minimum | Where the lower bound comes from |
|---|---:|---|
| 8 | 17 | Enumeration of the three possible leave types, followed by parity and incidence obstructions. [Finite-case argument](paper/main-sections/06-finite-values-outside-n-12-13.tex) · [Census replay](verification/independent/replay/FINITE_REPLAY.md) |
| 9 | 25 | Block enumeration and a metric obstruction for the exceptional configuration. [Finite-case argument](paper/main-sections/06-finite-values-outside-n-12-13.tex) · [Replay](verification/independent/replay/FINITE_REPLAY.md) |
| 10 | 33 | Geometric reductions and the $5+5$ and $6+4$ cases. The SAT part has 61 AA and 61 AB instances. [Case coverage](verification/independent/replay/N10_CASE_COVERAGE.md) · [Geometric cuts](verification/independent/replay/N10_METRIC_CUTS.md) |
| 11 | 41 | The full profile census and geometric terminal cases, including four profiles at $B=54$. [Finite-case argument](paper/main-sections/06-finite-values-outside-n-12-13.tex) · [Terminal proofs](verification/independent/README.md) |
| 12 | 51 | Restored-centre inequalities reduce 920 profiles to 42, then 13, then two. Exact searches exclude both. [Full proof](verification/n12/FULL_PROOF.md) · [Proof dependencies](verification/n12/PROOF_DEPENDENCIES.md) |
| 13 | 61 | Melchior’s and Langer’s inequalities and Cuntz’s classification of twelve-line arrangements leave two profiles. The intersections of four six-point blocks exclude both. [Proof](verification/independent/n13-restored-centre-proof.md) |
| 14 | 73 | A nonnegative linear combination of incidence inequalities would equal $-28$ if at most 72 circles existed. [Proof](verification/independent/n14-restored-centre-proof.md) |
| 15 | 85 | The corresponding incidence bound gives a contradiction of $-5$ for at most 84 circles. [Proof](verification/independent/n15-restored-centre-proof.md) |
| 16 | 99 | Weighted inversion, a bound on rich lines and the obstruction for six seven-point circles. [Finite-case argument](paper/main-sections/06-finite-values-outside-n-12-13.tex) · [Replay](verification/independent/replay/FINITE_REPLAY.md) |
| $n\geq17$ | Formula above | The carrier bound and weighted inversion handle the infinite range. The proof treats 17 and 18 explicitly and uses a polynomial inequality from 19 onward. [Uniform proof](paper/main-sections/05-the-uniform-range-n-ge17.tex) |

<a name="repository-contents"></a>

## Verification

The reproduction guide lists the inputs, commands and scope for each check. For ten points, all 122 SAT formulas and checker logs are available. Two earlier LRAT proof files are downloadable as examples. To check all 122 proofs from their bytes, regenerate them with the native solver and CakeML checker. [Reproduction guide](REPRODUCIBILITY.md)

<a name="optional-external-lean-comparison"></a>

The local Lean file proves nine integer consequences under explicit geometric hypotheses. Rafał Wrona authored the separate full Euclidean formalization. [Local arithmetic](verification/independent/RestoredCentreArithmetic.lean) · [External formal proof and source pin](verification/lean/README.md)

<a name="current-release"></a>

## Status

*The Minimum Number of Circles Determined by Planar Point Sets under the Elliott–Purdy–Smith Convention* is a public preprint by Denis Paliy. The manuscript edition is dated 2 December 2026. The tagged software archive is v1.0.3. [Downloads and citation](PUBLICATION_STATUS.md) · [AI-use disclosure](AI_USAGE_DISCLOSURE.md)

Stijn Cambie, Denis Paliy and Rafał Wrona give joint short proofs for $n=8$ and $n\geq15$. Liyan Wang gives a parallel treatment for all $n\geq4$. [Joint paper](https://arxiv.org/abs/2610.18918) · [Wang’s paper](https://arxiv.org/abs/2608.19844)
