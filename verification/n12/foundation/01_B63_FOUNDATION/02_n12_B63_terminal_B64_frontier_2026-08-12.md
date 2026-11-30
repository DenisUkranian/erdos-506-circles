# Erdős #506 — n=12: complete B=63 terminal and exact B=64 frontier

**Date:** 12 August 2026  
**Status:** exact computer-assisted reduction with elementary projective local terminals; not yet a proof of `f(12)=51`.

We work under the Elliott/Purdy–Smith convention and assume a counterexample with `q<=50`. The preceding speedrun entry already proved `m<=6`, `B=q+L>=63`, `L<=20`, and reduced `B=63` to six block profiles.

## 1. Four local 11-line types are impossible

Inversion about a selected point produces an arrangement of eleven real projective lines. We use `(t2,t3,t4,t5)=(d3,d4,d5,d6)`.

### Lemma A: `(8,9,0,2)` is impossible

There are two 5-fold points. Their five-line pencils can intersect in at most one line.

If the two pencils are disjoint, ten lines lie in the pencils and there is one extra line. A triple point cannot contain two lines from either pencil, hence every triple point must contain the extra line. One line can contain at most five such triple points, contradicting `t3=9`.

Hence the pencils share exactly one line `c`; there are four noncommon lines in each pencil and two extra lines `T,U`. Every triple point contains `T` or `U`. If none contains both, nine triples would consume eighteen distinct `T/U`–grid pairs, but only sixteen exist. Therefore exactly one triple contains both `T,U`. The other eight triples consume all sixteen `T/U`–grid pairs, so the third line of the `TU` triple must be the common pencil line `c`.

Send `c` to infinity. The two pencils become two parallel classes, and `T,U` are parallel because they meet on `c`. Each of `T,U` passes through four points of the resulting `4 x 4` grid, inducing a bijection between the same two four-point coordinate sets. Two parallel transversals induce affine maps with the same linear part, so their quotient is a translation preserving a finite four-point subset of the real line. A nonzero translation cannot preserve a finite set; zero translation would make the two transversals coincide. Contradiction.

### Lemma B: `(9,6,3,1)` is impossible

There is one 5-fold point `P`. Call its five lines `A`. The remaining six lines form `X`. There are three 4-fold points.

A 4-fold point contains at most one `A`-line. Let `r` be the total number of `A`-incidences among the three 4-fold points. Their `X`-parts have total size `12-r`, and any two such parts intersect in at most one line. Therefore

`sum_x C(deg_x,2) <= 3`.

For six `X`-lines and total degree `12-r`, convexity gives minima `6,5,4,3` for `r=0,1,2,3`. Hence `r=3`, with equality throughout. Thus every 4-fold point contains exactly one `A`-line and three `X`-lines; the three `X`-parts meet pairwise in three distinct lines. Up to relabelling:

- `R1={A1,s12,s13,u1}`,
- `R2={A2,s12,s23,u2}`,
- `R3={A3,s13,s23,u3}`.

The six remaining triple points can be classified without geometry. The residual pair graph on the six `X`-lines has three pendant edges `s23-u1`, `s13-u2`, `s12-u3` and the triangle `u1u2u3`. Every selected triple consumes exactly one residual `X-X` edge; six triples therefore consume all six residual edges. The central triple `u1u2u3` would consume three at once and is impossible. If `k` of the three triples

`(A1,u2,u3), (A2,u1,u3), (A3,u1,u2)`

are used, the remaining residual graph must split into two matchings carried by `A4,A5`. This forces `k=2` or `3`, and yields exactly four symmetry types (verified independently by the companion enumerator: 20 labelled packings, 4 orbits of sizes `2,6,6,6`).

Now normalize `R1,R2,R3` to the coordinate points and `P=(1,1,1)`. Then

- `A1: y=z`, `A2: z=x`, `A3: x=y`,
- `u1: y=a z`, `u2: z=b x`, `u3: x=c y`,

with `a,b,c` nonzero and different from `1`.

If `k=3`, the three base triples give `ab=bc=ca=1`, hence `a=b=c=-1`. The three pendant intersection points are pairwise joined by the line `x+y+z=0`, which does not contain `P`; but among three pendant edges assigned to only `A4,A5`, two must lie on the same extra `A`-line through `P`. Contradiction.

If `k=2`, relabel so `bc=ca=1`, hence `b=a`, `c=1/a`. Proper two-colouring of the remaining residual path forces two pendant points to lie on the same extra `A`-line through `P`. Their collinearity determinant is `a^2-a+1`; it has discriminant `-3` and no real root. Contradiction.

### Lemma C: `(10,3,6,0)` is impossible

Six 4-fold points contribute 24 incidences on the eleven arrangement lines. Pairwise 4-fold supports meet in at most one line, so `sum C(r_l,2)<=C(6,2)=15`. Convexity at total degree 24 gives the same lower bound 15, uniquely with line-degrees `3,3,2,...,2` (nine 2s). Hence equality holds everywhere.

Every pair of 4-fold points shares exactly one arrangement line. Each 4-fold point lies on exactly one of the two degree-3 lines and three degree-2 lines. Thus the two degree-3 lines contain disjoint triples of 4-fold points, while the other nine lines are the complete `K3,3` connector family between them.

Any further triple point consists of three connectors giving a perspectivity between the two triples. Send the intersection of the two degree-3 base lines to infinity; the bases become parallel and each perspectivity becomes an affine map between two fixed three-point subsets of the real line. Three distinct triple points would give three distinct affine maps. Fixing one, the other two give two distinct nontrivial affine automorphisms of the same finite three-point real set. But a finite subgroup of `Aff(R)` has order at most two (a nonidentity finite-order real affine map is a reflection). Contradiction.

### Lemma D: `(11,4,2,2)` is impossible

There are two 5-fold points and two 4-fold points. If the five-line pencils were disjoint, only one line would remain outside them, so a 4-fold point could use at most one line from each pencil plus that extra line: only three lines. Hence the pencils share one line and there are exactly two extra lines.

A 4-fold point must then consist of one noncommon line from each pencil plus both extra lines. Two distinct 4-fold points would share the two extra lines, impossible because two distinct projective lines meet only once. Contradiction.

## 2. B=63 is empty

The previous exact carrier split had six profiles:

`(28,28,6,1),(30,25,7,1),(32,22,8,1),(34,19,9,1),(36,16,10,1),(32,27,0,4)`.

The endpoint profiles `(28,28,6,1)` and `(36,16,10,1)` already have no carrier-support solution.

For the three remaining unique-six-carrier profiles, the carrier local sums are respectively

- `(48,50,12,tau=2)`,
- `(54,40,16,tau=2)`,
- `(54,36,18,tau=0)`.

Exact six-row composition shows every realization of each sum contains at least one local type `(9,6,3,1)`, forbidden by Lemma B.

The four-six-carrier profile `(32,27,0,4)` forces every point to the local type `(8,9,0,2)`, forbidden by Lemma A.

Therefore

\[
\boxed{B\ne63},\qquad \boxed{B\ge64}.
\]

Since `q<=50`, every counterexample now satisfies `L>=14`.

## 3. Exact B=64 frontier

Rerunning the local-composition DP with Lemmas A–D removed from the admissible local table leaves exactly seven profiles at `B=64`:

\[
\boxed{(b_3,b_4,b_5,b_6)=(24+2j,\ 34-3j,\ 6+j,\ 0),\quad 0\le j\le6.}
\]

Explicitly:

`(24,34,6,0),(26,31,7,0),(28,28,8,0),(30,25,9,0),(32,22,10,0),(34,19,11,0),(36,16,12,0)`.

In particular the entire `B=64` frontier has **no six-block at all**. The next speedrun target is therefore a pure `3/4/5` block system with `L>=14`, rather than another carrier search.

## Verification

Run

```bash
python3 verify_n12_B63_terminal_B64_frontier.py
```

The verifier uses only Python standard-library exact integer arithmetic for the finite reductions. It reconstructs the four-orbit census for Lemma B, the old carrier split, the six-row carrier compositions, and the complete `B=64` arithmetic profile list. The universal real-projective/affine steps are stated explicitly above and are not delegated to floating-point computation.

This is new working research and has not been externally refereed.
