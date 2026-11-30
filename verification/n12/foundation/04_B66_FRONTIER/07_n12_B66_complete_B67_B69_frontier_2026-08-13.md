# Erdős #506 — n=12: complete B=66 terminal and B=67--69 frontier

**Date:** 13 August 2026  
**Status:** exact computer-assisted terminal for `B=66`; certified partial
reduction for the only remaining layers `B=67,68,69`.

Assume an admissible twelve-point counterexample with at most fifty proper
circles. Earlier work gives maximum generalized-circle block size at most six,
`B=q+L>=66`, and `L<=20`.

## 1. A fifth forbidden local row

For `B=66,b5=0`, the old local cap sum forces each point outside the unique
six-carrier to have

```text
(d3,d4,d5,d6)=(4,17,0,0).
```

After inversion this would be an arrangement of eleven projective lines with
seventeen triple points. Theorem 2.1(f) of Dumnicki--Farnik--Główka--
Lampa-Baczyńska--Malara--Szemberg--Szpond--Tutaj-Gasińska proves that no such
arrangement exists over any field (Geometriae Dedicata 180 (2016), 69--83;
arXiv:1406.6662).

The exact local/moment verifier then leaves only

```text
(30,30,5,1) (32,27,6,1) (34,24,7,1)
(36,21,8,1) (38,18,9,1).
```

## 2. Complete carrier incidence census

Fix the unique six-carrier as points `0,...,5`. Every five- or four-block meets
it in at most two points. The C++ census normalizes by the full `S6 x S6`
carrier/outside symmetry, enumerates every compatible five-block family,
applies the exact local four-block caps, and solves the required four-block
clique problem.

| `b5` | five systems | locally feasible | fourpack survivors |
|---:|---:|---:|---:|
| 5 | 10,537 | 6 | 0 |
| 6 | 31,923 | 8,351 | 8 |
| 7 | 30,164 | 18,827 | 0 |
| 8 | 9,316 | 3,823 | 1 |
| 9 | 1,337 | 0 | 0 |

Thus only `b5=6,8` need exact completion.

## 3. All completions and the line terminal

For every surviving five-block system, the completion enumerator lists every
compatible four-block family, fills each uncovered triple as a three-block,
and checks that all 220 triples of the twelve-set occur exactly once.

```text
b5=6: 8 systems, 74 completions
       line-clique distribution: 20 with 14, 54 with 15
b5=8: 1 system, 45 completions
       line-clique distribution: 45 with 14
```

The line-clique graph joins two generalized blocks precisely when their
supports meet in at most one selected point. Every possible set of actual
lines is a clique in this graph. But at `B=66` and `q<=50` one needs `L>=16`;
all 119 completions have clique number at most 15. Hence

\[
\boxed{B\ne66},\qquad \boxed{B\ge67},\qquad \boxed{L\ge17}.
\]

`verify_n12_B66_completion_tables.py` independently checks the archived
tables, local rows, exact triple partition, and each clique number without
reusing the C++ clique routine.

## 4. The upper endpoint B=70 is impossible

The previously used ordinary-line input gives at least six ordinary lines. If
`L=20`, the twenty rich lines consume at least `20*C(3,2)=60` of the 66
point-pairs, leaving exactly six. Equality forces all twenty rich lines to
contain exactly three selected points. Duality would give an arrangement of
twelve projective lines with twenty triple points. Theorem B(i) of
Kühne--Szemberg--Tutaj-Gasińska excludes this; nineteen is attainable
(arXiv:2401.14766). Therefore

\[
L\le19,\qquad B=q+L\le69.
\]

The only remaining global layers are `B=67,68,69`.

## 5. High-column Gram-rank terminals

Let `A` be the twelve-row incidence matrix of all size-five and size-six
blocks, with `c=b5+b6` columns. Distinct columns meet in at most two points, so

\[
A^T A=3I_c+2J_c+E-D,
\]

where `E` has a one on each size-six column diagonal and `D` is the adjacency
matrix of a loopless deficit multigraph with edge weights one or two. Its total
edge weight is

\[
\delta=2\binom c2-\sum_p\binom{d_5(p)+d_6(p)}2.
\]

The local DP gives small exact deficit ranges at the high-column endpoints.
The rank verifier exhausts every weighted deficit graph by connected-component
signatures. For each component it stores the two exact coefficients of
`det(3I-D+tJ)`; component products therefore check all deficit graphs without
assuming a graph-isomorphism package. Every candidate Gram matrix is full
rank, contradicting `rank(A)<=12` whenever `c>=13`.

This removes:

```text
B=67: (42,12,13,0), (44,9,14,0), (46,6,15,0)
B=68: (50,5,11,2),  (52,2,12,2)
B=69: (48,8,12,1),  (50,5,13,1), (52,2,14,1)
```

After these terminals the certified frontier contains `17` profiles at
`B=67`, `11` at `B=68`, and `18` at `B=69`. These layers remain open; thus this
note does not yet prove `f(12)=51`. The exact 46-row worklist is archived as
`B67_B69_remaining_profiles.txt` and is reconstructed and compared by
`verify_n12_B67_B69_rank_frontier.py`.
