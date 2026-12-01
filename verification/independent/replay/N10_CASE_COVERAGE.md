# Why the n=10 canonical AA/AB case lists are exhaustive

This note concerns the non-complementary maximum-five-circle branch. The
other carrier branches and complementary 5+5 case have separate proofs.
Let \(A\) be the fixed five-point proper-circle carrier and \(B\) the
remaining five points. In this branch there is no five-point line and
\(B\) is not a five-point circle. The contradiction hypothesis is at most
32 proper circles.

## Four-block counts

Write \(k=b_5\ge1\), \(h=b_4\), and \(t=b_3\) for the numbers of maximal
generalized-circle blocks. Exact triple covering gives

\[
10k+4h+t=120.
\]

The local ordinary-line bound used by the canonical model gives at least
four incident three-blocks at every point, hence \(3t\ge40\) and \(t\ge14\).
Distinct rich lines have disjoint point-pair sets, so there are at most
\(\lfloor45/3\rfloor=15\) rich lines. Consequently

\[
k+h+t\le32+15=47.
\]

Eliminating \(t\) gives the exhaustive interval

\[
25-3k\le h\le\left\lfloor\frac{106-10k}{4}\right\rfloor.
\]

| Number of five-circles \(k\) | Possible four-block counts |
|---|---|
| 1 | 22, 23, 24 |
| 2 | 19, 20, 21 |
| 3 | 16, 17, 18, 19 |
| 4 | 13, 14, 15, 16 |
| 5 | 10, 11, 12, 13, 14 |
| 6 | 7, 8, 9, 10, 11 |

For \(k=1,2,3,4\), the canonical lists handle every nonminimal value
directly. For \(k=5\), \(k=6\), and \(k\ge7\), they impose no four-block
count restriction, so these three cases cover all remaining possibilities.

## The six tight line-count cases

At the minimum \(h=25-3k\), the total number of blocks is exactly 45.
At least 13 must therefore be rich lines. Let \(L\) be their total number
and \(\ell_4\) the number of four-point lines. There are no five-point
lines, and the line-pair budget is

\[
3(L-\ell_4)+6\ell_4\le45,
\qquad L+\ell_4\le15.
\]

Together with \(L\ge13\), this gives exactly

\[
(\ell_4,L)=(0,13),(0,14),(0,15),(1,13),(1,14),(2,13).
\]

## The nine line-type subcases

Some \((\ell_4,L)=(0,13)\) cases are split further. Let \(a,b,c\) count
their AAB, ABB and BBB triple-lines. There is no AAA line because \(A\) is
concyclic. The pair budgets give

\[
a+b+c=13,\qquad a\le10,\qquad2(a+b)\le25,\qquad b+3c\le10.
\]

The value \(a=10\) is impossible, including in the AB branch. To see this,
all ten carrier chords would be covered. At each outside point, the chords
through that point form a matching on the five carrier points, of size at
most two. Equality in the total count forces five two-edge matchings, one
for each outside point, with every carrier chord containing exactly one
outside point. Each carrier point and each outside point then has exactly
one unmatched mixed pair, and those five pairs are ordinary. A putative
additional ABB line would contain an already covered mixed pair, contrary
to uniqueness of the line through two points. Thus \(b=0\).

Now \(a+b+c=13\) would force \(c=3\). But three distinct triples with
pairwise intersections at most one have union size at least
\(9-3=6\); three BBB lines cannot fit on five outside points. This excludes
\(a=10\). In the AA branch, the required ordinary AA pair also immediately
gives \(a\le9\).

With \(a\le9\), the displayed pair budgets leave exactly the nine rows
used by both canonical drivers:

\[
(5,7,1),(6,6,1),(7,4,2),(7,5,1),(8,3,2),(8,4,1),
(9,1,3),(9,2,2),(9,3,1).
\]

The row with \(c=3\) is harmless overcoverage; the line-intersection
constraints in the CNF reject it. It is retained so the existing case names
and canonical source hashes stay unchanged.

## Unused-AA-edge graph normalizations

The AA driver splits two difficult line types further. Since all rich lines
are triples, every AAB line covers one AA edge. The unused-AA-edge graph
therefore has three edges when \(a=7\) and two when \(a=8\).

On five vertices, the three-edge graphs have exactly four isomorphism
types: a triangle, a three-edge star, a four-vertex path, and a two-edge path
disjoint from one edge. Two-edge graphs have exactly two types: adjacent or
disjoint edges. These are precisely the representative edge sets in
`UNUSED_AA_ORBITS`.

Each displayed representative contains edge 01. This does not impose a
second incompatible normalization: the ordinary AA pair was chosen
existentially. After putting the unused graph in canonical form, edge 01
is itself an ordinary pair and can serve as that chosen pair. There is no
need to preserve a previously marked physical pair under the relabelling.

The resulting schedules have 61 AA cases and 61 AB cases. Splitting choices
differ between the drivers, but every unsplit parent cell is either checked
directly or replaced by the complete subcases just described.

The ordinary-pair lemma in
`erdos506_n10_antipodal_radical_axis_checkpoint_2026-08-09.md` proves that
if there is no ordinary AA pair, an ordinary AB pair exists. Thus no separate
BB sweep is required. The native certificate replay checks all canonical
CNFs; this note explains the coverage of their arithmetic and symmetry
splits.
