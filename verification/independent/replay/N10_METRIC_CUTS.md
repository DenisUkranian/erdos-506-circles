# Independent derivations of the n=10 metric packet cuts

The canonical generator `generate_erdos506_n10_max5_circle_cnf.py` adds four
families of geometric exclusions, in addition to its exact-cover, line and
inversion constraints. A SAT certificate establishes unsatisfiability of
those clauses; the geometric validity of the extra clauses is a separate
mathematical obligation. This note supplies explicit elementary derivations
for the first three canonical packets. The fourth has the retained detailed
antipodal radical-axis proof identified below.

All ten labelled points are distinct real Euclidean points. A selected block
is the full point-set intersection with its carrier. A generalized circle
means a proper circle or a line. Inversion preserves generalized circles and
incidence away from its centre. On two distinct intersecting lines, use
signed distances from their intersection measured in the same Euclidean
units. The power-of-a-point identity equates the products of the two signed
distances. On two parallel lines, use a common oriented coordinate; the
midpoints of two chords of one circle have the same coordinate, so the two
endpoint sums agree.

A generalized circle containing two distinct points of each of two distinct
lines cannot itself be a line. Thus the cross-block identities below do not
silently assume that a block labelled `G` by the generator was labelled `C`.

## 1. Two intersecting five-point carriers

The generator's `intersect_base` consists of proper circles

\[
01234,\qquad13578
\]

and generalized-circle blocks

\[
0278,\quad0457,\quad2458,\quad0167,\quad1268,\quad1456.
\]

Invert about point 1. The two carrier circles become distinct lines through
the image of point 3. Translate that common point to the origin. Write the
remaining points on the first line as
\(x_0u,x_2u,x_4u\), and on the second as
\(y_5v,y_7v,y_8v\), where \(u,v\) are independent unit direction vectors.
All six signed scalars are nonzero, and the scalars on either one line are
pairwise distinct.

The first three cross blocks give

\[
x_0x_2=y_7y_8,\qquad
x_0x_4=y_5y_7,\qquad
x_2x_4=y_5y_8.
\]

Set \(r_0=x_0/y_7\), \(r_2=x_2/y_8\), and \(r_4=x_4/y_5\).
These equations say

\[
r_0r_2=r_0r_4=r_2r_4=1.
\]

Consequently \(r_0=r_2=r_4=s\), where \(s\in\{1,-1\}\).
The joining lines \(07,28,45\) therefore all have direction \(su-v\).
They are distinct: their intersections with the first carrier line are the
three distinct points \(0,2,4\). This direction is not parallel to that
carrier line because \(u,v\) are independent.

The last three selected blocks contain the inversion centre 1. Their images
are precisely the lines \(067,268,456\). Thus the three distinct parallel
joining lines must all pass through the finite image of point 6, which is
impossible. This proves the first packet exclusion.

## 2. Three five-point carriers with a common point

The generator's `triple_base` consists of proper circles

\[
01234,\qquad01689,\qquad04567
\]

and generalized-circle blocks

\[
0278,\qquad1267,\qquad1478,\qquad2468.
\]

Invert about point 0. The three carriers become the side lines of a
nondegenerate triangle with vertices

\[
A=1,\qquad B=4,\qquad C=6.
\]

Put \(X=2\) on \(AB\), \(Y=7\) on \(BC\), and \(Z=8\) on \(CA\),
and write their signed affine parameters as

\[
X=(1-x)A+xB,\qquad
Y=(1-y)B+yC,\qquad
Z=zA+(1-z)C.
\]

Distinctness makes all six factors
\(x,1-x,y,1-y,z,1-z\) nonzero. The block \(0278\) becomes a line, so
\(X,Y,Z\) must be collinear.

Let \(S=|AB|^2>0\), \(T=|BC|^2>0\), and \(U=|CA|^2>0\).
The three other blocks become proper circles. Taking powers at \(B,C,A\),
respectively, gives

\[
S(1-x)=Ty,\qquad
Uz=T(1-y),\qquad
Sx=U(1-z).
\]

Rewrite the first equality as \(Ty=S(1-x)\), and multiply the three
equalities. Since \(STU\ne0\), cancellation gives

\[
xyz=(1-x)(1-y)(1-z).
\]

On the other hand, the barycentric determinant for collinearity is

\[
\det\begin{pmatrix}
1-x&x&0\\
0&1-y&y\\
z&0&1-z
\end{pmatrix}
=(1-x)(1-y)(1-z)+xyz=0.
\]

The two identities imply \(2xyz=0\), contrary to distinctness over the
reals. This is the required contradiction, equivalently the directed
Menelaus obstruction.

## 3. Four-carrier packet with lines 0478 and 1356

The generator's `four_base` specifies proper carriers

\[
01234,\quad01679,\quad25678,\quad34589,
\]

the two maximal four-point lines

\[
L=0478,\qquad M=1356,
\]

and generalized-circle blocks

\[
0158,\ 0357,\ 0368,\ 0456,\ 1378,\ 1457,\ 1468,\ 3467.
\]

Only the first two proper carriers are needed for the contradiction below.
All eight cross blocks are proper circles because each contains two points
on each of the distinct lines \(L,M\).

### Parallel case

Choose the same oriented affine coordinate on the two lines, translated so
that the coordinate of point 0 is zero. Denote the coordinates by

\[
(x_0,x_4,x_7,x_8)=(0,a,b,c),\qquad
(x_1,x_3,x_5,x_6)=(u,v,w,z).
\]

In the displayed order, the eight cross blocks give

\[
\begin{aligned}
c&=u+w,& b&=v+w,&c&=v+z,&a&=w+z,\\
b+c&=u+v,&a+b&=u+w,&a+c&=u+z,&a+b&=v+z.
\end{aligned}
\]

In particular \(a+b=c\), while
\(a+b=(w+z)+(v+w)=v+z+2w=c+2w\). Thus \(w=0\), and then

\[
a=z,\qquad b=v,\qquad c=u=v+z.
\]

Carrier \(01234\) also has two points on each line, so its chord-sum
identity is \(a=u+v\). Substitution gives \(2v=0\). Hence \(b=0=x_0\),
identifying the two distinct points 7 and 0 on \(L\), a contradiction.

### Intersecting case

Let \(O=L\cap M\). No one of the eight selected line endpoints is \(O\):
otherwise it would belong to both maximal line blocks, contrary to their
displayed disjoint point sets. Use nonzero signed distances from \(O\), and
choose the common unit scale and orientation so that \(x_0=1\). Write

\[
(x_0,x_4,x_7,x_8)=(1,a,b,c),\qquad
(x_1,x_3,x_5,x_6)=(u,v,w,z).
\]

The eight cross-block power identities are

\[
\begin{aligned}
c&=uw,& b&=vw,&c&=vz,&a&=wz,\\
bc&=uv,&ab&=uw,&ac&=uz,&ab&=vz.
\end{aligned}
\]

Since every scalar is nonzero, \(bc=(vw)(uw)=uv\) gives \(w^2=1\).
Also \(uw=vz\), hence \(u=vwz\). Carrier \(01234\) gives
\(a=uv\); comparing with \(a=wz\) yields \(v^2=1\).

Points 3 and 5 are distinct on \(M\), so \(v\ne w\). Therefore
\(v=-w\), whence \(b=vw=-1\) and \(u=vwz=-z\).
Carrier \(01679\) now gives \(b=uz=-z^2\), so \(z^2=1\).
The two distinct values \(v,w\) already comprise \(\{1,-1\}\). Thus
\(z\) equals \(v\) or \(w\), identifying point 6 with point 3 or point 5.
This contradiction completes the third packet exclusion.

## 4. Antipodal radical-axis packet

The generator's `antipodal_base` is covered by the retained note
`n=10/01_COMPLETE_WORKING_PACKAGE/erdos506_n10_antipodal_radical_axis_checkpoint_2026-08-09.md`
inside the authenticated base package. Its canonical
line blocks are \(0158,3467\). The parallel-line chord-sum argument forces a
collision. In the intersecting case, nonzero chord products first force
opposite signed coordinates; the proper circles \(0259,1289\) then make the
two opposite-carrier radical axes coincide, again forcing a collision.

This proof uses the proper-circle labels of \(0259\) and \(1289\), exactly
as the generator does. The present audit checked both cases, including
nonzero-power and distinct-circle requirements.

The dated checkpoint's closing implementation-status paragraph describes
9 August 2026, not the current package. Only its explicit geometric obstruction
is invoked here; the current exact line-carrier branch has its separate replay.

## Orbit clauses and scope

The generator applies each canonical exclusion under all permutations of
the five carrier labels and the five outside labels. Relabelling preserves
the hypotheses and contradictions above. Its deduplicated orbit counts are
2400, 7200, 3600 and 7200, respectively. Those are generated directly when
each canonical CNF is emitted; no retained orbit-census file is read.

These arguments validate the four geometric cut families. They do not, by
themselves, establish the unsatisfiability of all 122 remaining finite cases;
that is the separate certified SAT replay. Nor do they replace the other
carrier branches in the n=10 proof or constitute a Lean formalization.
