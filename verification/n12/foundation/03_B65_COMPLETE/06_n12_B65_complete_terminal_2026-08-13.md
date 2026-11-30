# Erdős #506 — n=12: complete B=65 terminal

At `B=65`, exact local composition gives 13 profiles

\[
(b_3,b_4,b_5,b_6)=(24+2j,39-3j,j,2),\quad0\le j\le12.
\]

There are exactly two six-blocks. Their intersection size is `t=0,1,2`.
`verify_n12_B65_five_fourpack.cpp` normalizes the carrier symmetry, enumerates
every compatible five-block family, applies the exact local four-block caps,
and solves the required four-block clique problem. The complete 39-row census
leaves one incidence case only:

```text
(b3,b4,b5,b6)=(24,39,0,2), t=0.
```

Thus the two six-carriers are disjoint and cover all 12 points. Every point has
`d4<=13`; since the total four-block incidence is `4*39=156=12*13`, every point
has `d4=13`. Every four-block consequently meets each carrier in two points.

Lift the configuration to projective 3-space. A pair on either carrier gives a
chord in its carrier plane. A `2+2` four-block occurs exactly when its two
chords meet at the same point of the intersection line of the carrier planes.
Chord classes are matchings of sizes one through three. All 15 chords on each
carrier must occur: omitting one chord through a point would give at most
`4*3=12` four-blocks through that point, below 13.

The exact equations

```text
sum a_i = 15,  sum b_i = 15,  sum a_i*b_i = 39,
1 <= a_i,b_i <= 3
```

have four class-size tables. Three require four edge-disjoint perfect matchings
on a six-set. There is one `S6` orbit, and its exact concurrency determinants
force normalized conic parameters to collide.

The remaining table has three `3x3` and three `2x2` classes. Its 360 labelled
edge partitions form four `S6` orbits. Exact chord determinants eliminate
three; the fourth has one admissible carrier type. The 36 gluings of two copies
have maximum line-clique census

```text
6 gluings: 15
18 gluings: 13
12 gluings: 12
```

The six relevant gluings yield 12 line layers, all one point-permutation class.
For its representative 15-line arrangement, eight displayed collinearities
reduce to

\[
t\,(t^4-3t^3+4t^2-2t+1)=0.
\]

The exact block table forbids `t=0`. The Sturm sequence of the quartic is

```text
p,
p',
-5(t^2+2)/16,
-16.
```

It has one sign variation at both `-infinity` and `+infinity`, hence no real
root. This excludes the final line layer and therefore the final incidence
case.

Consequently

\[
\boxed{B\ne65},\qquad\boxed{B\ge66},\qquad\boxed{L\ge16}.
\]
