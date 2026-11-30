# Numerical theorem and current proof routes

For distinct planar points that are neither all collinear nor all concyclic,
count proper Euclidean circles through at least three selected points. Under
this convention:

- `f(8)=17`;
- for every `n>=9`, `f(n)=1+C(n-1,2)-floor((n-1)/2)`.

The repaired n=12 computer-assisted proof assumes `q<=50`, excludes carriers
of size at least seven, and starts from all 920 remaining profiles with
`B<=70` and `b6<=4`. The documented geometric local inputs and restored-centre
Melchior inequality reduce this complete domain to two profiles. Fresh
geometric/completion terminals exclude both. An exact rational construction
determines 51 proper circles. Hence `f(12)=51`.

The separate Lean proof by Rafał Wrona establishes the full exact `IsLeast`
endpoint over finite subsets of `EuclideanSpace ℝ (Fin 2)`. Included wrappers
state the primitive circle count and numerical target independently of the
upstream target definition, and specialize the lower bound to 12 and 14
points. The full target also includes the smaller exceptional values
`f(6)=8` and `f(7)=11`. See `formal/README.md` for source pins, attribution,
required builds, transitive axiom checks, and the optional fresh kernel replay.

The predecessor n=14 computational exclusion is withdrawn after discovery
of an inconsistent crossing budget and incomplete cyclic-order enumeration.
Its negative logs cannot prove `f(14)=73`. The current n=14 claim is justified
by the independent formal endpoint, which uses a different mathematical
route. That theorem does not retroactively validate the defective algorithm.

The n=13 computational packages B80, B81, B82 and B83 remain available with
their existing reduction and retained-output-check scope; the formal theorem
provides an independent route to `f(13)=61` as well. Manifests establish
integrity, and live checks establish their explicitly documented obligations;
neither historical markers nor a structural bundle check replace a missing
mathematical argument.
