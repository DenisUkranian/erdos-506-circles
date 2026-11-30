# What the complete Lean proof proves

This document maps the mathematical statement to the source declarations that
prove it. The vendored proof is Rafał Wrona's independent Lean development,
with the source provenance and import-only integration changes recorded in
[SOURCE_MANIFEST.json](SOURCE_MANIFEST.json). It is a proof of the geometric
problem, including sharpness for every admissible cardinality.

## 1. The statement and its convention

For a finite set `P` of distinct points of the real Euclidean plane, let

\[
c(P)=\#\{\text{circles containing at least three points of }P\}.
\]

The admissibility conditions are that `P` is not contained in a line and is
not contained in a circle. Collinear triples are allowed. This is the Elliott
convention discussed on the [official problem page](https://www.erdosproblems.com/506)
and adopted in [the Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/506.lean).
The original short question needs a nondegeneracy convention; these two
hypotheses specify exactly which interpretation is proved here.

For every integer `n >= 4`, the minimum is

\[
f(n)=
\begin{cases}
8,&n=6,\\
11,&n=7,\\
17,&n=8,\\
1+\binom{n-1}{2}-\left\lfloor\dfrac{n-1}{2}\right\rfloor,&\text{otherwise}.
\end{cases}
\]

In particular, `f(4)=3`, `f(5)=5`, `f(12)=51`, and `f(14)=73`. The uniform
formula applies to every `n >= 9`; the exceptional values at 6, 7, and 8 must
not be replaced by that formula.

The canonical declaration in [Erdos506/Canonical.lean](Erdos506/Canonical.lean)
is `Erdos506.erdos_506`. It asserts `IsLeast` of the set of realizable counts:

```lean
theorem erdos_506 (n : ℕ) (hn : 4 ≤ n) :
    IsLeast {k : ℕ | ∃ P : Finset Point2,
      P.card = n ∧ ¬Collinear ℝ (P : Set Point2) ∧
      ¬Cospherical (P : Set Point2) ∧
      numCircles (P : Set Point2) = k}
      (v1Target n)
```

Here `Point2` is Mathlib's `EuclideanSpace ℝ (Fin 2)`. `v1Target` is the
piecewise formula displayed above. `IsLeast` has two conclusions: the value
is attained by an admissible configuration, and every admissible
configuration has at least that many circles. Thus the theorem also proves
that admissible configurations exist for every `n >= 4`.

The domain matches the Formal Conjectures statement. Below four points
there is no admissible configuration: a set of at most two points is
collinear, and three noncollinear points have a circumcircle. A minimum over
the admissible class would therefore have an empty domain at those sizes.

The new public interface in
[Erdos506/CompleteSolution.lean](Erdos506/CompleteSolution.lean) also exposes
the problem using a finite `Set` and an explicit positive-radius condition.
Its principal declarations are:

| Declaration in `Erdos506.Complete` | Public conclusion |
| --- | --- |
| `problem506` | Fully expanded `IsLeast` statement, with `EuclideanSpace ℝ (Fin 2)`, `P.Finite`, distinct-point cardinality, both nondegeneracy conditions, positive-radius circle count, and the piecewise formula visible in the type. |
| `exactMinimum` | The same exact statement using named public definitions. |
| `universalLowerBound` | Every admissible set has at least `minimum n` circles. |
| `attainingConfiguration` | For every `n >= 4`, some admissible Euclidean set attains `minimum n`. |
| `uniformMinimum` | The unexceptional formula for all `n >= 9`. |
| `smallMinimumValues`, `exceptionEight` | The five exact values at sizes 4 through 8, and the eight-point exception separately. |
| `minimumTwelve`, `minimumThirteen`, `minimumFourteen` | The exact values 51, 61, and 73, each including attainment. |

`Complete.attainableCounts_eq_finset` proves the two set formulations have
exactly the same attainable values. `Complete.circles_finite` explicitly
proves finiteness of the counted set, and
`Complete.cospherical_iff_contained_in_properCircle` proves the stated
meaning of the nonconcyclicity condition. These are bridges to the complete
geometric proof, not additional geometric assumptions.

## 2. Why the internal count is the ordinary circle count

The proof uses finite labelled configurations internally and an ordinary
finite point set at the public boundary. The following bridges prevent a
change of mathematical problem during that translation.

| Issue | Definition or proved bridge | Consequence |
| --- | --- | --- |
| Real plane | `V4.Point2 := EuclideanSpace ℝ (Fin 2)` | The objects are actual Euclidean points over the real numbers. |
| Distinct selected points | `V4.Configuration α := α ↪ Point2` | Injectivity is part of the type. Different labels cannot name the same point. |
| Genuine circles | `V4.ProperCircle := {s : Sphere Point2 // 0 < s.radius}` | The internal circles have strictly positive radius. |
| Three-point determination | `V4.properCircumcircle`, `V4.properCircle_eq_properCircumcircle_of_support` | A noncollinear triple gives its unique proper circumcircle. |
| Finite set of circles | `V4.determinedCircles cfg` | This is a `Finset`: the image of the finite set of noncollinear triples under the circumcircle map. Repeated occurrences of a circle are merged by `Finset.image`. |
| Internal count | `V4.circleCount cfg := (determinedCircles cfg).card` | The proof counts distinct circles, not triples or an arbitrary incidence relation. |
| Public count | `Erdos506.numCircles` | This is the `Set.ncard` of Mathlib spheres containing at least three selected points, matching the Formal Conjectures definition. |
| Positive radius at the public boundary | `richSphere_radius_pos` | A sphere containing at least three distinct selected points necessarily has positive radius; zero and negative radii add no counted objects. |
| Equality of the two circle families | `richSphereEquivDetermined` | An explicit equivalence identifies rich Mathlib spheres with the finite subtype of determined proper circles. In particular, the public set of counted spheres is finite. |
| Equality of counts | `numCircles_pointSet_eq_circleCount` | The public `Set.ncard` is exactly the internal `Finset.card`. The convention that `Set.ncard` is zero on an infinite set cannot change the result here. |
| Configuration to point set | `configurationFinset`, `card_configurationFinset`, `coe_configurationFinset` | The witness keeps exactly the same points and cardinality. |
| Point set to configuration | `finsetConfiguration`, `pointSet_finsetConfiguration` | Every finite point set covered by the public theorem is covered by the internal lower bound. |
| Nonconcyclicity | `V1.notConcyclic_of_not_cospherical` and `not_cospherical_of_V1_notConcyclic` | Mathlib's `¬Cospherical` and the internal exclusion of a common proper circle agree on the theorem domain. |

Most of the semantic bridge is in
[Canonical.lean](Erdos506/Canonical.lean). The geometric finite-image
construction is in [V4/CircleBridge.lean](Erdos506/V4/CircleBridge.lean),
and the shared types are in [V4/Model.lean](Erdos506/V4/Model.lean).
The `V4` namespace on the shared `circleCount` definition does not impose
the `NoFourConcyclic` hypothesis. The public lower bound uses
`V1.Admissible`, defined in [V1/Model.lean](Erdos506/V1/Model.lean) as only
noncollinearity together with nonconcyclicity.

## 3. The two halves of the minimum

The outer dependency structure is:

```mermaid
flowchart TD
  A["Geometric lower bound: V1.Main"] --> C["Canonical.erdos_506"]
  B["Attaining configurations: V1.Sharpness"] --> C
  A --> B
  D["Finite circle and point-set bridges"] --> C
  C --> E["Literal Euclidean public endpoints"]
```

The dependency from the lower bound to sharpness is intentional. For the
uniform construction, an explicit upper bound and the already proved
universal lower bound give equality. The lower-bound module does not import
the sharpness module, so this introduces no circular argument.

### Universal lower bound

The final lower theorem is
`Erdos506.V1.circleCount_ge_v1Target` in
[V1/Main.lean](Erdos506/V1/Main.lean). Its mathematical parameters are only
a finite injective configuration, its two admissibility hypotheses, and
`4 <= Fintype.card α`.

Several intermediate lemmas expose geometric interfaces or finite-case
callbacks. `V1.Main` supplies proofs of all of them before publishing its
theorem. In particular, its inputs are not assumed UNSAT results, asserted
circle bounds, or externally supplied arrangement principles.

The actual final routing is in
[V1/LangerApplicationAssembly.lean](Erdos506/V1/LangerApplicationAssembly.lean):
the finite core `4..13`, the finite window `14..22`, and the infinite tail
`n >= 23`. This routing differs from thresholds in some informal or earlier
conditional arguments. The final route uses no unproved Langer principle.

| Cardinalities | Source endpoint in the actual route | Required minimum |
| --- | --- | --- |
| 4, 5 | `SmallBasic.circleCount_ge_target_of_card_four`, `circleCount_ge_target_of_card_five`, via `SmallReduction` | 3, 5 |
| 6 | `SmallSixClassifier.circleCount_ge_target_of_card_six` | 8 |
| 7 | `Seven.circleCount_ge_target_of_card_seven` | 11 |
| 8 | `Eight.circleCount_ge_target_of_card_eight` | 17 |
| 9 | `NineComplete.circleCount_ge_twenty_five_of_card_nine` | 25 |
| 10 | `TenFive.circleCount_ge_thirty_three_of_card_ten` | 33 |
| 11 | `Eleven.circleCount_ge_forty_one_of_card_eleven_without_langer` | 41 |
| 12 | `Twelve.circleCount_ge_fifty_one_of_card_twelve` | 51 |
| 13 | `ThirteenFull.circleCount_ge_sixty_one_of_card_thirteen` | 61 |
| 14 through 22 | `LangerApplicationFiniteWindowFinal.v1UniformTarget_le_circleCount_finiteWindow_without_langer` | The uniform formula |
| Every `n >= 23` | `LangerApplicationTail.v1UniformTarget_le_circleCount_tail_without_langer` | The uniform formula |

In this table the prefix before the declaration is a source file stem,
not an additional Lean namespace. The small-case router also discharges
configurations with no collinear triple through the V3 lower bound and
configurations with no four concyclic points through the V4 lower bound.
The remaining `SmallHardCase` is passed to the finite endpoints; it is not
an extra hypothesis of the final theorem.

### What closes the geometric interfaces

`V1.Main` constructs the real-plane Melchior and even-arrangement
principles using
[Incidence/RealPlaneArrangementPrinciples.lean](Erdos506/Incidence/RealPlaneArrangementPrinciples.lean).
The guarded Kelly–Moser instances used in the proof are constructed by
`realPlaneKellyMoserPrincipleOfFiniteSizes` in
[Incidence/RealPlaneKellyMoserFiniteRangeFinish.lean](Erdos506/Incidence/RealPlaneKellyMoserFiniteRangeFinish.lean).
Radical-axis cross-block geometry and the six-point conic input are supplied
by the proved real-plane endpoints in
[Incidence/RadicalAxisFourFour.lean](Erdos506/Incidence/RadicalAxisFourFour.lean)
and [Incidence/SixConicU17.lean](Erdos506/Incidence/SixConicU17.lean).

The ten-point reduction, eleven-point residual geometry, and twelve-point
Gram, grid, gallery, and direction interfaces are also instantiated inside
`V1.Main`. Its twelve-point call supplies
`realPlaneTwelveGramPrinciple`, `realPlaneTwelveGridPrinciple`, the proved
gallery assembly, and the proved direction assembly. None of these remains
a parameter of the exported lower theorem.

The finite-window dispatcher first derives a rich-block residual from a
hypothetical counterexample. It then eliminates both possible block kinds:

| Size | Circle-block terminal | Line-block terminal |
| --- | --- | --- |
| 14 | Six-point rich-circle finish | Six-point rich-line endpoint |
| 15 | Six- or seven-point rich-circle finishes | Six- or seven-point rich-line finishes |
| 16 | Seven- or eight-point rich-circle finishes | Seven-point endpoint or eight-point pencil bound |
| 17 | Eight-point rich-circle finish | Eight-point rich-line endpoint |
| 18 | Eight-point rich-circle finish | Eight-point rich-line endpoint |
| 19 through 22 | `circle_impossible_of_ge_nineteen` | `line_impossible_of_sixteenEight_or_ge_nineteen` |

These cases exhaust the cardinalities and block sizes proved possible by
`FiniteWindowRichBlockResidual`. The dispatcher invokes a proof in every
case; it has no residual callback argument.

For `n >= 23`, the proof derives a strict block-size cap from a
counterexample, applies the cap-sensitive Melchior master inequality, and
proves an arithmetic gap against one less than the target. The resulting
contradiction is uniform in `n`; the infinite tail is not established by
checking a finite list of cardinalities.

### Attainment and nonvacuity

The final existence theorem is `Erdos506.V1.exists_v1_extremizer` in
[V1/Sharpness.lean](Erdos506/V1/Sharpness.lean). It supplies a finite label
type, an injective real-plane configuration, the exact number of labels,
both admissibility conditions, and equality of its circle count with the
target.

| Size | Construction and verification |
| --- | --- |
| 6 | [SharpSixConstruction.lean](Erdos506/V1/SharpSixConstruction.lean): an explicit coordinate configuration, eight distinct proper circles, and complete triple coverage. |
| 7 | [SharpSevenConstruction.lean](Erdos506/V1/SharpSevenConstruction.lean): an explicit coordinate configuration using `Real.sqrt 3`, eleven distinct proper circles, and complete triple coverage. |
| 8 | [SharpEightConstruction.lean](Erdos506/V1/SharpEightConstruction.lean): an explicit coordinate configuration, seventeen distinct proper circles, and complete triple coverage. |
| All other `n >= 4` | [PairedConstruction.lean](Erdos506/V1/PairedConstruction.lean): a circle with antipodal pairs, at most one additional boundary point, and its centre. |

The finite constructions prove coordinate injectivity, circle membership,
positive radii, support distinctness, and coverage of every noncollinear
triple. Their finite support tables are verified by Lean proofs; a table's
existence is not itself an assumed geometric certificate. For the uniform
construction, `r = (n - 1) / 2` antipodal pairs and
`e = (n - 1) % 2` additional boundary points give `2*r + e + 1 = n`.
The theorem `pairedConfiguration_circleCount_le` gives the required upper
bound, and `pairedConfiguration_circleCount_eq_v1Target` combines it with
the universal lower bound. Canonical then transports every witness to a
`Finset` of actual Euclidean points.

## 4. Source closure and trust boundary

The vendored dependency closure of `Erdos506.Canonical` contains **419
project modules**. Every project import reachable from that endpoint is
included. The source manifest records the individual files, original
revision, and hashes. Additional public statement and audit modules sit
above this closure.

The upstream repository also contains unused experiments and alternative
routes. Excluding a module that is not in the transitive import closure
does not remove an obligation from this theorem. In particular, the
excluded `UngarSixEvenAllowable` experiment is not the source of a trusted
native computation in the canonical proof. A historical `FanoBV.lrat`
file is not an external certificate read by the current theorem: the
included `FanoBV.lean` proves its bit-vector statements by ordinary proof
steps, `bv_omega`, and `decide +kernel`.

The verification workflow checks the exported declarations' transitive
axioms. The accepted result is exactly:

```text
propext
Classical.choice
Quot.sound
```

Those are standard Lean foundations used by Mathlib. `sorryAx`, a
project-specific axiom, a trusted `native_decide` result, or a remaining
geometric-principle argument would fail this standard. The axiom report
and the theorem's type are complementary: the report detects admitted
dependencies, while the type shows whether a desired conclusion was
silently retained as an assumption. The canonical type above contains
only the intended size condition.

Compilation checks formal proof terms against Lean's kernel and the
pinned library environment. It does not assign a numerical probability
of correctness to the interpretation of an informal question. The
explicit geometric bridges and the primary-statement comparison in this
document address that separate interpretation question.

## 5. Relation to the computational archive

This complete formal proof is an independently developed proof of the
same geometric minimum. It does not assert that every earlier search,
root enumeration, or solver terminal in the historical computational
archive was valid.

In particular, the withdrawn earlier fourteen-point computational
endpoint is not used to justify the new formal theorem. The finite-window
Lean proof establishes the fourteen-point lower bound geometrically, and
the attainment theorem supplies a matching configuration. Likewise, the
twelve-point geometric lower bound is proved inside Lean and is not
assumed from the repaired external search. The archived names and links
can therefore be retained without confusing the archive's verification
history with the hypotheses of the complete Lean theorem.
