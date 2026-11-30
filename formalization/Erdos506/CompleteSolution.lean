import Erdos506.Canonical

/-!
# Complete public statement of Erdős problem 506

This module gives the original finite Euclidean point-set problem an explicit
public interface. A counted circle has strictly positive radius and contains
at least three selected points. The selected points need not be in general
position: collinear triples are allowed.

The geometric lower bound and the attaining constructions are supplied by
Rafał Wrona's full independent formalization, imported through
`Erdos506.Canonical`. The new proofs below establish the finite-set and
positive-radius semantic bridges and expose the exact minimum, its two
directions, and its exceptional and numerical cases. No lower bound,
classification, or existence statement is an extra hypothesis.
-/

namespace Erdos506.Complete

open EuclideanGeometry

/-- The ordinary real Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Distinct positive-radius circles through at least three selected points. -/
def circles (P : Set Plane) : Set (Sphere Plane) :=
  {c | 0 < c.radius ∧ 3 ≤ {p ∈ P | p ∈ c}.ncard}

/-- The number of such circles. `circles_finite` proves that this is a finite
cardinality whenever the selected point set is finite. -/
noncomputable def circleCount (P : Set Plane) : ℕ :=
  (circles P).ncard

/-- The exact answer on the domain `4 ≤ n`. The exceptional values at
`n = 6, 7, 8` are included explicitly. -/
def minimum (n : ℕ) : ℕ :=
  if n = 6 then 8
  else if n = 7 then 11
  else if n = 8 then 17
  else 1 + Nat.choose (n - 1) 2 - (n - 1) / 2

/-- Exactly `n` distinct points, neither all collinear nor all concyclic. -/
def Admissible (n : ℕ) (P : Set Plane) : Prop :=
  P.Finite ∧ P.ncard = n ∧ ¬Collinear ℝ P ∧ ¬Cospherical P

/-- The possible circle counts for the original finite point-set problem. -/
def attainableCounts (n : ℕ) : Set ℕ :=
  {k | ∃ P : Set Plane, Admissible n P ∧ circleCount P = k}

/-- Every trace on a circle is finite for a finite selected point set. -/
theorem selectedPoints_finite (P : Set Plane) (hP : P.Finite)
    (c : Sphere Plane) : {p ∈ P | p ∈ c}.Finite :=
  hP.subset (by intro p hp; exact hp.1)

/-- A sphere containing three selected points automatically has positive
radius. Thus degenerate or negative-radius spheres cannot affect the answer. -/
theorem richSphere_radius_positive (P : Set Plane) (hP : P.Finite)
    (c : Sphere Plane) (hc : 3 ≤ {p ∈ P | p ∈ c}.ncard) :
    0 < c.radius := by
  classical
  have hc' : 3 ≤ {p ∈ V4.pointSet (finsetConfiguration hP.toFinset) |
      p ∈ c}.ncard := by
    simpa only [pointSet_finsetConfiguration, hP.coe_toFinset] using hc
  exact richSphere_radius_pos (finsetConfiguration hP.toFinset) ⟨c, hc'⟩

private theorem richSpheres_finset_finite (P : Finset Plane) :
    {c : Sphere Plane | 3 ≤ {p ∈ (P : Set Plane) | p ∈ c}.ncard}.Finite := by
  classical
  have hf : Finite (RichSphere (finsetConfiguration P)) :=
    Finite.of_equiv (V1.DeterminedCircle (finsetConfiguration P))
      (richSphereEquivDetermined (finsetConfiguration P)).symm
  simpa only [RichSphere, pointSet_finsetConfiguration] using hf

/-- Finiteness of the sphere set used by the canonical theorem. This follows
from its bijection with the finite image of noncollinear selected triples. -/
theorem richSpheres_finite (P : Set Plane) (hP : P.Finite) :
    {c : Sphere Plane | 3 ≤ {p ∈ P | p ∈ c}.ncard}.Finite := by
  simpa only [hP.coe_toFinset] using richSpheres_finset_finite hP.toFinset

/-- Adding positive radius leaves the canonical counted set unchanged. -/
theorem circles_eq_richSpheres (P : Set Plane) (hP : P.Finite) :
    circles P = {c : Sphere Plane | 3 ≤ {p ∈ P | p ∈ c}.ncard} := by
  ext c
  exact ⟨fun hc => hc.2,
    fun hc => ⟨richSphere_radius_positive P hP c hc, hc⟩⟩

/-- The set being counted is genuinely finite. In particular, the convention
that `Set.ncard` is zero on infinite sets cannot create a spurious minimum. -/
theorem circles_finite (P : Set Plane) (hP : P.Finite) : (circles P).Finite := by
  rw [circles_eq_richSpheres P hP]
  exact richSpheres_finite P hP

/-- The explicit proper-circle count agrees with the proved canonical count. -/
theorem circleCount_eq_canonical (P : Set Plane) (hP : P.Finite) :
    circleCount P = Erdos506.numCircles P := by
  unfold circleCount Erdos506.numCircles
  rw [circles_eq_richSpheres P hP]

/-- On a finite set with at least three points, `Cospherical` means precisely
containment in an ordinary positive-radius circle. -/
theorem cospherical_iff_contained_in_properCircle (P : Set Plane)
    (hP : P.Finite) (hcard : 3 ≤ P.ncard) :
    Cospherical P ↔ ∃ c : Sphere Plane, 0 < c.radius ∧ P ⊆ (c : Set Plane) := by
  constructor
  · intro hcos
    obtain ⟨c, hc⟩ := cospherical_iff_exists_sphere.mp hcos
    refine ⟨c, ?_, hc⟩
    apply richSphere_radius_positive P hP c
    have htrace : {p ∈ P | p ∈ c} = P := by
      ext p
      exact ⟨fun hp => hp.1, fun hp => ⟨hp, hc hp⟩⟩
    simpa only [htrace] using hcard
  · rintro ⟨c, _, hc⟩
    exact cospherical_iff_exists_sphere.mpr ⟨c, hc⟩

/-- The public formula is the numerical target of the full imported proof. -/
theorem minimum_eq_v1Target (n : ℕ) : minimum n = Erdos506.v1Target n := rfl

/-- Exact minimum in the finite-set formulation, with positive-radius circles. -/
theorem exactMinimum_finset (n : ℕ) (hn : 4 ≤ n) :
    IsLeast {k : ℕ | ∃ P : Finset Plane,
      P.card = n ∧ ¬Collinear ℝ (P : Set Plane) ∧
      ¬Cospherical (P : Set Plane) ∧ circleCount (P : Set Plane) = k}
      (minimum n) := by
  have h := Erdos506.erdos_506 n hn
  have heq :
      {k : ℕ | ∃ P : Finset Plane,
        P.card = n ∧ ¬Collinear ℝ (P : Set Plane) ∧
        ¬Cospherical (P : Set Plane) ∧ circleCount (P : Set Plane) = k} =
      {k : ℕ | ∃ P : Finset Plane,
        P.card = n ∧ ¬Collinear ℝ (P : Set Plane) ∧
        ¬Cospherical (P : Set Plane) ∧ Erdos506.numCircles (P : Set Plane) = k} := by
    ext k
    simp only [Set.mem_setOf_eq, circleCount_eq_canonical _ (Finset.finite_toSet _)]
  rw [heq, minimum_eq_v1Target]
  exact h

/-- The finite-set and finite `Set` formulations have exactly the same
attainable values; no extra configurations enter through `Set.ncard`. -/
theorem attainableCounts_eq_finset (n : ℕ) :
    attainableCounts n = {k : ℕ | ∃ P : Finset Plane,
      P.card = n ∧ ¬Collinear ℝ (P : Set Plane) ∧
      ¬Cospherical (P : Set Plane) ∧ circleCount (P : Set Plane) = k} := by
  ext k
  constructor
  · rintro ⟨P, ⟨hfinite, hcard, hnon, hcos⟩, hcount⟩
    refine ⟨hfinite.toFinset, ?_, ?_, ?_, ?_⟩
    · simpa only [Set.ncard_eq_toFinset_card P hfinite] using hcard
    · simpa only [hfinite.coe_toFinset] using hnon
    · simpa only [hfinite.coe_toFinset] using hcos
    · simpa only [hfinite.coe_toFinset] using hcount
  · rintro ⟨P, hcard, hnon, hcos, hcount⟩
    exact ⟨(P : Set Plane),
      ⟨P.finite_toSet, (Set.ncard_coe_finset P).trans hcard, hnon, hcos⟩,
      hcount⟩

/-- The full exact minimum for every `n ≥ 4`. `IsLeast` includes both an
attaining configuration and the lower bound for every admissible configuration. -/
theorem exactMinimum (n : ℕ) (hn : 4 ≤ n) :
    IsLeast (attainableCounts n) (minimum n) := by
  rw [attainableCounts_eq_finset]
  exact exactMinimum_finset n hn

/-- A fully expanded statement of the original finite Euclidean problem. -/
theorem problem506 (n : ℕ) (hn : 4 ≤ n) :
    IsLeast {k : ℕ | ∃ P : Set (EuclideanSpace ℝ (Fin 2)),
      P.Finite ∧ P.ncard = n ∧ ¬Collinear ℝ P ∧
      ¬EuclideanGeometry.Cospherical P ∧
      Set.ncard {c : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) |
        0 < c.radius ∧ 3 ≤ {p ∈ P | p ∈ c}.ncard} = k}
      (if n = 6 then 8 else if n = 7 then 11 else if n = 8 then 17
        else 1 + Nat.choose (n - 1) 2 - (n - 1) / 2) := by
  simpa only [attainableCounts, Admissible, circleCount, circles, minimum,
    and_assoc] using exactMinimum n hn

/-- Universal lower bound, separately available without unpacking `IsLeast`. -/
theorem universalLowerBound (n : ℕ) (hn : 4 ≤ n) (P : Set Plane)
    (hP : Admissible n P) : minimum n ≤ circleCount P :=
  (exactMinimum n hn).2 ⟨P, hP, rfl⟩

/-- For every allowed cardinality, an actual Euclidean configuration attains
the bound. This is existential sharpness, with no assumed solver result. -/
theorem attainingConfiguration (n : ℕ) (hn : 4 ≤ n) :
    ∃ P : Set Plane, Admissible n P ∧ circleCount P = minimum n :=
  (exactMinimum n hn).1

/-- From nine points onward the uniform formula has no exceptional cases. -/
theorem uniformMinimum (n : ℕ) (hn : 9 ≤ n) :
    IsLeast (attainableCounts n)
      (1 + Nat.choose (n - 1) 2 - (n - 1) / 2) := by
  have h6 : n ≠ 6 := by omega
  have h7 : n ≠ 7 := by omega
  have h8 : n ≠ 8 := by omega
  simpa only [minimum, if_neg h6, if_neg h7, if_neg h8] using
    exactMinimum n (by omega)

/-- All small values in the theorem domain. -/
theorem smallMinimumValues :
    IsLeast (attainableCounts 4) 3 ∧ IsLeast (attainableCounts 5) 5 ∧
    IsLeast (attainableCounts 6) 8 ∧ IsLeast (attainableCounts 7) 11 ∧
    IsLeast (attainableCounts 8) 17 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [minimum] using exactMinimum 4 (by decide)
  · simpa only [minimum] using exactMinimum 5 (by decide)
  · simpa only [minimum] using exactMinimum 6 (by decide)
  · simpa only [minimum] using exactMinimum 7 (by decide)
  · simpa only [minimum] using exactMinimum 8 (by decide)

/-- The eight-point exception is seventeen. -/
theorem exceptionEight : IsLeast (attainableCounts 8) 17 := by
  simpa [minimum] using exactMinimum 8 (by decide)

/-- Corrected twelve-point exact minimum: fifty-one, including sharpness. -/
theorem minimumTwelve : IsLeast (attainableCounts 12) 51 := by
  simpa [minimum, Nat.choose] using exactMinimum 12 (by decide)

/-- Thirteen-point exact minimum. -/
theorem minimumThirteen : IsLeast (attainableCounts 13) 61 := by
  simpa [minimum, Nat.choose] using exactMinimum 13 (by decide)

/-- Fourteen-point exact minimum. -/
theorem minimumFourteen : IsLeast (attainableCounts 14) 73 := by
  simpa [minimum, Nat.choose] using exactMinimum 14 (by decide)

end Erdos506.Complete
