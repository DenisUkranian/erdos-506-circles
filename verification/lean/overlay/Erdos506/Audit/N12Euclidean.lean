import Erdos506.Audit.N12Lower
import Erdos506.V1.CircleCenterUpper

/-!
# Twelve real points determine at least fifty-one circles

The geometric count bridge is copied from Rafał Wrona's frozen Canonical.lean
(f647646e77e48c10cf7928d5203214b520537506), under an independent namespace.
Only the exact twelve-point lower bound is asserted here. This module does
not certify the user's Python/SAT encoding or its enumerated terminals.
-/
namespace IndependentN12
open Erdos506

open EuclideanGeometry
open V4

/-- Verbatim mathematical definition used by Formal Conjectures. -/
noncomputable def numCircles (P : Set Point2) : ℕ :=
  Set.ncard {s : Sphere Point2 | 3 ≤ {p ∈ P | p ∈ s}.ncard}

noncomputable def sphereLabelTrace {α : Type*} [Fintype α]
    (cfg : Configuration α) (s : Sphere Point2) : Finset α := by
  classical
  exact Finset.univ.filter fun x => cfg x ∈ s

@[simp] theorem mem_sphereLabelTrace {α : Type*} [Fintype α]
    (cfg : Configuration α) (s : Sphere Point2) (x : α) :
    x ∈ sphereLabelTrace cfg s ↔ cfg x ∈ s := by
  classical
  simp [sphereLabelTrace]

theorem selectedOnSphere_eq_image {α : Type*} [Fintype α]
    (cfg : Configuration α) (s : Sphere Point2) :
    {p ∈ pointSet cfg | p ∈ s} =
      cfg '' (sphereLabelTrace cfg s : Set α) := by
  ext p
  constructor
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨x, mem_sphereLabelTrace cfg s x |>.mpr hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, (mem_sphereLabelTrace cfg s x).mp hx⟩

theorem selectedOnSphere_ncard {α : Type*} [Fintype α]
    (cfg : Configuration α) (s : Sphere Point2) :
    {p ∈ pointSet cfg | p ∈ s}.ncard = (sphereLabelTrace cfg s).card := by
  classical
  rw [selectedOnSphere_eq_image]
  rw [cfg.injective.injOn.ncard_image]
  simp

theorem circleTrace_eq_sphereLabelTrace {α : Type*} [Fintype α]
    (cfg : Configuration α) (c : ProperCircle) :
    circleTrace cfg c = sphereLabelTrace cfg c.1 := by
  classical
  ext x
  simp [mem_circleTrace, mem_sphereLabelTrace,
    EuclideanGeometry.mem_sphere, dist_eq_norm]

abbrev RichSphere {α : Type*} [Fintype α] (cfg : Configuration α) :=
  {s : Sphere Point2 // 3 ≤ {p ∈ pointSet cfg | p ∈ s}.ncard}

theorem richSphere_radius_pos {α : Type*} [Fintype α]
    (cfg : Configuration α) (s : RichSphere cfg) : 0 < s.1.radius := by
  classical
  have hcard : 3 ≤ (sphereLabelTrace cfg s.1).card := by
    rw [← selectedOnSphere_ncard cfg s.1]
    exact s.2
  have hone : 1 < (sphereLabelTrace cfg s.1).card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hone
  have hxs : cfg x ∈ s.1 := (mem_sphereLabelTrace cfg s.1 x).mp hx
  have hys : cfg y ∈ s.1 := (mem_sphereLabelTrace cfg s.1 y).mp hy
  have hrnonneg : 0 ≤ s.1.radius := s.1.radius_nonneg_of_mem hxs
  by_contra hnot
  have hrzero : s.1.radius = 0 := le_antisymm (le_of_not_gt hnot) hrnonneg
  have hxc : cfg x = s.1.center := by
    apply dist_eq_zero.mp
    rw [EuclideanGeometry.mem_sphere.mp hxs, hrzero]
  have hyc : cfg y = s.1.center := by
    apply dist_eq_zero.mp
    rw [EuclideanGeometry.mem_sphere.mp hys, hrzero]
  exact hxy (cfg.injective (hxc.trans hyc.symm))

noncomputable def richSphereToDetermined {α : Type*} [Fintype α]
    [DecidableEq α]
    (cfg : Configuration α) : RichSphere cfg → V1.DeterminedCircle cfg :=
  fun s => ⟨⟨s.1, richSphere_radius_pos cfg s⟩, by
    apply V1.mem_determinedCircles_of_three_le_circleTrace
    rw [circleTrace_eq_sphereLabelTrace,
      ← selectedOnSphere_ncard cfg s.1]
    exact s.2⟩

noncomputable def determinedToRichSphere {α : Type*} [Fintype α]
    (cfg : Configuration α) : V1.DeterminedCircle cfg → RichSphere cfg :=
  fun c => ⟨c.1.1, by
    rw [selectedOnSphere_ncard,
      ← circleTrace_eq_sphereLabelTrace cfg c.1]
    exact V3.circleSupport_card_ge_three cfg c⟩

noncomputable def richSphereEquivDetermined {α : Type*} [Fintype α]
    [DecidableEq α]
    (cfg : Configuration α) :
    RichSphere cfg ≃ V1.DeterminedCircle cfg where
  toFun := richSphereToDetermined cfg
  invFun := determinedToRichSphere cfg
  left_inv s := by
    apply Subtype.ext
    rfl
  right_inv c := by
    apply Subtype.ext
    rfl

theorem numCircles_pointSet_eq_circleCount {α : Type*} [Fintype α]
    (cfg : Configuration α) :
    numCircles (pointSet cfg) = circleCount cfg := by
  classical
  unfold numCircles
  calc
    Set.ncard {s : Sphere Point2 | 3 ≤
        {p ∈ pointSet cfg | p ∈ s}.ncard} =
        Set.ncard {c : ProperCircle | c ∈ determinedCircles cfg} :=
      Set.ncard_congr' (richSphereEquivDetermined cfg)
    _ = circleCount cfg := by simp [circleCount]

noncomputable def finsetConfiguration (P : Finset Point2) : Configuration P :=
  ⟨fun p => p.1, Subtype.val_injective⟩

theorem pointSet_finsetConfiguration (P : Finset Point2) :
    pointSet (finsetConfiguration P) = (P : Set Point2) := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact x.2
  · intro hp
    exact ⟨⟨p, hp⟩, rfl⟩

noncomputable def configurationFinset {α : Type*} [Fintype α]
    (cfg : Configuration α) : Finset Point2 := by
  classical
  exact Finset.univ.image cfg

theorem card_configurationFinset {α : Type*} [Fintype α]
    (cfg : Configuration α) :
    (configurationFinset cfg).card = Fintype.card α := by
  classical
  rw [configurationFinset, Finset.card_image_of_injective _ cfg.injective]
  simp

theorem coe_configurationFinset {α : Type*} [Fintype α]
    (cfg : Configuration α) :
    (configurationFinset cfg : Set Point2) = pointSet cfg := by
  classical
  ext p
  simp [configurationFinset, pointSet]

theorem notConcyclic_of_not_cospherical {α : Type*} [Fintype α]
    (cfg : Configuration α) (hcos : ¬Cospherical (pointSet cfg)) :
    V1.NotConcyclic cfg := by
  classical
  intro c
  have hle : (circleTrace cfg c).card ≤ Fintype.card α := by
    simpa using Finset.card_le_card (Finset.subset_univ (circleTrace cfg c))
  by_contra hnot
  have hge : Fintype.card α ≤ (circleTrace cfg c).card :=
    Nat.le_of_not_gt hnot
  have hfull : circleTrace cfg c = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa using hge
  apply hcos
  rw [cospherical_iff_exists_sphere]
  refine ⟨c.1, ?_⟩
  rintro p ⟨x, rfl⟩
  apply mem_circleTrace.mp
  rw [hfull]
  simp

theorem not_cospherical_of_V1_notConcyclic
    {α : Type*} [Fintype α] [DecidableEq α]
    (cfg : Configuration α) (hcard : 3 ≤ Fintype.card α)
    (hnot : V1.NotConcyclic cfg) :
    ¬Cospherical (pointSet cfg) := by
  classical
  intro hcos
  rw [cospherical_iff_exists_sphere] at hcos
  obtain ⟨s, hs⟩ := hcos
  have htrace : sphereLabelTrace cfg s = Finset.univ := by
    ext x
    constructor
    · intro _
      simp
    · intro _
      exact (mem_sphereLabelTrace cfg s x).mpr (hs ⟨x, rfl⟩)
  have hselected : {p ∈ pointSet cfg | p ∈ s}.ncard = Fintype.card α := by
    rw [selectedOnSphere_ncard, htrace]
    simp
  let rs : RichSphere cfg := ⟨s, by rw [hselected]; exact hcard⟩
  let c : ProperCircle := ⟨s, richSphere_radius_pos cfg rs⟩
  have hcfull : circleTrace cfg c = Finset.univ := by
    rw [circleTrace_eq_sphereLabelTrace]
    exact htrace
  have hc := hnot c
  rw [hcfull] at hc
  simpa using hc

theorem finsetConfiguration_admissible (P : Finset Point2)
    (hnon : ¬Collinear ℝ (P : Set Point2))
    (hcos : ¬Cospherical (P : Set Point2)) :
    V1.Admissible (finsetConfiguration P) := by
  constructor
  · change ¬Collinear ℝ (pointSet (finsetConfiguration P))
    rw [pointSet_finsetConfiguration]
    exact hnon
  · apply notConcyclic_of_not_cospherical
    rw [pointSet_finsetConfiguration]
    exact hcos

theorem configurationFinset_not_collinear
    {α : Type*} [Fintype α] (cfg : Configuration α)
    (hnon : Noncollinear cfg) :
    ¬Collinear ℝ (configurationFinset cfg : Set Point2) := by
  simpa [coe_configurationFinset] using hnon

theorem configurationFinset_not_cospherical
    {α : Type*} [Fintype α] [DecidableEq α]
    (cfg : Configuration α) (hcard : 3 ≤ Fintype.card α)
    (hnot : V1.NotConcyclic cfg) :
    ¬Cospherical (configurationFinset cfg : Set Point2) := by
  rw [coe_configurationFinset]
  exact not_cospherical_of_V1_notConcyclic cfg hcard hnot


/-- An explicit statement about actual finite subsets of the real Euclidean plane. -/
theorem euclidean_lower_bound
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (hcard : P.card = 12)
    (hnon : ¬Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))))
    (hcos : ¬Cospherical (P : Set (EuclideanSpace ℝ (Fin 2)))) :
    51 ≤ Set.ncard {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) |
      3 ≤ {p ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) | p ∈ s}.ncard} := by
  classical
  change 51 ≤ numCircles (P : Set Point2)
  rw [← pointSet_finsetConfiguration P, numCircles_pointSet_eq_circleCount]
  exact Erdos506.Audit.n12_circleCount_ge_fifty_one
    (finsetConfiguration P) (finsetConfiguration_admissible P hnon hcos)
    (by simpa using hcard)

#print axioms Erdos506.Audit.n12_circleCount_ge_fifty_one
#print axioms numCircles_pointSet_eq_circleCount
#check @euclidean_lower_bound
#print axioms euclidean_lower_bound
end IndependentN12
