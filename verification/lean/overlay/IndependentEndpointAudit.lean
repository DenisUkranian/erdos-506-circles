import Erdos506.Canonical

/-!
Independent audit wrapper, 2026-11-30.

The statement is written in primitive Mathlib terms and restricted to the
domain claimed by Denis Paliy's computational repository. The proof invokes
the separately attributed frozen Lean endpoint by Rafał Wrona; it does not
assert correctness of the computational archive.
-/

namespace Independent506Audit

def target_all (n : Nat) : Nat :=
  if n = 6 then 8 else if n = 7 then 11 else if n = 8 then 17
  else 1 + Nat.choose (n - 1) 2 - (n - 1) / 2

theorem exact_all (n : Nat) (hn : 4 ≤ n) :
    IsLeast {k : Nat | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = n ∧
      ¬Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬EuclideanGeometry.Cospherical (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Set.ncard {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) |
        3 ≤ {p ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) | p ∈ s}.ncard} = k}
      (target_all n) := by
  exact Erdos506.erdos_506 n hn

def target (n : Nat) : Nat :=
  if n = 8 then 17 else 1 + Nat.choose (n - 1) 2 - (n - 1) / 2

theorem exact_from_eight (n : Nat) (hn : 8 ≤ n) :
    IsLeast {k : Nat | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = n ∧
      ¬Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬EuclideanGeometry.Cospherical (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Set.ncard {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) |
        3 ≤ {p ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) | p ∈ s}.ncard} = k}
      (target n) := by
  have hn4 : 4 ≤ n := by omega
  have hn6 : n ≠ 6 := by omega
  have hn7 : n ≠ 7 := by omega
  have htarget : target_all n = target n := by
    simp only [target_all, target, if_neg hn6, if_neg hn7]
  simpa only [htarget] using exact_all n hn4

theorem n14_euclidean_lower
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (hcard : P.card = 14)
    (hnon : ¬Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))))
    (hcos : ¬EuclideanGeometry.Cospherical (P : Set (EuclideanSpace ℝ (Fin 2)))) :
    73 ≤ Set.ncard {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) |
      3 ≤ {p ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) | p ∈ s}.ncard} := by
  let k := Set.ncard {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) |
    3 ≤ {p ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) | p ∈ s}.ncard}
  have hk : k ∈ {j : Nat | ∃ Q : Finset (EuclideanSpace ℝ (Fin 2)),
      Q.card = 14 ∧
      ¬Collinear ℝ (Q : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬EuclideanGeometry.Cospherical (Q : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Set.ncard {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) |
        3 ≤ {p ∈ (Q : Set (EuclideanSpace ℝ (Fin 2))) | p ∈ s}.ncard} = j} :=
    ⟨P, hcard, hnon, hcos, rfl⟩
  have h := (exact_all 14 (by decide)).2 hk
  norm_num [target_all, Nat.choose] at h
  exact h

#check @Erdos506.erdos_506
#print axioms Erdos506.erdos_506
#print axioms Erdos506.numCircles_pointSet_eq_circleCount
#print axioms Erdos506.V1.circleCount_ge_v1Target
#print axioms Erdos506.V1.exists_v1_extremizer
#check @exact_all
#print axioms exact_all
#print axioms exact_from_eight
#check @n14_euclidean_lower
#print axioms n14_euclidean_lower

end Independent506Audit
