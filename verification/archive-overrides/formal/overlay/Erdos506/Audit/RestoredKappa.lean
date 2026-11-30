import Erdos506.V1.UniversalRows
import Erdos506.Incidence.RealPlaneArrangementPrinciples

/-! The restored-centre inequality, with real-plane Melchior discharged. -/
namespace Erdos506.Audit
open Erdos506.Incidence Erdos506.V4 Erdos506.V1
open scoped BigOperators
universe u

theorem restored_kappa_nonnegative
    {alpha : Type u} [Fintype alpha] [DecidableEq alpha]
    (cfg : Configuration alpha) (hadm : Erdos506.V1.Admissible cfg)
    (hcard : 3 <= Fintype.card alpha) (p : alpha) :
    0 <= ((Fintype.card alpha : ℤ) - 1) +
      (geometricBlockSystem cfg).pivotSigma p -
      ∑ s ∈ (geometricBlockSystem cfg).nontrivialSizes,
        (s : ℤ) * ((geometricBlockSystem cfg).lineDegree s p : ℤ) := by
  change 0 <= (geometricBlockSystem cfg).restoredKappa p
  exact kappa_nonneg_of_realPlaneMelchior realPlaneMelchiorPrinciple
    cfg hadm hcard p

theorem n12_restored_kappa_nonnegative
    {alpha : Type u} [Fintype alpha] [DecidableEq alpha]
    (cfg : Configuration alpha) (hadm : Erdos506.V1.Admissible cfg)
    (hcard : Fintype.card alpha = 12) (p : alpha) :
    0 <= (11 : ℤ) + (geometricBlockSystem cfg).pivotSigma p -
      ∑ s ∈ (geometricBlockSystem cfg).nontrivialSizes,
        (s : ℤ) * ((geometricBlockSystem cfg).lineDegree s p : ℤ) := by
  have h := restored_kappa_nonnegative cfg hadm (by omega) p
  simpa [hcard] using h

#print axioms n12_restored_kappa_nonnegative
end Erdos506.Audit
