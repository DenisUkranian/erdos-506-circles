import Erdos506.V1.Twelve
import Erdos506.V1.TwelveGridGeometryFinal
import Erdos506.V1.TwelveGram
import Erdos506.V1.TwelveGalleryTypeACutSaturationFinish
import Erdos506.V1.TwelveGalleryTypeBFinish
import Erdos506.Audit.RestoredKappa
import Erdos506.Incidence.RealPlaneKellyMoserFiniteRangeFinish

/-!
# Independently assembled, unconditional n=12 lower bound

The proof below specializes the principle assembly from Rafał Wrona's
f647646e77e48c10cf7928d5203214b520537506 V1/Main.lean to the twelve-point
router. It introduces no finite-case hypotheses and no solver callbacks.
-/
namespace Erdos506.Audit
open Erdos506.Incidence Erdos506.V4 Erdos506.V1
universe u

theorem n12_circleCount_ge_fifty_one
    {alpha : Type u} [Fintype alpha] [DecidableEq alpha]
    (cfg : Configuration alpha) (hadm : Erdos506.V1.Admissible cfg)
    (hcard : Fintype.card alpha = 12) : 51 <= circleCount cfg := by
  let Mel : RealPlaneMelchiorPrinciple.{u} := realPlaneMelchiorPrinciple
  let EvenArr : RealPlaneEvenArrangementPrinciple.{u} := realPlaneEvenArrangementPrinciple
  let Kelly : RealPlaneKellyMoserPrinciple.{u} :=
    realPlaneKellyMoserPrincipleOfFiniteSizes Mel EvenArr
  let Direction : RealPlaneTwelveDirectionPrinciple.{u} :=
    realPlaneTwelveDirectionPrinciple Mel EvenArr Kelly realPlaneTwelveGramPrinciple
  let GalleryA : RealPlaneTwelveGalleryTypeAPrinciple.{u} :=
    realPlaneTwelveGalleryTypeAPrinciple
      FiniteProjectiveLineArrangement.realProjectiveArrangementGlobalInput
        Kelly realPlaneTwelveGramPrinciple
  let Gallery : RealPlaneTwelveGalleryPrinciple.{u} :=
    GalleryA.toGallery Mel EvenArr Kelly realPlaneTwelveGramPrinciple
  exact circleCount_ge_fifty_one_of_card_twelve
    Mel EvenArr Kelly realPlaneTwelveGramPrinciple
      realPlaneTwelveGridPrinciple Gallery Direction cfg hadm hcard

end Erdos506.Audit
