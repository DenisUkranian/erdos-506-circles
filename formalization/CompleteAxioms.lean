import Erdos506.CompleteSolution

/-!
# Public endpoint type and axiom audit

Each declaration is checked at its actual compiled type, then Lean reports
its transitive axiom dependencies. No custom result axiom is permitted.
The full geometric proof is Rafał Wrona's credited independent formalization;
`CompleteSolution` adds the explicit public point-set interface.

Run with the pinned project toolchain:
`lake env lean -DwarningAsError=true CompleteAxioms.lean`.
-/

#check Erdos506.Complete.selectedPoints_finite
#print axioms Erdos506.Complete.selectedPoints_finite

#check Erdos506.Complete.richSphere_radius_positive
#print axioms Erdos506.Complete.richSphere_radius_positive

#check Erdos506.Complete.richSpheres_finite
#print axioms Erdos506.Complete.richSpheres_finite

#check Erdos506.Complete.circles_eq_richSpheres
#print axioms Erdos506.Complete.circles_eq_richSpheres

#check Erdos506.Complete.circles_finite
#print axioms Erdos506.Complete.circles_finite

#check Erdos506.Complete.circleCount_eq_canonical
#print axioms Erdos506.Complete.circleCount_eq_canonical

#check Erdos506.Complete.cospherical_iff_contained_in_properCircle
#print axioms Erdos506.Complete.cospherical_iff_contained_in_properCircle

#check Erdos506.Complete.minimum_eq_v1Target
#print axioms Erdos506.Complete.minimum_eq_v1Target

#check Erdos506.Complete.exactMinimum_finset
#print axioms Erdos506.Complete.exactMinimum_finset

#check Erdos506.Complete.attainableCounts_eq_finset
#print axioms Erdos506.Complete.attainableCounts_eq_finset

#check Erdos506.Complete.exactMinimum
#print axioms Erdos506.Complete.exactMinimum

#check Erdos506.Complete.problem506
#print axioms Erdos506.Complete.problem506

#check Erdos506.Complete.universalLowerBound
#print axioms Erdos506.Complete.universalLowerBound

#check Erdos506.Complete.attainingConfiguration
#print axioms Erdos506.Complete.attainingConfiguration

#check Erdos506.Complete.uniformMinimum
#print axioms Erdos506.Complete.uniformMinimum

#check Erdos506.Complete.smallMinimumValues
#print axioms Erdos506.Complete.smallMinimumValues

#check Erdos506.Complete.exceptionEight
#print axioms Erdos506.Complete.exceptionEight

#check Erdos506.Complete.minimumTwelve
#print axioms Erdos506.Complete.minimumTwelve

#check Erdos506.Complete.minimumThirteen
#print axioms Erdos506.Complete.minimumThirteen

#check Erdos506.Complete.minimumFourteen
#print axioms Erdos506.Complete.minimumFourteen

