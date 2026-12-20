import ExactRange
import SharpExample
import Excess

/-! Inspect the public results together with all their axioms. -/

#print Thresholds.Admissible
#print Thresholds.maxCard
#print Thresholds.Free
#print Thresholds.C
#print Thresholds.Q
#print Thresholds.closedForm
#check Thresholds.closed_form
#check Thresholds.threshold_identity
#check Thresholds.split_free
#check Thresholds.outside_bound
#check Thresholds.sharp_example
#print axioms Thresholds.closed_form
#print axioms Thresholds.threshold_identity
#print axioms Thresholds.split_free
#print axioms Thresholds.outside_bound
#print axioms Thresholds.sharp_example

#print Thresholds.best
#print Thresholds.Profile.Smooth
#print Thresholds.Profile.Dense
#print Thresholds.Profile.vertices
#print Thresholds.Profile.oddVertices
#print Thresholds.Profile.denseVertices
#check Thresholds.Profile.first_range
#check Thresholds.Profile.excess_bound
#check Thresholds.Profile.lemma_four
#check Thresholds.Profile.sharp
#print axioms Thresholds.Profile.first_range
#print axioms Thresholds.Profile.excess_bound
#print axioms Thresholds.Profile.lemma_four
#print axioms Thresholds.Profile.sharp
