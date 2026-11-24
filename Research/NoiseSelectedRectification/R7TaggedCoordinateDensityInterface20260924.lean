import Research.NoiseSelectedRectification.R7PhysicalTaggedDensityL1Agreement20260924
import Research.NoiseSelectedRectification.R7SelectedRootTaggedCandidateDensity20260923
import Research.NoiseSelectedRectification.R7SelectedRootConditionalCandidateTV20260923

/-!
# R7 physical / tagged-coordinate common-reference density interface

The literal physical posterior and its separately normalized selected-head
candidate have exact pushforwards to the same tagged square/sign/normal
coordinate reference.  For a positive head, their project half-real-`L¹`
discrepancies agree exactly.  This is a statement about the named tagged
coordinate `(x², sign x, normal)` and its pushed-forward reference.  It does
not concern the manuscript's later marginal escape coordinate
`(sign x, log (1 + x²) / A)`, nor does it turn `physicalDensityTV` into a
Mathlib signed-measure or supremum-over-events total variation.
-/

namespace VPSP.R7TaggedCoordinateDensityInterface20260924

open MeasureTheory Set ProbabilityTheory
open VPSP.R7PhysicalPosteriorCoordinateTVBridge20260923
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7SelectedRootPhysicalHeadCandidate20260923
open VPSP.R7SelectedRootConditionalCandidateTV20260923
open VPSP.R7SelectedRootTaggedCandidateDensity20260923
open VPSP.R7SelectedRootTaggedRestrictionTransport20260923
open VPSP.R7SelectedRootCommonReferenceDensity20260923
open VPSP.R7TaggedTargetCommonReference20260923
open VPSP.R7PhysicalTaggedDensityL1Agreement20260924
noncomputable section

/-- The two literal physical laws push to `withDensity` laws on one and the
same tagged square/sign/normal reference. -/
theorem physical_posterior_and_candidate_tagged_common_reference
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hmass : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    Measure.map (r7PhysicalToTaggedMap L beta)
        (scalarPhysicalPosteriorMeasure L beta) =
      r7TaggedTargetReference.withDensity (D L beta) ∧
    Measure.map (r7PhysicalToTaggedMap L beta)
        (r7SelectedRootPhysicalCandidateMeasure L beta T n) =
      r7TaggedTargetReference.withDensity (Q L beta T n) := by
  constructor
  · rw [map_r7PhysicalToTagged_posterior_eq_normalizedFullTaggedTarget]
    exact full L beta
  · exact cand L beta T n hmass

/-- On the actual named tagged coordinate, half the real-density `L¹`
discrepancy is exactly the literal physical common-reference discrepancy.
The proof is through the common omitted posterior mass already certified on
both spaces; it asserts no reverse pullback formula. -/
theorem physicalDensityTV_tagged_coordinate_eq_physical
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hmass : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    physicalDensityTV r7TaggedTargetReference
      (fun a => (D L beta a).toReal) (fun a => (Q L beta T n a).toReal) =
    physicalDensityTV scalarPhysicalReferenceMeasure
      (scalarPhysicalPosteriorDensity L beta)
      (r7SelectedRootPhysicalCandidateDensity L beta T n) := by
  exact (physicalDensityTV_physical_eq_tagged_natural L beta T n hmass).symm

end
end VPSP.R7TaggedCoordinateDensityInterface20260924

#print axioms VPSP.R7TaggedCoordinateDensityInterface20260924.physical_posterior_and_candidate_tagged_common_reference
#print axioms VPSP.R7TaggedCoordinateDensityInterface20260924.physicalDensityTV_tagged_coordinate_eq_physical
