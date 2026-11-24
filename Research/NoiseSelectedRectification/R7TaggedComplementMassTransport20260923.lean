import Research.NoiseSelectedRectification.R7SelectedRootTaggedRestrictionTransport20260923
namespace VPSP.R7TaggedComplementMassTransport20260923
open MeasureTheory Set
open VPSP.R7SelectedRootTaggedRestrictionTransport20260923
open VPSP.R7SelectedRootTaggedHeadPreimage20260923
open VPSP.R7SelectedRootPhysicalHeadCandidate20260923
open VPSP.R7FullPosteriorCoordinateBridge20260923
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
noncomputable section

theorem normalizedFullTaggedTarget_taggedHead_compl_eq_physicalPosterior_head_compl
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    r7NormalizedFullTaggedTargetMeasure L beta
      (r7TaggedSelectedRootHead T n)ᶜ =
      scalarPhysicalPosteriorMeasure L beta
        (r7SelectedRootPhysicalHead T n)ᶜ := by
  rw [← map_r7PhysicalToTagged_posterior_eq_normalizedFullTaggedTarget L beta]
  rw [Measure.map_apply (measurable_r7PhysicalToTaggedMap L beta)
    (measurableSet_r7TaggedSelectedRootHead T n).compl]
  rw [Set.preimage_compl,
    preimage_r7TaggedSelectedRootHead_squareSignJoint_r7NormalSkew]
end
end VPSP.R7TaggedComplementMassTransport20260923
#print axioms VPSP.R7TaggedComplementMassTransport20260923.normalizedFullTaggedTarget_taggedHead_compl_eq_physicalPosterior_head_compl
