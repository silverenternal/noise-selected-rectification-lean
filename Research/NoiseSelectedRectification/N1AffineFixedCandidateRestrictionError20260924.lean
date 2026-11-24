import Research.NoiseSelectedRectification.N1AffineFixedCandidatePosteriorComplement20260924
import Research.NoiseSelectedRectification.N1AffinePosteriorCandidateRestrictionError20260924

/-!
# Eventwise error of restricting to the fixed affine candidate union

This file applies the registered constant-one conditioning error to the
epsilon-independent `affineUniformCandidateUnion`.  For every measurable
event, the difference between the genuine posterior probability and the
restriction-renormalized probability tends to zero with the same omitted
complement mass.
-/

namespace VPSP.N1AffineFixedCandidateRestrictionError20260924

open Filter MeasureTheory Set Topology
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetGaussianPrior20260923
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineUniformGlobalOwnedCOV20260924
open VPSP.N1AffinePosteriorCandidateRestrictionError20260924
open VPSP.N1AffineFixedCandidatePosteriorComplement20260924
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- Once the fixed-union complement has mass below one, the same fixed union
has positive genuine-posterior mass. -/
theorem actualResidualPosterior_fixedCandidate_pos_of_compl_lt_one
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hcompl : (residualPosteriorMeasure affineSheetNSRSSkeleton
      affineSheetStandardGaussianPrior epsilon).real
        (affineUniformCandidateUnion
          (A := A) (hnonescape := hnonescape) (hne := hne))ᶜ < 1) :
    0 < (residualPosteriorMeasure affineSheetNSRSSkeleton
      affineSheetStandardGaussianPrior epsilon).real
        (affineUniformCandidateUnion
          (A := A) (hnonescape := hnonescape) (hne := hne)) := by
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  let law := residualPosteriorMeasure affineSheetNSRSSkeleton
    affineSheetStandardGaussianPrior epsilon
  let U := affineUniformCandidateUnion
    (A := A) (hnonescape := hnonescape) (hne := hne)
  letI : IsProbabilityMeasure law :=
    residualPosteriorMeasure_isProbability affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetStandardGaussianPrior hepsilon
  have hsum : law.real U + law.real Uᶜ = 1 :=
    probReal_add_probReal_compl
      (isOpen_affineUniformCandidateUnion
        (A := A) (hnonescape := hnonescape) (hne := hne)).measurableSet
  have hnonneg : 0 ≤ law.real U := measureReal_nonneg
  dsimp only [law, U] at hsum hnonneg ⊢
  linarith

/-- For every measurable event, the genuine posterior and its restriction
and renormalization on the same fixed candidate union differ by a quantity
tending to zero as positive noise vanishes. -/
theorem tendsto_actualResidualPosterior_fixedCandidate_restriction_eventError_zero
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {S : Set Plane} (hS : MeasurableSet S) :
    Tendsto (fun epsilon : ℝ =>
      |(residualPosteriorMeasure affineSheetNSRSSkeleton
          affineSheetStandardGaussianPrior epsilon).real S -
        (affineNormalizeMeasure
          ((residualPosteriorMeasure affineSheetNSRSSkeleton
            affineSheetStandardGaussianPrior epsilon).restrict
            (affineUniformCandidateUnion
              (A := A) (hnonescape := hnonescape) (hne := hne)))).real S|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  let U : Set Plane := affineUniformCandidateUnion
    (A := A) (hnonescape := hnonescape) (hne := hne)
  have hU : MeasurableSet U :=
    (isOpen_affineUniformCandidateUnion
      (A := A) (hnonescape := hnonescape) (hne := hne)).measurableSet
  have hcompl :=
    tendsto_actualResidualPosterior_fixedCandidate_compl_toReal_zero
      (A := A) (hnonescape := hnonescape) (hne := hne)
  have hcompl_lt_one : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon).real Uᶜ < 1 := by
    exact (tendsto_order.1 hcompl).2 1 zero_lt_one
  apply squeeze_zero'
    (Eventually.of_forall fun _ => abs_nonneg _) ?_ (by simpa [U] using hcompl)
  filter_upwards [hcompl_lt_one, self_mem_nhdsWithin] with epsilon hlt hepsilon
  let law := residualPosteriorMeasure affineSheetNSRSSkeleton
    affineSheetStandardGaussianPrior epsilon
  letI : IsProbabilityMeasure law :=
    residualPosteriorMeasure_isProbability affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetStandardGaussianPrior hepsilon
  have hpos : 0 < law.real U := by
    exact actualResidualPosterior_fixedCandidate_pos_of_compl_lt_one
      (A := A) (hnonescape := hnonescape) (hne := hne) hepsilon hlt
  exact abs_measureReal_sub_affineNormalize_restrict_le_compl
    law hU hS hpos

end
end VPSP.N1AffineFixedCandidateRestrictionError20260924

#print axioms VPSP.N1AffineFixedCandidateRestrictionError20260924.actualResidualPosterior_fixedCandidate_pos_of_compl_lt_one
#print axioms VPSP.N1AffineFixedCandidateRestrictionError20260924.tendsto_actualResidualPosterior_fixedCandidate_restriction_eventError_zero
