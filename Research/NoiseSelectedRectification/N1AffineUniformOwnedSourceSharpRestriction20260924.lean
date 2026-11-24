import Research.NoiseSelectedRectification.N1AffineUniformActualPosteriorRestriction20260924
import Research.NoiseSelectedRectification.N1AffineRestrictionRenormalizationSharp20260924

/-!
# Sharp restriction error for the fixed normalized owned source

This module composes the exact fixed-union source identity with the sharp
restriction-and-renormalization theorem.  The error bound is the genuine
posterior mass of the fixed candidate complement, and the measurable event
given by that complement attains the bound exactly.
-/

namespace VPSP.N1AffineUniformOwnedSourceSharpRestriction20260924

open Filter MeasureTheory Set Topology
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetGaussianPrior20260923
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineUniformGlobalOwnedCOV20260924
open VPSP.N1AffineUniformActualPosteriorRestriction20260924
open VPSP.N1AffineFixedCandidatePosteriorComplement20260924
open VPSP.N1AffineFixedCandidateRestrictionError20260924
open VPSP.N1AffineRestrictionRenormalizationSharp20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- At one positive noise level, the normalized fixed owned-source law has
the sharp eventwise error certificate relative to the genuine posterior. -/
theorem affineUniformOwnedSource_eventError_sharp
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
    let law := residualPosteriorMeasure affineSheetNSRSSkeleton
      affineSheetStandardGaussianPrior epsilon
    let ownedSource := affineNormalizeMeasure
      (Measure.sum (affineUniformOwnedSourceMeasure A hnonescape hne
        affineSheet_standardGaussianPriorCompatibility epsilon))
    let U : Set Plane := affineUniformCandidateUnion
      (A := A) (hnonescape := hnonescape) (hne := hne)
    (∀ S : Set Plane, MeasurableSet S →
      |law.real S - ownedSource.real S| ≤ law.real Uᶜ) ∧
    MeasurableSet Uᶜ ∧
    |law.real Uᶜ - ownedSource.real Uᶜ| = law.real Uᶜ := by
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  dsimp only
  have H := actualResidualPosterior_fixedCandidate_eventError_sharp
    (A := A) (hnonescape := hnonescape) (hne := hne) hepsilon hcompl
  have hsource :=
    affineNormalize_sum_affineUniformOwnedSourceMeasure_eq_conditionedActualPosterior
      A hnonescape hne affineSheet_standardGaussianPriorCompatibility hepsilon
  dsimp only at H
  rw [← hsource] at H
  exact H

/-- The sharp owned-source certificate holds eventually as positive noise
tends to zero. -/
theorem eventually_affineUniformOwnedSource_eventError_sharp
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      let law := residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon
      let ownedSource := affineNormalizeMeasure
        (Measure.sum (affineUniformOwnedSourceMeasure A hnonescape hne
          affineSheet_standardGaussianPriorCompatibility epsilon))
      let U : Set Plane := affineUniformCandidateUnion
        (A := A) (hnonescape := hnonescape) (hne := hne)
      (∀ S : Set Plane, MeasurableSet S →
        |law.real S - ownedSource.real S| ≤ law.real Uᶜ) ∧
      MeasurableSet Uᶜ ∧
      |law.real Uᶜ - ownedSource.real Uᶜ| = law.real Uᶜ := by
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  have H := eventually_actualResidualPosterior_fixedCandidate_eventError_sharp
    (A := A) (hnonescape := hnonescape) (hne := hne)
  filter_upwards [H, self_mem_nhdsWithin] with epsilon hsharp hepsilon
  have hsource :=
    affineNormalize_sum_affineUniformOwnedSourceMeasure_eq_conditionedActualPosterior
      A hnonescape hne affineSheet_standardGaussianPriorCompatibility hepsilon
  dsimp only at hsharp ⊢
  rw [← hsource] at hsharp
  exact hsharp

/-- Consequently the eventwise error of the normalized fixed owned source
against the genuine posterior tends to zero for every measurable event. -/
theorem tendsto_affineUniformOwnedSource_eventError_zero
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
          (Measure.sum (affineUniformOwnedSourceMeasure A hnonescape hne
            affineSheet_standardGaussianPriorCompatibility epsilon))).real S|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  have H :=
    tendsto_actualResidualPosterior_fixedCandidate_restriction_eventError_zero
      (A := A) (hnonescape := hnonescape) (hne := hne) hS
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  have hsource :=
    affineNormalize_sum_affineUniformOwnedSourceMeasure_eq_conditionedActualPosterior
      A hnonescape hne affineSheet_standardGaussianPriorCompatibility hepsilon
  rw [← hsource]

end
end VPSP.N1AffineUniformOwnedSourceSharpRestriction20260924

#print axioms VPSP.N1AffineUniformOwnedSourceSharpRestriction20260924.affineUniformOwnedSource_eventError_sharp
#print axioms VPSP.N1AffineUniformOwnedSourceSharpRestriction20260924.eventually_affineUniformOwnedSource_eventError_sharp
#print axioms VPSP.N1AffineUniformOwnedSourceSharpRestriction20260924.tendsto_affineUniformOwnedSource_eventError_zero
