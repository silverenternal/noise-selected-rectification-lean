import Research.NoiseSelectedRectification.N1AffineFixedCandidateRestrictionError20260924
import Research.NoiseSelectedRectification.N1AffineUniformActualPosteriorRestriction20260924

/-!
# Convergence of the normalized fixed owned-source law

The normalized sum of the fixed owned source components is the actual
posterior conditioned on the same fixed candidate union.  Hence its eventwise
error from the genuine posterior tends to zero.  Separately, the registered
global COV package identifies its exact pushforward with the normalized
owned target law.  The latter lives in the common target space, so no event
from the ambient plane is compared directly with a target-space event.
-/

namespace VPSP.N1AffineUniformOwnedPosteriorConvergence20260924

open Filter MeasureTheory Set Topology
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetGaussianPrior20260923
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineAllChildOwnedRestrictionCOV20260924
open VPSP.N1AffineCountablePiecewiseMapCOVAssembly20260924
open VPSP.N1AffineUniformGlobalOwnedCOV20260924
open VPSP.N1AffineUniformActualPosteriorRestriction20260924
open VPSP.N1AffineFixedCandidateRestrictionError20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The normalized fixed owned-source sum, named independently of its target
pushforward.  It is a measure on the ambient affine plane. -/
def affineUniformNormalizedOwnedSource
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) : Measure Plane :=
  affineNormalizeMeasure
    (Measure.sum (affineUniformOwnedSourceMeasure
      A hnonescape hne prior epsilon))

/-- The normalized fixed owned-target sum.  Its space is the common tagged
target of the fixed COV data, rather than the ambient plane. -/
def affineUniformNormalizedOwnedTarget
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) : Measure
      (AffineAllChildOwnedCommonTarget
        (affineUniformTotalCOVData A hnonescape hne)) :=
  affineNormalizeMeasure
    (Measure.sum (affineAllChildOwnedCommonLiveMeasure
      (affineUniformTotalCOVData A hnonescape hne) prior epsilon
      (affineUniformOwnedCell (A := A) (hnonescape := hnonescape) (hne := hne))))

/-- The fixed global piecewise COV map, with its measurable off-union
fallback kept explicit. -/
def affineUniformOwnedPiecewiseMap
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (fallback : Plane → AffineAllChildOwnedCommonTarget
      (affineUniformTotalCOVData A hnonescape hne)) :
    Plane → AffineAllChildOwnedCommonTarget
      (affineUniformTotalCOVData A hnonescape hne) :=
  countablePiecewiseMap
    (affineUniformOwnedCell (A := A) (hnonescape := hnonescape) (hne := hne))
    (affineAllChildOwnedCommonLocalMap
      (affineUniformTotalCOVData A hnonescape hne)) fallback

/-- On every measurable ambient event, the actual posterior and the
normalized fixed owned-source sum have vanishing absolute probability
difference. -/
theorem tendsto_actualResidualPosterior_sub_affineUniformNormalizedOwnedSource_zero
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {S : Set Plane} (hS : MeasurableSet S) :
    Tendsto (fun epsilon : ℝ =>
      |(residualPosteriorMeasure affineSheetNSRSSkeleton
          affineSheetStandardGaussianPrior epsilon).real S -
        (affineUniformNormalizedOwnedSource A hnonescape hne
          affineSheet_standardGaussianPriorCompatibility epsilon).real S|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  have hconditioned :=
    tendsto_actualResidualPosterior_fixedCandidate_restriction_eventError_zero
      (A := A) (hnonescape := hnonescape) (hne := hne) hS
  apply hconditioned.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  rw [affineUniformNormalizedOwnedSource,
    affineNormalize_sum_affineUniformOwnedSourceMeasure_eq_conditionedActualPosterior
      A hnonescape hne affineSheet_standardGaussianPriorCompatibility hepsilon]

/-- The normalized fixed owned target is exactly the pushforward of the
preceding convergent source law.  This is a measure equality across the
declared piecewise map; it makes no cross-space event comparison. -/
theorem map_affineUniformNormalizedOwnedSource_eq_target
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (fallback : Plane → AffineAllChildOwnedCommonTarget
      (affineUniformTotalCOVData A hnonescape hne))
    (hfallback : Measurable fallback) :
    Measure.map (affineUniformOwnedPiecewiseMap A hnonescape hne fallback)
        (affineUniformNormalizedOwnedSource A hnonescape hne prior epsilon) =
      affineUniformNormalizedOwnedTarget A hnonescape hne prior epsilon := by
  exact (affineUniform_normalizedGlobalPackage
    A hnonescape hne prior hepsilon fallback hfallback).normalized_map_eq

/-- Equivalently, the target is the exact pushforward of the genuine actual
posterior conditioned on the fixed candidate union.  Together with the first
theorem, this identifies the target as the pushforward of an ambient source
which approximates the full posterior eventwise. -/
theorem map_conditionedActualPosterior_eq_affineUniformNormalizedOwnedTarget
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (fallback : Plane → AffineAllChildOwnedCommonTarget
      (affineUniformTotalCOVData A hnonescape hne))
    (hfallback : Measurable fallback) :
    Measure.map (affineUniformOwnedPiecewiseMap A hnonescape hne fallback)
        (affineNormalizeMeasure
          ((residualPosteriorMeasure affineSheetNSRSSkeleton
            affineSheetStandardGaussianPrior epsilon).restrict
            (affineUniformCandidateUnion
              (A := A) (hnonescape := hnonescape) (hne := hne)))) =
      affineUniformNormalizedOwnedTarget A hnonescape hne
        affineSheet_standardGaussianPriorCompatibility epsilon := by
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  rw [← affineNormalize_sum_affineUniformOwnedSourceMeasure_eq_conditionedActualPosterior
    A hnonescape hne affineSheet_standardGaussianPriorCompatibility hepsilon]
  exact map_affineUniformNormalizedOwnedSource_eq_target
    A hnonescape hne affineSheet_standardGaussianPriorCompatibility
      hepsilon fallback hfallback

end
end VPSP.N1AffineUniformOwnedPosteriorConvergence20260924

#print axioms VPSP.N1AffineUniformOwnedPosteriorConvergence20260924.tendsto_actualResidualPosterior_sub_affineUniformNormalizedOwnedSource_zero
#print axioms VPSP.N1AffineUniformOwnedPosteriorConvergence20260924.map_affineUniformNormalizedOwnedSource_eq_target
#print axioms VPSP.N1AffineUniformOwnedPosteriorConvergence20260924.map_conditionedActualPosterior_eq_affineUniformNormalizedOwnedTarget
