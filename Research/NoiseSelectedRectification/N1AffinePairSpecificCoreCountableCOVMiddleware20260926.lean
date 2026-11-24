import Research.NoiseSelectedRectification.N1AffineCountableC1LiveCoreTubeCover20260924
import Research.NoiseSelectedRectification.N1AffineC1LiveFullPhysicalNumeratorBridge20260924

/-!
# Explicit countable COV middleware for a pair-specific core

The refined core-tube construction already supplies a countable family of
literal pair cells with exact child-independent COV.  This file exposes that
fact as a small consumer-facing certificate.  It deliberately does not claim
that the core itself is one COV cell or that hereditary local COV follows for
arbitrary measurable subsets of the core.
-/

namespace VPSP.N1AffinePairSpecificCoreCountableCOVMiddleware20260926

open Set MeasureTheory
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
open VPSP.N1AffineSetwiseRelativeInteriorCoreCoverObstruction20260924
open VPSP.N1AffinePairC1ExactLiveCOVClosure20260924
open VPSP.N1AffineCountableCorePhysicalTubeCover20260924
open VPSP.N1AffineC1LiveFullPhysicalNumeratorBridge20260924
open VPSP.N1AffineC1LiveTripleOwnedGlobalInstantiation20260924
open VPSP.N1AffineAllChildLiveMeasureCOV20260924
open VPSP.N1AffineCountableC1LiveCoreTubeCover20260924
open VPSP.P2NSRSGaussianPriorCompatibility

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

theorem exists_affinePair_core_countable_allChildCOV_certificate
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ} {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hp : (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p).Nonempty) :
    ∃ tube : ℕ → AffinePairAlignedNormalTubeCell A hnonescape hne p 0,
      (∀ n, ((tube n).relativeCentre.center : Plane) ∈
        affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) ∧
      affineAnchoredCanonicalCoreCrossImage A hnonescape hne p ⊆
        ⋃ n, affinePairAlignedNormalTubeCell (tube n) ∧
      (∀ n, HasAffineAllChildMeasurableSubsetCOV
        (affinePairAlignedNormalTubeCellToCOVData (tube n)) prior epsilon) := by
  let C := affinePairCountableExactLiveTubeCover p prior hepsilon hp
  refine ⟨C.tube, C.centre_mem_coreCrossImage, C.cover, C.exact_live_COV⟩

/-!
The countable producer gives the inclusion `core ⊆ ⋃ n, tube n`.  The reverse
inclusion is a genuinely geometric caller premise: a tube is built around a
core point, but the present construction does not prove that its whole square
stays in the relative-interior core.  The following small lemma records the
exact interface needed when that premise is supplied, without silently
upgrading the middleware to a core theorem.
-/

theorem coreCrossImage_eq_iUnion_of_tube_subset
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ}
    (tube : ℕ → AffinePairAlignedNormalTubeCell A hnonescape hne p 0)
    (hcover : affineAnchoredCanonicalCoreCrossImage A hnonescape hne p ⊆
      ⋃ n, affinePairAlignedNormalTubeCell (tube n))
    (htube : ∀ n, affinePairAlignedNormalTubeCell (tube n) ⊆
      affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) :
    affineAnchoredCanonicalCoreCrossImage A hnonescape hne p =
      ⋃ n, affinePairAlignedNormalTubeCell (tube n) := by
  apply Set.Subset.antisymm hcover
  exact Set.iUnion_subset htube

theorem iUnion_coreCrossImage_subset_iUnion_affineC1LiveOwnedCell
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (⋃ p, affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) ⊆
      ⋃ i : ℕ × ℕ, affineC1LiveCoreTubeOwnedCell
        (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon i := by
  rw [iUnion_affineC1LiveOwnedCell_eq_candidateUnion
    (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon]
  exact iUnion_coreCrossImage_subset_affineC1LivePhysicalCandidateUnion
    (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon

theorem affinePairSpecificCore_ownedCell_cover_package
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∀ i : ℕ × ℕ, MeasurableSet (affineC1LiveCoreTubeOwnedCell
      (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon i)) ∧
    Pairwise (Function.onFun Disjoint (affineC1LiveCoreTubeOwnedCell
      (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon)) ∧
    ((⋃ p, affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) ⊆
      ⋃ i : ℕ × ℕ, affineC1LiveCoreTubeOwnedCell
        (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact measurableSet_affineC1LiveCoreTubeOwnedCell
      (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon i
  · exact pairwiseDisjoint_affineC1LiveCoreTubeOwnedCell
      (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon
  · exact iUnion_coreCrossImage_subset_iUnion_affineC1LiveOwnedCell
      (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon

end
end VPSP.N1AffinePairSpecificCoreCountableCOVMiddleware20260926

#print axioms VPSP.N1AffinePairSpecificCoreCountableCOVMiddleware20260926.exists_affinePair_core_countable_allChildCOV_certificate
#print axioms VPSP.N1AffinePairSpecificCoreCountableCOVMiddleware20260926.coreCrossImage_eq_iUnion_of_tube_subset
#print axioms VPSP.N1AffinePairSpecificCoreCountableCOVMiddleware20260926.iUnion_coreCrossImage_subset_iUnion_affineC1LiveOwnedCell
#print axioms VPSP.N1AffinePairSpecificCoreCountableCOVMiddleware20260926.affinePairSpecificCore_ownedCell_cover_package
