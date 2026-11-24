import Research.NoiseSelectedRectification.N1AffineAEOwnedCoverAssembly20260924
import Research.NoiseSelectedRectification.N1AffineCanonicalBoundaryHausdorffNull20260924

/-!
# Measurability of pair-specific relative-interior core candidates

The candidate-measurability premise in the pair-specific affine producer is
not an additional geometric obstruction.  It follows from the literal open
canonical source, finite previous-source union, closedness of the previous
closure, the measurable affine zero fibre, and the stored measurable
anchored slice image.  This file removes only that premise; it does not
manufacture local COV or an exact global cover.
-/

namespace VPSP.N1AffinePairSpecificCoreMeasurability20260926

open Filter Set Topology MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
open VPSP.N1AffineCanonicalBoundaryHausdorffNull20260924
open VPSP.N1AffineAEOwnedCoverAssembly20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

theorem measurableSet_affineCanonicalPreviousSources
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (k : ℕ) :
    MeasurableSet (affineCanonicalPreviousSources hnonescape hne k) := by
  apply MeasurableSet.iUnion
  intro j
  apply MeasurableSet.iUnion
  intro _hj
  exact (isOpen_nearLevelCanonicalSource affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape
    (nearLevelCanonicalAllocationCenters affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne j)).measurableSet

theorem measurableSet_affineCanonicalRelativeInteriorCore
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (k : ℕ) :
    MeasurableSet (affineCanonicalRelativeInteriorCore hnonescape hne k) := by
  apply MeasurableSet.inter
  · apply MeasurableSet.diff
    · exact (isOpen_nearLevelCanonicalSource affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape
        (nearLevelCanonicalAllocationCenters affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k)).measurableSet
    · exact isClosed_closure.measurableSet
  · rw [affineSheetNSRSSkeleton_zeroFibre]
    exact measurable_affineSheetPlaneStratum ()

theorem measurableSet_affineAnchoredSliceImage
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (i : ℕ) : MeasurableSet (affineAnchoredSliceImage A i) := by
  rw [affineAnchoredSliceImage, A.allocation.anchored.slice_image_eq i]
  have hzero : MeasurableSet affineSheetNSRSSkeleton.zeroFibre := by
    rw [affineSheetNSRSSkeleton_zeroFibre]
    exact measurable_affineSheetPlaneStratum ()
  exact (A.allocation.anchored.ambient_measurable i).inter hzero

theorem measurableSet_affineAnchoredCanonicalCoreCrossImage
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (p : ℕ × ℕ) :
    MeasurableSet (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) := by
  exact measurableSet_affineAnchoredSliceImage A p.1 |>.inter
    (measurableSet_affineCanonicalRelativeInteriorCore hnonescape hne p.2)

theorem affineAnchoredCanonicalCoreCrossImage_eq_empty_of_no_relativeInterior
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} (p : ℕ × ℕ)
    (hinactive : ¬ Nonempty (AffinePairRelativeInteriorCentre A hnonescape hne p)) :
    affineAnchoredCanonicalCoreCrossImage A hnonescape hne p = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact hinactive
    (nonempty_relativeInteriorCentre_of_mem_coreCrossImage hx)

/-- The a.e.-candidate adapter with measurability discharged internally.
The remaining inputs are exactly the local-COV payload and boundary-null
source-measure premise. -/
def affineCoreCrossImageAECandidateCover_of_boundary_null
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (μ : Measure Plane)
    (LocalCOV : (ℕ × ℕ) → Set Plane → Prop)
    (hboundary : ∀ k,
      μ (affineCanonicalBoundaryRemainder hnonescape hne k) = 0)
    (hcandidate_localCOV : ∀ p, LocalCOV p
      (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p))
    (hlocalCOV_of_measurable_subset : ∀ p (S : Set Plane),
      MeasurableSet S →
      S ⊆ affineAnchoredCanonicalCoreCrossImage A hnonescape hne p →
      LocalCOV p (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) →
      LocalCOV p S) :
    PairIndexedC1AECandidateCover Plane μ
      affineSheetNSRSSkeleton.zeroFibre LocalCOV :=
  affineCoreCrossImageAECandidateCover A hnonescape hne μ LocalCOV hboundary
    (measurableSet_affineAnchoredCanonicalCoreCrossImage A hnonescape hne)
    hcandidate_localCOV hlocalCOV_of_measurable_subset

def affineCoreCrossImageH1AECandidateCover
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (LocalCOV : (ℕ × ℕ) → Set Plane → Prop)
    (hcandidate_localCOV : ∀ p, LocalCOV p
      (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p))
    (hlocalCOV_of_measurable_subset : ∀ p (S : Set Plane),
      MeasurableSet S →
      S ⊆ affineAnchoredCanonicalCoreCrossImage A hnonescape hne p →
      LocalCOV p (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) →
      LocalCOV p S) :
    PairIndexedC1AECandidateCover Plane
      (Measure.euclideanHausdorffMeasure 1)
      affineSheetNSRSSkeleton.zeroFibre LocalCOV :=
  affineCoreCrossImageAECandidateCover_of_boundary_null A hnonescape hne
    (Measure.euclideanHausdorffMeasure 1) LocalCOV
    (fun k => euclideanHausdorffMeasure_one_affineCanonicalBoundaryRemainder
      hnonescape hne k)
    hcandidate_localCOV hlocalCOV_of_measurable_subset

end
end VPSP.N1AffinePairSpecificCoreMeasurability20260926

#print axioms VPSP.N1AffinePairSpecificCoreMeasurability20260926.measurableSet_affineCanonicalPreviousSources
#print axioms VPSP.N1AffinePairSpecificCoreMeasurability20260926.measurableSet_affineCanonicalRelativeInteriorCore
#print axioms VPSP.N1AffinePairSpecificCoreMeasurability20260926.measurableSet_affineAnchoredCanonicalCoreCrossImage
#print axioms VPSP.N1AffinePairSpecificCoreMeasurability20260926.affineAnchoredCanonicalCoreCrossImage_eq_empty_of_no_relativeInterior
#print axioms VPSP.N1AffinePairSpecificCoreMeasurability20260926.affineCoreCrossImageAECandidateCover_of_boundary_null
#print axioms VPSP.N1AffinePairSpecificCoreMeasurability20260926.affineCoreCrossImageH1AECandidateCover
