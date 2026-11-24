import Research.NoiseSelectedRectification.G1_2AffineCrossIndexedOneTimeImageReassembly20260924
import Research.NoiseSelectedRectification.N1AffineCrossIndexedSliceCharge20260924

/-!
# Affine cross-indexed one-time intrinsic charge

The globally disjoint actual cross-images permit the source-side floors to be
charged directly to one fixed intrinsic measure, rather than bounding each
term by the whole canonical child charge. -/

namespace VPSP.N1AffineCrossIndexedOneTimeIntrinsicCharge20260924

open MeasureTheory Set
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface VPSP.P2NSRSCanonicalSliceCharge
open VPSP.P2NSRSCanonicalSliceChargeAreaLowerBound20260921
open VPSP.P2NSRSClosedGridTaylor VPSP.P2NSRSIntrinsicGqBudget VPSP.P2ActualTangentSliceArea
open VPSP.G1_2AffineContinuousJointRefinementInterface20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

theorem affineJointImage_weightedArea_le_intrinsicMeasure
    (q : ℕ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (c : ℕ → ℝ≥0∞)
    (hfloor : ∀ i, ∀ z ∈ A.allocation.floorDomain i, c i ≤ ENNReal.ofReal
      (closedGridDerivedIntrinsicGqIntegrand q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 z))
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (i k : ℕ) :
    c i * Measure.euclideanHausdorffMeasure 1
      (affineJointImage A hnonescape hne (i, k)) ≤
      intrinsicMeasure q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
        (affineJointImage A hnonescape hne (i, k)) := by
  let B := affineJointImage A hnonescape hne (i, k)
  have hB : B =
      (actualZeroSlice affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (A.allocation.anchored.center i : Plane) ''
        A.allocation.anchored.tangentCell i) ∩ affineCanonicalChild hnonescape hne k := by
    exact affineJointCell_image_eq_anchoredImage_inter_canonicalChild A hnonescape hne i k
  have hmeas : MeasurableSet B :=
    measurableSet_affineJointImage A hnonescape hne i k
  have hsub : B ⊆ affineCanonicalChild hnonescape hne k := by
    intro z hz
    rw [hB] at hz
    exact hz.2
  let alpha := nearLevelCanonicalAllocationLabel affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k
  have hstratum : B ⊆ affineSheetNSRSSkeleton.stratum alpha := by
    intro z hz
    exact (hsub hz).2
  have hdensity : ∀ z ∈ B, c i ≤ ENNReal.ofReal
      (closedGridDerivedIntrinsicGqIntegrand q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 z) := by
    intro z hz
    apply hfloor i z
    apply A.allocation.slice_image_subset_floor i
    rw [hB] at hz
    exact hz.1
  rw [intrinsicMeasure, Measure.sum_apply _ hmeas]
  calc
    c i * Measure.euclideanHausdorffMeasure 1 B ≤
        closedGridIntrinsicGqStratumMeasure q affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 affineSheetStratumDim alpha B := by
      unfold closedGridIntrinsicGqStratumMeasure
      rw [withDensity_apply _ hmeas, Measure.restrict_restrict hmeas]
      rw [inter_eq_left.mpr hstratum]
      calc
        c i * Measure.euclideanHausdorffMeasure 1 B = ∫⁻ z in B, c i ∂
            Measure.euclideanHausdorffMeasure (affineSheetStratumDim alpha) := by
          rw [affineSheet_canonicalAllocationLabel_dimension
            affineSheetNSRSSkeleton_hasCleanStratumCompatibility
            affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne k]
          exact (setLIntegral_const B (c i)).symm
        _ ≤ ∫⁻ z in B, ENNReal.ofReal
            (closedGridDerivedIntrinsicGqIntegrand q affineSheetNSRSSkeleton
              affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 z) ∂
            Measure.euclideanHausdorffMeasure (affineSheetStratumDim alpha) := by
          apply setLIntegral_mono
            (measurable_closedGridIntrinsicGqBudgetIntegrand q affineSheetNSRSSkeleton
              affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1)
          exact hdensity
    _ ≤ ∑' alpha, closedGridIntrinsicGqStratumMeasure q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 affineSheetStratumDim alpha B :=
      ENNReal.le_tsum alpha

/-- The cross-indexed source floors have one finite global intrinsic charge:
the actual images are charged once to their own pieces of the common measure,
rather than once per canonical-child bound. -/
theorem tsum_affineJointImage_weightedArea_le_intrinsicMeasure_zeroFibre
    (q : ℕ)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (c : ℕ → ℝ≥0∞)
    (hfloor : ∀ i, ∀ z ∈ A.allocation.floorDomain i, c i ≤ ENNReal.ofReal
      (closedGridDerivedIntrinsicGqIntegrand q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 z))
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    (∑' p : ℕ × ℕ, c p.1 * Measure.euclideanHausdorffMeasure 1
      (affineJointImage A hnonescape hne p)) ≤
      intrinsicMeasure q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
        affineSheetNSRSSkeleton.zeroFibre := by
  calc
    (∑' p : ℕ × ℕ, c p.1 * Measure.euclideanHausdorffMeasure 1
        (affineJointImage A hnonescape hne p)) ≤
        ∑' p : ℕ × ℕ, intrinsicMeasure q affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
          (affineJointImage A hnonescape hne p) := by
      apply ENNReal.tsum_le_tsum
      intro p
      exact affineJointImage_weightedArea_le_intrinsicMeasure q A c hfloor
        hnonescape hne p.1 p.2
    _ = intrinsicMeasure q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
        affineSheetNSRSSkeleton.zeroFibre := by
      symm
      exact measure_zeroFibre_eq_tsum_affineJointImage A hnonescape hne
        (intrinsicMeasure q affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim)

end
end VPSP.N1AffineCrossIndexedOneTimeIntrinsicCharge20260924

#print axioms
  VPSP.N1AffineCrossIndexedOneTimeIntrinsicCharge20260924.affineJointImage_weightedArea_le_intrinsicMeasure
#print axioms
  VPSP.N1AffineCrossIndexedOneTimeIntrinsicCharge20260924.tsum_affineJointImage_weightedArea_le_intrinsicMeasure_zeroFibre
