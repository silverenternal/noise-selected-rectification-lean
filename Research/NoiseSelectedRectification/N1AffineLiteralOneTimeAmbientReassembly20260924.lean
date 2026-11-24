import Research.NoiseSelectedRectification.N1AffineCrossIndexedOneTimeIntrinsicCharge20260924

/-!
# Affine literal one-time ambient reassembly

The affine cross-images form a globally disjoint, one-use partition of the
zero fibre.  This module records the matching ambient aggregation interface:
if a measurable disjoint family of physical cells is bounded term by term by
the weighted area of its *own* `(anchored, canonical)` cross-image, then its
whole nonnegative mass is controlled by the one intrinsic measure.

The theorem deliberately does not replace the cross-image term by the larger
canonical-child `sliceCharge`.  Such a replacement repeats one child once for
every anchored index and is exactly the multiplicity obstruction.  It also
does not assert that the currently constructed label-zero local square is a
global family or a cover.
-/

namespace VPSP.N1AffineLiteralOneTimeAmbientReassembly20260924

open MeasureTheory Set
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface VPSP.P2NSRSCanonicalSliceCharge
open VPSP.P2NSRSClosedGridTaylor VPSP.P2NSRSIntrinsicGqBudget
open VPSP.P2ActualTangentSliceArea
open VPSP.G1_2AffineContinuousJointRefinementInterface20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924
open VPSP.N1AffineCrossIndexedOneTimeIntrinsicCharge20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- Literal one-time reassembly on the ambient side.  Physical disjointness
counts each left-hand cell once, while the exact same `(i,k)` cross-image on
the right is charged once by the common intrinsic measure. -/
theorem lintegral_iUnion_affineCells_le_normalConstant_mul_intrinsicMeasure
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
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (cell : ℕ × ℕ → Set Plane)
    (hcell_measurable : ∀ p, MeasurableSet (cell p))
    (hcell_disjoint : Pairwise (Function.onFun Disjoint cell))
    (physicalWeight : Plane → ℝ≥0∞) (normalConstant : ℝ≥0∞)
    (hlocal : ∀ p,
      (∫⁻ x in cell p, physicalWeight x ∂volume) ≤
        normalConstant * (c p.1 * Measure.euclideanHausdorffMeasure 1
          (affineJointImage A hnonescape hne p))) :
    (∫⁻ x in ⋃ p, cell p, physicalWeight x ∂volume) ≤
      normalConstant *
        intrinsicMeasure q affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
          affineSheetNSRSSkeleton.zeroFibre := by
  rw [MeasureTheory.lintegral_iUnion hcell_measurable hcell_disjoint]
  calc
    (∑' p, ∫⁻ x in cell p, physicalWeight x ∂volume) ≤
        ∑' p, normalConstant *
          (c p.1 * Measure.euclideanHausdorffMeasure 1
            (affineJointImage A hnonescape hne p)) :=
      ENNReal.tsum_le_tsum hlocal
    _ = normalConstant * ∑' p,
          c p.1 * Measure.euclideanHausdorffMeasure 1
            (affineJointImage A hnonescape hne p) :=
      ENNReal.tsum_mul_left
    _ ≤ normalConstant *
        intrinsicMeasure q affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
          affineSheetNSRSSkeleton.zeroFibre := by
      exact mul_le_mul_right
        (tsum_affineJointImage_weightedArea_le_intrinsicMeasure_zeroFibre
          q A c hfloor hnonescape hne) normalConstant

/-- If both the uniform normal constant and the common intrinsic measure are
finite, the literal ambient union has finite mass.  No owner multiplicity is
assumed or inferred. -/
theorem lintegral_iUnion_affineCells_lt_top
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
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (cell : ℕ × ℕ → Set Plane)
    (hcell_measurable : ∀ p, MeasurableSet (cell p))
    (hcell_disjoint : Pairwise (Function.onFun Disjoint cell))
    (physicalWeight : Plane → ℝ≥0∞) (normalConstant : ℝ≥0∞)
    (hnormal_lt_top : normalConstant < ∞)
    (hintrinsic_lt_top :
      intrinsicMeasure q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
        affineSheetNSRSSkeleton.zeroFibre < ∞)
    (hlocal : ∀ p,
      (∫⁻ x in cell p, physicalWeight x ∂volume) ≤
        normalConstant * (c p.1 * Measure.euclideanHausdorffMeasure 1
          (affineJointImage A hnonescape hne p))) :
    (∫⁻ x in ⋃ p, cell p, physicalWeight x ∂volume) < ∞ := by
  exact lt_of_le_of_lt
    (lintegral_iUnion_affineCells_le_normalConstant_mul_intrinsicMeasure
      q A c hfloor hnonescape hne cell hcell_measurable hcell_disjoint
      physicalWeight normalConstant hlocal)
    (ENNReal.mul_lt_top hnormal_lt_top hintrinsic_lt_top)

end
end VPSP.N1AffineLiteralOneTimeAmbientReassembly20260924

#print axioms VPSP.N1AffineLiteralOneTimeAmbientReassembly20260924.lintegral_iUnion_affineCells_le_normalConstant_mul_intrinsicMeasure
#print axioms VPSP.N1AffineLiteralOneTimeAmbientReassembly20260924.lintegral_iUnion_affineCells_lt_top
