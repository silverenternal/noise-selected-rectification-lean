import Research.NoiseSelectedRectification.G1_2AffineSheetContinuousFloorAllocation20260924
import Research.NoiseSelectedRectification.G2_2AffineSheetCanonicalNonescapeBridge20260923
import Research.NoiseSelectedRectification.N1AffineCrossIndexedSliceCharge20260924
import Research.NoiseSelectedRectification.N1AffineBudgetFiniteChargeComposition20260924

/-!
# Derived affine physical allocation to intrinsic charge

This middleware removes the caller-supplied affine allocation, density floor,
and nonempty-fibre witnesses from the existing charge consumers.  A uniform
reciprocal-grid certificate is retained because it is the exact unresolved
input to canonical near-level nonescape.
-/

namespace VPSP.N1AffineDerivedPhysicalChargeMiddleware20260924

open MeasureTheory Set
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSCanonicalPhysicalRegion VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalSliceCharge VPSP.P2NSRSClosedGridTaylor
open VPSP.P2ActualTangentSliceArea
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineContinuousJointRefinementInterface20260924
open VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924
open VPSP.G1_2AffineSheetAnchoredAllocation20260923
open VPSP.G1_2AffineSheetContinuousFloorAllocation20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924
open VPSP.G2_2AffineSheetCanonicalNonescapeBridge20260923
open VPSP.N1AffineCrossIndexedSliceCharge20260924
open VPSP.N1AffineClosedGridGqBudget20260924
open VPSP.N1AffineBudgetFiniteChargeComposition20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- From one uniform selected-chart certificate, all remaining allocation and
charge data are produced by the literal affine constructors.  In particular,
`A`, `c`, the floor inequality, nonescape, and nonempty-fibre witness are not
premises of the conclusion. -/
theorem exists_derived_affinePhysicalAllocation_sameChild_charge
    (q grid : ℕ)
    (hgrid : ∀ x : affineSheetPlaneStratum (),
      IsReciprocalGridCanonicalOwnedCOVCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility () x grid) :
    ∃ (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
      (c : ℕ → ℝ≥0∞)
      (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership),
      (∀ i, 0 < c i) ∧
      (∀ i, ∀ z ∈ A.allocation.floorDomain i, c i ≤ ENNReal.ofReal
        (closedGridDerivedIntrinsicGqIntegrand q affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 z)) ∧
      (∀ i k,
        c i * Measure.euclideanHausdorffMeasure 1
          (affineJointImage A hnonescape affineSheet_zeroFibre_nonempty (i, k)) ≤
        sliceCharge q affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape
          affineSheet_zeroFibre_nonempty affineSheetStratumDim k) ∧
      Summable (fun k =>
        (sliceCharge q affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape
          affineSheet_zeroFibre_nonempty affineSheetStratumDim k).toNNReal) ∧
      (∑' p : ℕ × ℕ, c p.1 * Measure.euclideanHausdorffMeasure 1
        (affineJointImage A hnonescape affineSheet_zeroFibre_nonempty p)) < ∞ := by
  obtain ⟨_n, A, c, hcpos, _hopen, hfloor, _harea⟩ :=
    exists_affineSheet_continuousFloorRefinedAnchoredSliceAllocation q
  let hnonescape := affineSheet_hasCanonicalNearLevelNonescape_of_uniform_grid grid hgrid
  refine ⟨A, c, hnonescape, hcpos, hfloor, ?_, ?_, ?_⟩
  · intro i k
    exact affineJointCell_area_le_sameCanonical_sliceCharge q A c hfloor hnonescape
      affineSheet_zeroFibre_nonempty i k
  · exact summable_sliceCharge_toNNReal q affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape
      affineSheet_zeroFibre_nonempty affineSheetStratumDim
      (affineSheet_hasClosedGridIntrinsicGqBudget q)
  · exact tsum_affineJointImage_weightedArea_lt_top_of_affine_closedGridBudget
      q A c hfloor hnonescape affineSheet_zeroFibre_nonempty

end
end VPSP.N1AffineDerivedPhysicalChargeMiddleware20260924

#print axioms
  VPSP.N1AffineDerivedPhysicalChargeMiddleware20260924.exists_derived_affinePhysicalAllocation_sameChild_charge
