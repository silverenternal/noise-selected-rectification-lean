import Research.NoiseSelectedRectification.N1AffineCrossIndexedOneTimeFiniteCharge20260924

/-!
# Affine intrinsic zero-fibre finiteness from the literal global budget

This is only the exact budget-to-measure middleware.  It does not prove the
closed-grid intrinsic budget for the noncompact affine sheet; it records that
such a budget, when supplied for the same skeleton and stratum dimension,
implies finiteness of the literal zero-fibre intrinsic measure used by the
cross-indexed accounting consumer.
-/

namespace VPSP.N1AffineIntrinsicMeasureFinitenessFromBudget20260924

open MeasureTheory Set
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSIntrinsicGqBudget VPSP.P2NSRSCanonicalSliceCharge
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924

noncomputable section

/-- The literal global closed-grid `G_q` budget bounds the same literal
zero-fibre intrinsic measure.  The premise remains explicit because the
present affine calibration has not yet evaluated its canonical closed-grid
Taylor/Cramer integrand on the noncompact horizontal sheet. -/
theorem intrinsicMeasure_zeroFibre_lt_top_of_affine_closedGridBudget
    (q : ℕ)
    (hbudget : HasClosedGridIntrinsicGqBudget q affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 affineSheetStratumDim) :
    intrinsicMeasure q affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility affineSheetStratumDim
      affineSheetNSRSSkeleton.zeroFibre < ∞ := by
  apply lt_of_le_of_lt (measure_mono (subset_univ _))
  rw [intrinsicMeasure_univ]
  exact lt_top_iff_ne_top.mpr hbudget

end
end VPSP.N1AffineIntrinsicMeasureFinitenessFromBudget20260924

#print axioms
  VPSP.N1AffineIntrinsicMeasureFinitenessFromBudget20260924.intrinsicMeasure_zeroFibre_lt_top_of_affine_closedGridBudget
