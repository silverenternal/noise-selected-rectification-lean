import Research.NoiseSelectedRectification.N1AffineVariableCorrectionNormalizedTransport20260924
import Research.NoiseSelectedRectification.P1RankSelectedProductChartRegularity

/-!
# Measurability of the affine physical-to-selected coordinate

The physical-to-selected map used by the affine normalized-transport chain is
literally the rank-selected product chart at the aligned centre.  Rewriting it
as the globally `C¹` rank-selected product coordinate therefore supplies its
measurability without an additional hypothesis.
-/

namespace VPSP.N1AffinePhysicalToSelectedProductMeasurability20260924

open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RankSelectedInverseTubeDifferential
open VPSP.P1RankSelectedProductChartRegularity
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924

noncomputable section

/-- The literal affine physical-to-selected coordinate is globally measurable. -/
theorem measurable_affineAlignedPhysicalToSelectedProduct
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    Measurable (affineAlignedPhysicalToSelectedProduct P) := by
  rw [affineAlignedPhysicalToSelectedProduct,
    ← rankSelectedProductCoordinate_eq_chart]
  exact
    (contDiff_rankSelectedProductCoordinate
      affineSheetNSRSSkeleton.forward
      (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
      (P.R.A.allocation.anchored.center 0)).continuous.measurable

#print axioms measurable_affineAlignedPhysicalToSelectedProduct

end

end VPSP.N1AffinePhysicalToSelectedProductMeasurability20260924
