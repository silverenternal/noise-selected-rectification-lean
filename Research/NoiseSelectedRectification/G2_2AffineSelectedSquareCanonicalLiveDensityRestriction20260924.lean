import Research.NoiseSelectedRectification.G2_2AffineSelectedSquareCanonicalRNProduct20260924
import Research.NoiseSelectedRectification.G2_2AffineSelectedSquareLiveDensityHandoff20260924

/-!
# Affine selected-square canonical live-density restriction

The selected/canonical square has an exact frozen Haar-weighted RN/product
transport.  This module adds only the logically separate restriction of a
caller-supplied live-density/seed equality from the actual selected strict-IFT
source to that same physical square.

It deliberately leaves production of the live-density equality external.
-/

namespace VPSP.G2_2AffineSelectedSquareCanonicalLiveDensityRestriction20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.G2_2AffineSelectedSquareCanonicalRNProduct20260924
open VPSP.G2_2AffineSelectedSquareLiveDensityHandoff20260924
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineRawFrozenSeedBridge20260924
open VPSP.G2_2AffineGlobalProductWithLpEquiv20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSLocalCOVCell VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSCanonicalNormalTangentSections VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2LinearProductRescaling
open VPSP.P1ProjectedDerivativeRankChart

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- A supplied live-density equality on the actual selected strict-IFT source
restricts to the exact physical square simultaneously returned with the
canonical frozen RN/product transport.  The equality is not produced here. -/
theorem exists_affineSelected_square_canonical_weightedProductTransport_liveDensity_eq_seed
    (q : affineSheetPlaneStratum ()) (R : ℝ) (hR : 0 < R)
    (rho : Plane → ℝ≥0∞)
    (hrho : ∀ w ∈ affineSelectedSource q,
      rho w = affineRawFrozenSeed affineGlobalProductWithLpEquiv w) :
    ∃ r c δ : ℝ, 0 < r ∧ r ≤ R ∧ 0 < δ ∧
      IsCanonicalOwnedCOVCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility () q r c ∧
      let cell : Set Plane :=
        affineSquareAmbientPullback (affineSheetGlobalProductCoordinate (q : Plane)) δ
      MeasurableSet cell ∧
      cell ⊆ localCOVCellSource (q : Plane) r ∧
      cell ⊆ (euclideanRankSelectedProductChart affineSheetPlaneForward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (q : Plane)).source ∧
      MeasurableSet (canonicalOwnedCoordinateSubcell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility (q : Plane) cell) ∧
      let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
      let chart := euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward hf (q : Plane)
      let e := euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward hf (q : Plane)
      let T := fun w : Plane => WithLp.ofLp (e w)
      let C := e ⁻¹' (chart '' cell)
      let J : Plane → ℝ≥0∞ := fun _ =>
        ((linearProductHaarFactor
          (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ
            (SourceNormal affineSheetNSRSSkeleton (q : Plane))
            (SourceTangent affineSheetNSRSSkeleton (q : Plane))) :
          Plane ≃L[ℝ] SourceNormal affineSheetNSRSSkeleton (q : Plane) ×
            SourceTangent affineSheetNSRSSkeleton (q : Plane)) : ℝ≥0∞)⁻¹)
      MeasurableSet C ∧
      Measure.map T ((volume.restrict C).withDensity J) =
        ((volume : Measure (SourceNormal affineSheetNSRSSkeleton (q : Plane))).prod volume).restrict
          (canonicalOwnedCoordinateSubcell affineSheetNSRSSkeleton
            affineSheetNSRSSkeleton_hasCleanStratumCompatibility (q : Plane) cell) ∧
      ∀ w ∈ cell, rho w = affineRawFrozenSeed affineGlobalProductWithLpEquiv w := by
  rcases exists_affineSelected_square_canonical_weightedProductTransport q R hR with
    ⟨r, c, δ, hr, hrR, hδ, hcert, hcell, hlocal, hsource, hproduct, hC, htransport⟩
  refine ⟨r, c, δ, hr, hrR, hδ, hcert, hcell, hlocal, hsource, hproduct, hC, htransport, ?_⟩
  intro w hw
  apply hrho w
  rw [affineSelectedSource, ← euclideanRankSelectedProductChart_source]
  exact hsource hw

end
end VPSP.G2_2AffineSelectedSquareCanonicalLiveDensityRestriction20260924

#print axioms VPSP.G2_2AffineSelectedSquareCanonicalLiveDensityRestriction20260924.exists_affineSelected_square_canonical_weightedProductTransport_liveDensity_eq_seed
