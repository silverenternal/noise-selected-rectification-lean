import Research.NoiseSelectedRectification.G2_2AffineSelectedSquareAmbientSource20260924

/-!
# Affine selected-square live-density handoff

This module composes the actual selected-source square with the exact
conditional raw/frozen seed bridge.  The one additional premise is pointwise
agreement of a supplied live density with the synthetic reciprocal-Haar seed
on that actual selected source.  No existing affine API establishes that
premise; it is deliberately retained in the result.
-/

namespace VPSP.G2_2AffineSelectedSquareLiveDensityHandoff20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.G2_2AffineSelectedSquareAmbientSource20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
open VPSP.G2_2AffineGlobalFrozenRawRectangleCOV20260924
open VPSP.G2_2AffineRawFrozenSeedBridge20260924
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.G2_2AffineGlobalProductWithLpEquiv20260924
open VPSP.P1CleanStratumLocalGeometry
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The literal actual strict-IFT source selected at an affine-sheet centre. -/
abbrev affineSelectedSource
    (q : VPSP.G2_2AffineSheetSkeleton20260923.affineSheetPlaneStratum ()) : Set Plane :=
  (rankSelectedOrthogonalProductChart
    VPSP.G2_2AffineSheetSkeleton20260923.affineSheetPlaneForward
    (VPSP.G2_2AffineSheetSkeleton20260923.affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le
      (by norm_num)) (q : Plane)).source

/-- If a supplied live density equals the raw-calibrated frozen seed throughout
one actual selected source, then a positive explicit coordinate square in that
source has the corresponding pointwise live frozen-Haar/raw equality.

The conclusion stays on the explicit ambient/global coordinate and does not
identify the square with a canonical cell or claim a measure transport for the
live density. -/
theorem exists_affineSelected_ambientSquare_liveDensity_eq_raw
    (q : VPSP.G2_2AffineSheetSkeleton20260923.affineSheetPlaneStratum ())
    (rho : Plane → ℝ≥0∞)
    (hrho : ∀ w ∈ affineSelectedSource q,
      rho w = affineRawFrozenSeed affineGlobalProductWithLpEquiv w) :
    ∃ δ : ℝ, 0 < δ ∧
      affineSquareAmbientPullback (affineSheetGlobalProductCoordinate (q : Plane)) δ ⊆
        affineSelectedSource q ∧
      (∀ w ∈ affineSquareAmbientPullback
          (affineSheetGlobalProductCoordinate (q : Plane)) δ,
        frozenHaarPulledProductDensity affineGlobalProductWithLpEquiv rho
          (WithLp.ofLp (affineGlobalProductWithLpEquiv w)) = affineExplicitRawDensity w) ∧
      (∫⁻ u in affineCoordinateSquare (affineSheetGlobalProductCoordinate (q : Plane)) δ,
        frozenHaarPulledProductDensity affineGlobalProductWithLpEquiv
          (affineRawFrozenSeed affineGlobalProductWithLpEquiv) u ∂
            ((volume : Measure ℝ).prod volume)) =
      ∫⁻ z in affineSquareAmbientPullback (affineSheetGlobalProductCoordinate (q : Plane)) δ,
        affineExplicitRawDensity z ∂volume := by
  rcases exists_affineSelected_ambientSquare_source_rawMass q with
    ⟨δ, hδ, hsource, hmass⟩
  refine ⟨δ, hδ, ?_, ?_, hmass⟩
  · simpa only [affineSelectedSource] using hsource
  · intro w hw
    exact frozenHaarPulledProductDensity_eq_affineRaw_of_live_eq_seed
      affineGlobalProductWithLpEquiv rho
      (affineSquareAmbientPullback (affineSheetGlobalProductCoordinate (q : Plane)) δ)
      (fun z hz => hrho z (by simpa only [affineSelectedSource] using hsource hz)) w hw

end
end VPSP.G2_2AffineSelectedSquareLiveDensityHandoff20260924

#print axioms VPSP.G2_2AffineSelectedSquareLiveDensityHandoff20260924.exists_affineSelected_ambientSquare_liveDensity_eq_raw
