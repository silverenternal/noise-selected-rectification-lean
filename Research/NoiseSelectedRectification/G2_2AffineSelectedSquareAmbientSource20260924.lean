import Research.NoiseSelectedRectification.G2_2AffineSelectedSquareRawFrozenCOV20260924

/-!
# Selected-source ambient square middleware for the affine sheet

The global affine coordinate can be restricted to a positive square whose
ambient pullback lies in the *actual* strict-IFT selected source at one fixed
affine-sheet centre.  This packages the local source containment already
proved through continuity of the explicit inverse together with the existing
raw/frozen mass identity.

It deliberately does not identify this ambient square with a canonical owned
COV cell or its derivative-kernel coordinate subcell.
-/

namespace VPSP.G2_2AffineSelectedSquareAmbientSource20260924

open Set MeasureTheory
open VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineGlobalFrozenRawRectangleCOV20260924
open VPSP.G2_2AffineRawFrozenSeedBridge20260924
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.G2_2AffineGlobalProductWithLpEquiv20260924
open VPSP.P1CleanStratumLocalGeometry
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- At each fixed affine-sheet centre, some positive explicit global-coordinate
square has ambient pullback contained in the actual selected strict-IFT source.
Its frozen product mass is exactly the raw ambient mass on that same square.
The source is local and selected, but the square is not claimed canonical. -/
theorem exists_affineSelected_ambientSquare_source_rawMass
    (q : VPSP.G2_2AffineSheetSkeleton20260923.affineSheetPlaneStratum ()) :
    ∃ δ : ℝ, 0 < δ ∧
      affineSquareAmbientPullback (affineSheetGlobalProductCoordinate (q : Plane)) δ ⊆
        (rankSelectedOrthogonalProductChart
          VPSP.G2_2AffineSheetSkeleton20260923.affineSheetPlaneForward
          (VPSP.G2_2AffineSheetSkeleton20260923.affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le
            (by norm_num)) (q : Plane)).source ∧
      (∫⁻ u in affineCoordinateSquare (affineSheetGlobalProductCoordinate (q : Plane)) δ,
        frozenHaarPulledProductDensity affineGlobalProductWithLpEquiv
          (affineRawFrozenSeed affineGlobalProductWithLpEquiv) u ∂
            ((volume : Measure ℝ).prod volume)) =
      ∫⁻ z in affineSquareAmbientPullback (affineSheetGlobalProductCoordinate (q : Plane)) δ,
        affineExplicitRawDensity z ∂volume := by
  rcases exists_affineSelected_coordinateSquare_rawFrozen q with ⟨δ, hδ, hsquare⟩
  refine ⟨δ, hδ, ?_, lintegral_frozenSeed_affineCoordinateSquare_eq_ambientRaw _ _⟩
  intro z hz
  have hcoord : affineSheetGlobalProductCoordinate z ∈
      affineCoordinateSquare (affineSheetGlobalProductCoordinate (q : Plane)) δ := hz
  have hselected := (hsquare (affineSheetGlobalProductCoordinate z) hcoord).1
  rw [affineSheetGlobalProductCoordinate_left_inv] at hselected
  exact hselected

end
end VPSP.G2_2AffineSelectedSquareAmbientSource20260924

#print axioms VPSP.G2_2AffineSelectedSquareAmbientSource20260924.exists_affineSelected_ambientSquare_source_rawMass
