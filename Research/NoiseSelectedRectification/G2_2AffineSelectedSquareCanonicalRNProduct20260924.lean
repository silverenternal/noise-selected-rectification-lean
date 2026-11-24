import Research.NoiseSelectedRectification.G2_2AffineSelectedSquareCanonicalFootprint20260924
import Research.NoiseSelectedRectification.G2_2FiniteLinearSubclassWeightedProductCOV20260923
import Research.NoiseSelectedRectification.G2_2FrozenHaarGaussianDensityMatch20260923

/-!
# Affine selected-square canonical RN/product transport

For the common selected/canonical local square, the actual derivative-coordinate
preimage is measurable and the frozen derivative's Haar-weighted restriction
pushes forward exactly to the canonical normal×tangent product restriction.

This is a measure-calibration atom only.  It does not identify the selected
square's live physical density with a frozen density, supply the nonlinear
inverse-COV integrability/window hypotheses, make the coordinate footprint a
cylinder, allocate a canonical child, or compare a base footprint with
`sliceCharge`.
-/

namespace VPSP.G2_2AffineSelectedSquareCanonicalRNProduct20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.G2_2AffineSelectedSquareCanonicalFootprint20260924
open VPSP.G2_2FiniteLinearSubclassWeightedProductCOV20260923
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSLocalCOVCell VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSCanonicalNormalTangentSections VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2LinearProductRescaling
open VPSP.P2NSRSEuclideanProductCoordinate

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The selected/canonical common square is admissible for the *actual frozen
rank-selected derivative* RN/product transport.  The source is the Euclidean
inverse-coordinate cell and the target is precisely the same canonical
coordinate footprint constructed from the physical square. -/
theorem exists_affineSelected_square_canonical_weightedProductTransport
    (q : affineSheetPlaneStratum ()) (R : ℝ) (hR : 0 < R) :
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
            affineSheetNSRSSkeleton_hasCleanStratumCompatibility (q : Plane) cell) := by
  rcases exists_affineSelected_square_canonicalFootprint_preimage q R hR with
    ⟨r, c, δ, hr, hrR, hδ, hcert, hcell, hlocal, hsource, hproduct, hpreimage⟩
  refine ⟨r, c, δ, hr, hrR, hδ, hcert, hcell, hlocal, hsource, hproduct, ?_⟩
  dsimp only
  let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
  let chart := euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward hf (q : Plane)
  let e := euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward hf (q : Plane)
  let T : Plane → SourceNormal affineSheetNSRSSkeleton (q : Plane) ×
      SourceTangent affineSheetNSRSSkeleton (q : Plane) := fun w => WithLp.ofLp (e w)
  let C := e ⁻¹' (chart '' (affineSquareAmbientPullback
    (affineSheetGlobalProductCoordinate (q : Plane)) δ))
  let J : Plane → ℝ≥0∞ := fun _ =>
    ((linearProductHaarFactor
      (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ
        (SourceNormal affineSheetNSRSSkeleton (q : Plane))
        (SourceTangent affineSheetNSRSSkeleton (q : Plane))) :
      Plane ≃L[ℝ] SourceNormal affineSheetNSRSSkeleton (q : Plane) ×
        SourceTangent affineSheetNSRSSkeleton (q : Plane)) : ℝ≥0∞)⁻¹)
  have hC_eq : C = T ⁻¹' (canonicalOwnedCoordinateSubcell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility (q : Plane)
      (affineSquareAmbientPullback (affineSheetGlobalProductCoordinate (q : Plane)) δ)) := by
    simpa [C, T, e, chart, hf] using hpreimage
  have hT : Measurable T := by
    exact ((WithLp.prod_continuous_ofLp 2 _ _).measurable.comp e.continuous.measurable)
  have hC : MeasurableSet C := by
    rw [hC_eq]
    exact hproduct.preimage hT
  refine ⟨hC, ?_⟩
  have hT_surj : Function.Surjective T := by
    intro p
    refine ⟨e.symm (WithLp.toLp 2 p), ?_⟩
    simp [T]
  have himage : T '' C = canonicalOwnedCoordinateSubcell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility (q : Plane)
      (affineSquareAmbientPullback (affineSheetGlobalProductCoordinate (q : Plane)) δ) := by
    rw [hC_eq]
    exact Set.image_preimage_eq _ hT_surj
  have htransport := nsrs_frozenDerivative_weighted_productCOV_restrict
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    (q : Plane) C hC
  have htransport' : Measure.map T ((volume.restrict C).withDensity J) =
      ((volume : Measure (SourceNormal affineSheetNSRSSkeleton (q : Plane))).prod volume).restrict
        (T '' C) := by
    simpa [T, J, e, hf] using htransport
  rw [himage] at htransport'
  simpa [C, T, J, e, hf, chart] using htransport'

end
end VPSP.G2_2AffineSelectedSquareCanonicalRNProduct20260924

#print axioms VPSP.G2_2AffineSelectedSquareCanonicalRNProduct20260924.exists_affineSelected_square_canonical_weightedProductTransport
