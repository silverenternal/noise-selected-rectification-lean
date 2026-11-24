import Research.NoiseSelectedRectification.G2_2AffineSameCrossImageAreaCertificate20260924
import Research.NoiseSelectedRectification.P2ActualTangentSliceArea

namespace VPSP.G2_2AffineActualTangentUnitArea20260924
open MeasureTheory Set Metric
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSameCrossImageAreaCertificate20260924
open VPSP.G1_2AffineContinuousJointRefinementInterface20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2ActualTangentSliceArea VPSP.P2ActualInverseTangentJacobian
open VPSP.P1RectangularNormalGram
noncomputable section
set_option maxHeartbeats 800000
abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

theorem affineSheet_tangent_finrank_eq_one (x : Plane) :
    Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual affineSheetNSRSSkeleton.forward x) x).toLinearMap.ker = 1 := by
  change Module.finrank ℝ
    (fderiv ℝ (derivativeRangeResidual affineSheetPlaneForward x) x).toLinearMap.ker = 1
  rw [ker_fderiv_derivativeRangeResidual_eq affineSheetPlaneForward
    (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x]
  rw [fderiv_affineSheetPlaneForward]
  have hsum := affineSheetPlaneForwardLinear.toLinearMap.finrank_range_add_finrank_ker
  rw [affineSheetPlaneForwardLinear_range_eq_top, finrank_top,
    finrank_euclideanSpace] at hsum
  have hplane : Module.finrank ℝ Plane = 2 := by
    exact finrank_euclideanSpace.trans (by rfl)
  rw [hplane] at hsum
  simp only [Fintype.card_fin] at hsum
  omega

/-- The existing local area theorem, the proved affine tangent dimension, and
a unit actual-tangent Jacobian on a Borel subcell give literal source volume
equal to ambient `H¹` of the same actual-zero-slice image.  This isolates the
only remaining affine calculation as the explicit `hunit` premise. -/
theorem exists_local_affineActualZeroSlice_volume_eq_H1_of_unitJacobian
    (x : affineSheetPlaneStratum ()) :
    let p0 := euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
      (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
      (x : Plane) (x : Plane)
    ∃ r > 0, ∀ cell ⊆ closedBall p0.snd r, MeasurableSet cell →
      (∀ t ∈ cell,
        normalGramFactor (actualTangentMap affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          (x : Plane) (p0.fst, t)) = 1) →
      volume cell = Measure.euclideanHausdorffMeasure 1
        (actualZeroSlice affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility (x : Plane) '' cell) := by
  dsimp only
  obtain ⟨r, hr, _hderiv, harea⟩ := exists_owned_actualZeroSlice_area_formula
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (x : Plane) affineSheetNSRSSkeleton_hasLocalStratumOwnership () x.property
  refine ⟨r, hr, ?_⟩
  intro cell hcell hset hunit
  have ha := (harea cell hcell hset).2
  rw [affineSheet_tangent_finrank_eq_one] at ha
  have hmeasure :
      (Measure.euclideanHausdorffMeasure 1 : Measure
        (fderiv ℝ (derivativeRangeResidual affineSheetNSRSSkeleton.forward (x : Plane))
          (x : Plane)).toLinearMap.ker) = volume := by
    simpa only [affineSheet_tangent_finrank_eq_one] using
      (InnerProductSpace.euclideanHausdorffMeasure_eq_volume :
        (Measure.euclideanHausdorffMeasure
          (Module.finrank ℝ
            (fderiv ℝ (derivativeRangeResidual affineSheetNSRSSkeleton.forward
              (x : Plane)) (x : Plane)).toLinearMap.ker) : Measure
            (fderiv ℝ (derivativeRangeResidual affineSheetNSRSSkeleton.forward
              (x : Plane)) (x : Plane)).toLinearMap.ker) = volume)
  rw [hmeasure] at ha
  calc
    volume cell = ∫⁻ _t in cell, (1 : ℝ≥0∞) ∂volume := by simp
    _ = ∫⁻ t in cell, ENNReal.ofReal
          (normalGramFactor (actualTangentMap affineSheetNSRSSkeleton
            affineSheetNSRSSkeleton_hasCleanStratumCompatibility
            (x : Plane)
            ((euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
              (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
              (x : Plane) (x : Plane)).fst, t))) ∂volume := by
        apply setLIntegral_congr_fun hset
        intro t ht
        change (1 : ℝ≥0∞) = ENNReal.ofReal
          (normalGramFactor (actualTangentMap affineSheetNSRSSkeleton
            affineSheetNSRSSkeleton_hasCleanStratumCompatibility
            (x : Plane)
            ((euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
              (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
              (x : Plane) (x : Plane)).fst, t)))
        rw [hunit t ht]
        norm_num
    _ = Measure.euclideanHausdorffMeasure 1
          (actualZeroSlice affineSheetNSRSSkeleton
            affineSheetNSRSSkeleton_hasCleanStratumCompatibility (x : Plane) '' cell) := ha.symm


end
end VPSP.G2_2AffineActualTangentUnitArea20260924
#print axioms VPSP.G2_2AffineActualTangentUnitArea20260924.affineSheet_tangent_finrank_eq_one
#print axioms VPSP.G2_2AffineActualTangentUnitArea20260924.exists_local_affineActualZeroSlice_volume_eq_H1_of_unitJacobian
