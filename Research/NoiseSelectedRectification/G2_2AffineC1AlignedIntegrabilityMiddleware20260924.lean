import Research.NoiseSelectedRectification.G2_2AffineC1AlignedFirstNormalTubeCell20260924
import Research.NoiseSelectedRectification.P2NSRSEuclideanLocalGaussianCOV

/-!
# Integrability middleware for the C1-aligned affine cell

This module proves physical integrability on the exact bounded aligned square,
proves measurability of the exact coordinate preimage, and isolates compact
containment as the additional hypothesis needed for live-Jacobian coordinate
integrability.
-/

namespace VPSP.G2_2AffineC1AlignedIntegrabilityMiddleware20260924

open Set Topology Metric MeasureTheory
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineC1AlignedFirstNormalTubeCell20260924
open VPSP.P2NSRSEuclideanLocalGaussianCOV

noncomputable section

set_option maxHeartbeats 1200000

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- A compact ambient hull for the exact open physical square. -/
def affineC1AlignedPhysicalCompactHull
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (Q : AffineC1AlignedFirstNormalTubeCell q hnonescape) : Set Plane :=
  affineSheetGlobalProductCoordinateInv ''
    closedBall
      (affineSheetGlobalProductCoordinate
        (Q.P.R.A.allocation.anchored.center 0 : Plane)) Q.P.squareRadius

theorem isCompact_affineC1AlignedPhysicalCompactHull
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (Q : AffineC1AlignedFirstNormalTubeCell q hnonescape) :
    IsCompact (affineC1AlignedPhysicalCompactHull Q) := by
  exact (isCompact_closedBall _ _).image
    continuous_affineSheetGlobalProductCoordinateInv

/-- The exact physical square lies in its compact global-coordinate hull. -/
theorem AffineC1AlignedFirstNormalTubeCell.cell_subset_physicalCompactHull
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (Q : AffineC1AlignedFirstNormalTubeCell q hnonescape) :
    Q.P.cell ⊆ affineC1AlignedPhysicalCompactHull Q := by
  intro z hz
  let p := affineSheetGlobalProductCoordinate
    (Q.P.R.A.allocation.anchored.center 0 : Plane)
  have hzsq : affineSheetGlobalProductCoordinate z ∈
      affineCoordinateSquare p Q.P.squareRadius := hz
  refine ⟨affineSheetGlobalProductCoordinate z, ?_,
    affineSheetGlobalProductCoordinate_left_inv z⟩
  rw [mem_closedBall, dist_eq_norm, Prod.norm_def]
  apply max_le
  · simp only [Prod.fst_sub, Real.norm_eq_abs]
    exact le_of_lt ((abs_lt).2 ⟨by linarith [hzsq.1.1], by linarith [hzsq.1.2]⟩)
  · simp only [Prod.snd_sub, Real.norm_eq_abs]
    exact le_of_lt ((abs_lt).2 ⟨by linarith [hzsq.2.1], by linarith [hzsq.2.2]⟩)

/-- The physical Gaussian likelihood is integrable on the exact bounded open
cell.  Positivity of `epsilon` is retained for the intended posterior use,
although continuity gives this local integrability for every real epsilon. -/
theorem AffineC1AlignedFirstNormalTubeCell.integrableOn_physicalGaussianLikelihood
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (Q : AffineC1AlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (_hepsilon : 0 < epsilon) :
    IntegrableOn (fun z =>
      (prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight z) *
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z)
      Q.P.cell volume := by
  exact (prior.integrableOn_gaussianDensity_mul_residualGaussianLikelihood_of_isCompact
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility epsilon
    (affineC1AlignedPhysicalCompactHull Q)
    (isCompact_affineC1AlignedPhysicalCompactHull Q)).mono_set
      (AffineC1AlignedFirstNormalTubeCell.cell_subset_physicalCompactHull Q)

/-- The exact ambient square is open. -/
theorem AffineC1AlignedFirstNormalTubeCell.isOpen_cell
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (Q : AffineC1AlignedFirstNormalTubeCell q hnonescape) :
    IsOpen Q.P.cell := by
  exact (isOpen_Ioo.prod isOpen_Ioo).preimage
    continuous_affineSheetGlobalProductCoordinate

/-- The exact derivative-coordinate preimage required by inverse COV is open,
and hence measurable, without any additional premise. -/
theorem AffineC1AlignedFirstNormalTubeCell.measurableSet_coordinatePreimage
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (Q : AffineC1AlignedFirstNormalTubeCell q hnonescape) :
    let x : Plane := Q.P.R.A.allocation.anchored.center 0
    let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
    let e := euclideanRankSelectedProductDerivativeEquiv
      affineSheetNSRSSkeleton.forward hf x
    MeasurableSet (e ⁻¹' ((euclideanRankSelectedProductChart
      affineSheetNSRSSkeleton.forward hf x) '' Q.P.cell)) := by
  dsimp only
  let chart := euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
    (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
    (Q.P.R.A.allocation.anchored.center 0 : Plane)
  have himage : IsOpen (chart '' Q.P.cell) :=
    chart.isOpen_image_of_subset_source
      (AffineC1AlignedFirstNormalTubeCell.isOpen_cell Q)
      Q.P.window.criterion.square_subset_selectedSource
  exact (euclideanRankSelectedProductDerivativeEquiv
    affineSheetNSRSSkeleton.forward
    (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
    (Q.P.R.A.allocation.anchored.center 0 : Plane)).continuous.isOpen_preimage
      _ himage |>.measurableSet

/-- Compact containment inside the retained inverse-C1 ball supplies the
live-Jacobian coordinate integrability on the exact coordinate preimage. -/
theorem AffineC1AlignedFirstNormalTubeCell.integrableOn_coordinateGaussianCOV_of_compactContainment
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (Q : AffineC1AlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (_hepsilon : 0 < epsilon) :
    let x : Plane := Q.P.R.A.allocation.anchored.center 0
    let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse
      affineSheetNSRSSkeleton.forward hf x
    let e := euclideanRankSelectedProductDerivativeEquiv
      affineSheetNSRSSkeleton.forward hf x
    let q0 := euclideanRankSelectedProductCoordinate
      affineSheetNSRSSkeleton.forward hf x x
    ∀ K : Set (WithLp 2
      ((fderiv ℝ affineSheetNSRSSkeleton.forward x).toLinearMap.range ×
       (fderiv ℝ (derivativeRangeResidual affineSheetNSRSSkeleton.forward x) x).toLinearMap.ker)),
      IsCompact K →
      (euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward hf x '' Q.P.cell) ⊆ K →
      K ⊆ ball q0 Q.inverseRadius →
      IntegrableOn (fun w => |(fderiv ℝ (fun v => Xi (e v)) w).det| *
        ((prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight (Xi (e w))) *
          residualGaussianLikelihood affineSheetNSRSSkeleton epsilon (Xi (e w))))
        (e ⁻¹' ((euclideanRankSelectedProductChart
          affineSheetNSRSSkeleton.forward hf x) '' Q.P.cell)) volume := by
  dsimp only
  intro K hK hchartK hKball
  have hbig := integrableOn_euclideanLocalInverse_gaussianCOVIntegrand_of_isCompact
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility prior
    (Q.P.R.A.allocation.anchored.center 0 : Plane) K hK
    (fun z hz => (Q.inverse_agreement_c1 z (hKball hz)).2) epsilon
  apply hbig.mono_set
  intro w hw
  exact hchartK hw

end
end VPSP.G2_2AffineC1AlignedIntegrabilityMiddleware20260924

#print axioms VPSP.G2_2AffineC1AlignedIntegrabilityMiddleware20260924.AffineC1AlignedFirstNormalTubeCell.integrableOn_physicalGaussianLikelihood
#print axioms VPSP.G2_2AffineC1AlignedIntegrabilityMiddleware20260924.AffineC1AlignedFirstNormalTubeCell.measurableSet_coordinatePreimage
#print axioms VPSP.G2_2AffineC1AlignedIntegrabilityMiddleware20260924.AffineC1AlignedFirstNormalTubeCell.integrableOn_coordinateGaussianCOV_of_compactContainment
