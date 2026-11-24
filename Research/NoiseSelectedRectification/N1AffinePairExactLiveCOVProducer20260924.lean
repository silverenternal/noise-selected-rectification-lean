import Research.NoiseSelectedRectification.N1AffineAllChildIntegralSubsetCOVProducer20260924
import Research.NoiseSelectedRectification.G2_2AffineAlignedLiveProductMeasurable20260924
import Research.NoiseSelectedRectification.G2_2AffineExplicitRawCoordinateBridge20260924
import Research.NoiseSelectedRectification.P2NSRSEuclideanLocalGaussianCOV

/-!
# Exact live COV producer for an arbitrary affine child

This module closes the physical-integrability and product-density
measurability inputs directly on the child-independent COV view.  Combining
them with one inverse-agreement/C1 window and the corresponding derivative
coordinate integrability gives exact unnormalized and normalized measure COV
for every `AffinePairAlignedNormalTubeCell`.
-/

namespace VPSP.N1AffinePairExactLiveCOVProducer20260924

open Set Metric Topology MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.G2_2AffineAlignedLiveProductMeasurable20260924
open VPSP.P2NSRSEuclideanLocalGaussianCOV
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.N1AffineSetwiseRelativeInteriorCoreCoverObstruction20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineAllChildLiveMeasureCOV20260924
open VPSP.N1AffineAllChildIntegralSubsetCOVProducer20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- Compact global-coordinate hull of the exact physical cell of a generic
COV view. -/
def affineAllChildPhysicalCompactHull
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q) : Set Plane :=
  affineSheetGlobalProductCoordinateInv ''
    closedBall
      (affineSheetGlobalProductCoordinate
        (P.R.A.allocation.anchored.center 0 : Plane)) P.squareRadius

theorem isCompact_affineAllChildPhysicalCompactHull
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q) :
    IsCompact (affineAllChildPhysicalCompactHull P) := by
  exact (isCompact_closedBall _ _).image
    continuous_affineSheetGlobalProductCoordinateInv

theorem cell_subset_affineAllChildPhysicalCompactHull
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q) :
    P.cell ⊆ affineAllChildPhysicalCompactHull P := by
  intro z hz
  let p := affineSheetGlobalProductCoordinate
    (P.R.A.allocation.anchored.center 0 : Plane)
  have hzsq : affineSheetGlobalProductCoordinate z ∈
      affineCoordinateSquare p P.squareRadius := hz
  refine ⟨affineSheetGlobalProductCoordinate z, ?_,
    affineSheetGlobalProductCoordinate_left_inv z⟩
  rw [mem_closedBall, dist_eq_norm, Prod.norm_def]
  apply max_le
  · simp only [Prod.fst_sub, Real.norm_eq_abs]
    exact le_of_lt ((abs_lt).2
      ⟨by linarith [hzsq.1.1], by linarith [hzsq.1.2]⟩)
  · simp only [Prod.snd_sub, Real.norm_eq_abs]
    exact le_of_lt ((abs_lt).2
      ⟨by linarith [hzsq.2.1], by linarith [hzsq.2.2]⟩)

/-- Physical Gaussian-likelihood integrability is automatic on every exact
bounded all-child cell. -/
theorem integrableOn_affineAllChildPhysicalGaussianLikelihood
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    IntegrableOn (fun z =>
      (prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight z) *
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z)
      P.cell volume := by
  exact (prior.integrableOn_gaussianDensity_mul_residualGaussianLikelihood_of_isCompact
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility epsilon
    (affineAllChildPhysicalCompactHull P)
    (isCompact_affineAllChildPhysicalCompactHull P)).mono_set
      (cell_subset_affineAllChildPhysicalCompactHull P)

/-- The exact live selected density is globally measurable for a generic COV
view.  The proof uses only its retained centre and literal local inverse. -/
theorem measurable_affineAllChildLiveSelectedProductWeight
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    Measurable (P.liveSelectedProductWeight prior epsilon) := by
  let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse
    affineSheetNSRSSkeleton.forward hf
    (P.R.A.allocation.anchored.center 0 : Plane)
  let e := euclideanRankSelectedProductDerivativeEquiv
    affineSheetNSRSSkeleton.forward hf
    (P.R.A.allocation.anchored.center 0 : Plane)
  let phi : Plane → Plane := fun w => Xi (e w)
  have hXi : Measurable Xi :=
    measurable_affineSheet_euclideanLocalInverse
      (P.R.A.allocation.anchored.center 0 : Plane)
  have hphi : Measurable phi := hXi.comp e.continuous.measurable
  have hdet : Measurable (fun w : Plane => |(fderiv ℝ phi w).det|) :=
    (ContinuousLinearMap.continuous_det.measurable.comp
      (measurable_fderiv ℝ phi)).abs
  have hprior : Measurable (fun w : Plane =>
      prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight (phi w)) :=
    prior.continuous_gaussianDensity.measurable.comp hphi
  have hlike : Measurable (fun w : Plane =>
      residualGaussianLikelihood affineSheetNSRSSkeleton epsilon (phi w)) :=
    (continuous_residualGaussianLikelihood affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility epsilon).measurable.comp hphi
  have hrho : Measurable (P.liveInverseCOVDensity prior epsilon) := by
    change Measurable (ENNReal.ofReal ∘ fun w : Plane =>
      |(fderiv ℝ phi w).det| *
        ((prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight (phi w)) *
          residualGaussianLikelihood affineSheetNSRSSkeleton epsilon (phi w)))
    exact ENNReal.measurable_ofReal.comp (hdet.mul (hprior.mul hlike))
  unfold AffineAlignedNormalTubeCOVData.liveSelectedProductWeight
  unfold frozenHaarPulledProductDensity
  exact measurable_const.mul
    (hrho.comp
      ((euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane)).symm.continuous.measurable.comp
          (WithLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).continuous.measurable))

/-- Arbitrary-child exact live measure COV.  Physical integrability and
product measurability are discharged internally; the only analytic input
left after the inverse-agreement/C1 window is the derivative-coordinate
integrability on this same literal view. -/
theorem affinePair_exact_live_measureCOV_of_coordinateIntegrable
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ} {q : ℕ}
    (P : AffinePairAlignedNormalTubeCell A hnonescape hne p q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (window : Set (WithLp 2
      ((fderiv ℝ affineSheetNSRSSkeleton.forward
        (P.R.A.allocation.anchored.center 0 : Plane)).toLinearMap.range ×
       (fderiv ℝ (derivativeRangeResidual affineSheetNSRSSkeleton.forward
        (P.R.A.allocation.anchored.center 0 : Plane))
        (P.R.A.allocation.anchored.center 0 : Plane)).toLinearMap.ker)))
    (hwindow : ∀ z ∈ (affinePairAlignedNormalTubeCellToCOVData P).cell,
      euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane) z ∈ window)
    (htarget : window ⊆
      (euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane)).target)
    (hagree : ∀ z ∈ window,
      euclideanRankSelectedProductCoordinateLocalInverse
        affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane) z =
      (euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane)).symm z)
    (hc1 : ∀ z ∈ window, ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse
        affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane)) z)
    (epsilon : ℝ)
    (hcoordinate_int :
      let x : Plane := P.R.A.allocation.anchored.center 0
      let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
      let Xi := euclideanRankSelectedProductCoordinateLocalInverse
        affineSheetNSRSSkeleton.forward hf x
      let e := euclideanRankSelectedProductDerivativeEquiv
        affineSheetNSRSSkeleton.forward hf x
      IntegrableOn (fun w => |(fderiv ℝ (fun v => Xi (e v)) w).det| *
        ((prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight (Xi (e w))) *
          residualGaussianLikelihood affineSheetNSRSSkeleton epsilon (Xi (e w))))
        (e ⁻¹' ((euclideanRankSelectedProductChart
          affineSheetNSRSSkeleton.forward hf x) ''
            (affinePairAlignedNormalTubeCellToCOVData P).cell)) volume) :
    Measure.map (affinePairAlignedNormalTubeCellToCOVData P).physicalToSelected
        ((affinePairAlignedNormalTubeCellToCOVData P).correctedExplicitCellMeasure
          prior epsilon) =
      (affinePairAlignedNormalTubeCellToCOVData P).liveSelectedCellMeasure prior epsilon ∧
    Measure.map (affinePairAlignedNormalTubeCellToCOVData P).physicalToSelected
        (affineNormalizeMeasure
          ((affinePairAlignedNormalTubeCellToCOVData P).correctedExplicitCellMeasure
            prior epsilon)) =
      affineNormalizeMeasure
        ((affinePairAlignedNormalTubeCellToCOVData P).liveSelectedCellMeasure
          prior epsilon) := by
  let V := affinePairAlignedNormalTubeCellToCOVData P
  have hIntegral : HasAffineAllChildIntegralSubsetCOV V prior epsilon :=
    VPSP.N1AffineAllChildIntegralSubsetCOVProducer20260924.AffineAlignedNormalTubeCOVData.hasIntegralSubsetCOV
      V prior window hwindow htarget hagree hc1 epsilon
      (integrableOn_affineAllChildPhysicalGaussianLikelihood V prior epsilon)
      hcoordinate_int
      (measurable_affineAllChildLiveSelectedProductWeight V prior epsilon)
  exact
    VPSP.N1AffineAllChildLiveMeasureCOV20260924.AffinePairAlignedNormalTubeCell.exact_live_measureCOV
      P prior epsilon hIntegral

end
end VPSP.N1AffinePairExactLiveCOVProducer20260924

#print axioms VPSP.N1AffinePairExactLiveCOVProducer20260924.integrableOn_affineAllChildPhysicalGaussianLikelihood
#print axioms VPSP.N1AffinePairExactLiveCOVProducer20260924.measurable_affineAllChildLiveSelectedProductWeight
#print axioms VPSP.N1AffinePairExactLiveCOVProducer20260924.affinePair_exact_live_measureCOV_of_coordinateIntegrable
