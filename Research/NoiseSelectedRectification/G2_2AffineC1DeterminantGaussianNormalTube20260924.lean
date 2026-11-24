import Research.NoiseSelectedRectification.G2_2AffineAlignedGaussianNormalTube20260924
import Research.NoiseSelectedRectification.G2_2AffineAlignedFirstCylinderSaturation20260924
import Research.NoiseSelectedRectification.G2_2AffineC1AlignedFirstNormalTubeCell20260924
import Research.NoiseSelectedRectification.G2_2AffineAlignedLiveDensityDeterminantEnvelope20260924

/-!
# C1-aligned determinant Gaussian normal-tube consumer

This module composes the literal selected inverse-COV window, direct cylinder,
and determinant envelope on one unchanged `Q.P`.  The only density estimate
left to the caller is a finite bound for the determinant of that same selected
local inverse at the exact frozen-Haar preimages.
-/

namespace VPSP.G2_2AffineC1DeterminantGaussianNormalTube20260924

open MeasureTheory Set Metric
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSCanonicalComplementSuppression VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSSourceLocalNormalSectionEstimate VPSP.P2NSRSCanonicalSliceCharge
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924
open VPSP.G2_2AffineAlignedGaussianNormalTube20260924
open VPSP.G2_2AffineAlignedFirstCylinderSaturation20260924
open VPSP.G2_2AffineAlignedCoupledEnvelopeMiddleware20260924
open VPSP.G2_2AffineAlignedNormalWindowIntegral20260924
open VPSP.G2_2AffineC1AlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedLiveDensityDeterminantEnvelope20260924

noncomputable section

set_option maxHeartbeats 1200000

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- On the exact C1-refined cell, every structural normal-tube input is now
closed.  The displayed hypotheses are precisely the live determinant bound,
integrability, and measurability obligations which remain. -/
theorem AffineC1AlignedFirstNormalTubeCell.lintegral_gaussianPhysical_le_determinantConstant_mul_sliceCharge
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (Q : AffineC1AlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (H : ℝ≥0∞) (hH : H ≠ ⊤)
    (hdet : ∀ p ∈ alignedNormalWindow Q.P ×ˢ
      canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (Q.P.R.A.allocation.anchored.center 0 : Plane) Q.P.cell,
      affineAlignedLiveInverseDeterminant Q.P
        ((affineAlignedSelectedDerivativeEquiv Q.P).symm
          (WithLp.toLp 2 p)) ≤ H)
    (hphysical_int : IntegrableOn (fun z =>
      (prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight z) *
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z) Q.P.cell volume)
    (hcoordinate_int :
      let x : Plane := Q.P.R.A.allocation.anchored.center 0
      let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
      let Xi := euclideanRankSelectedProductCoordinateLocalInverse
        affineSheetNSRSSkeleton.forward hf x
      let e := euclideanRankSelectedProductDerivativeEquiv
        affineSheetNSRSSkeleton.forward hf x
      IntegrableOn (fun w => |(fderiv ℝ (fun v => Xi (e v)) w).det| *
        ((prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight (Xi (e w))) *
          residualGaussianLikelihood affineSheetNSRSSkeleton epsilon (Xi (e w))))
        (e ⁻¹' ((euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward hf x) ''
          Q.P.cell)) volume)
    (hcoordinateCell :
      let x : Plane := Q.P.R.A.allocation.anchored.center 0
      let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
      let e := euclideanRankSelectedProductDerivativeEquiv
        affineSheetNSRSSkeleton.forward hf x
      MeasurableSet (e ⁻¹' ((euclideanRankSelectedProductChart
        affineSheetNSRSSkeleton.forward hf x) '' Q.P.cell)))
    (hproductMeasurable : Measurable
      (frozenHaarPulledProductDensity
        (euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (Q.P.R.A.allocation.anchored.center 0 : Plane))
      (affineAlignedLiveInverseCOVDensity Q.P prior epsilon))) :
    ∫⁻ y in Q.P.cell, affineAlignedPhysicalWeight Q.P prior epsilon y ∂volume ≤
      ((affineAlignedLiveEnvelopeConstant Q.P prior H *
          (alignedEnvelopeBaseScale Q.P)⁻¹) *
        alignedNormalIntegralConstant Q.P) *
        sliceCharge q affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape
          affineSheet_zeroFibre_nonempty affineSheetStratumDim 0 := by
  have _hnormalConstantFinite :=
    affineAlignedLiveNormalIntegralConstant_ne_top Q.P prior H hH
  rcases Q.inverseCOV_window with ⟨hwindow, htarget, hagree, hc1⟩
  have henvelope :=
    affineAligned_liveDensity_productEnvelope_of_determinantBound
      Q.P prior hepsilon H hdet
  obtain ⟨hnormal, hbase⟩ :=
    affineAligned_liveEnvelope_measurable Q.P prior H
  exact
    _root_.VPSP.G2_2AffineAlignedGaussianNormalTube20260924.AffineAlignedFirstNormalTubeCell.lintegral_gaussianPhysical_le_normalConstant_mul_sliceCharge
      Q.P prior
      (ball
        (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (Q.P.R.A.allocation.anchored.center 0 : Plane)
          (Q.P.R.A.allocation.anchored.center 0 : Plane)) Q.inverseRadius)
      hwindow htarget hagree hc1 epsilon hphysical_int hcoordinate_int
      hcoordinateCell hproductMeasurable
      (alignedNormalWindow Q.P)
      (measurableSet_alignedNormalWindow Q.P)
      (_root_.VPSP.G2_2AffineAlignedFirstCylinderSaturation20260924.AffineAlignedFirstNormalTubeCell.cylindricalNormalDomain Q.P)
      (affineAlignedLiveNormalEnvelope Q.P prior H)
      (affineAlignedLiveBaseWeight Q.P)
      henvelope hnormal hbase
      ((affineAlignedLiveEnvelopeConstant Q.P prior H *
          (alignedEnvelopeBaseScale Q.P)⁻¹) *
        alignedNormalIntegralConstant Q.P)
      (lintegral_affineAlignedLiveNormalEnvelope_alignedNormalWindow_le
        Q.P prior H)
      (affineAlignedBaseWeight_le_retainedCoeff Q.P)

/-- The normal constant in the preceding direct consumer is finite whenever
the supplied literal determinant bound is finite. -/
theorem AffineC1AlignedFirstNormalTubeCell.determinantNormalConstant_ne_top
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (Q : AffineC1AlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (H : ℝ≥0∞) (hH : H ≠ ⊤) :
    (affineAlignedLiveEnvelopeConstant Q.P prior H *
      (alignedEnvelopeBaseScale Q.P)⁻¹) *
        alignedNormalIntegralConstant Q.P ≠ ⊤ :=
  affineAlignedLiveNormalIntegralConstant_ne_top Q.P prior H hH

end
end VPSP.G2_2AffineC1DeterminantGaussianNormalTube20260924

#print axioms VPSP.G2_2AffineC1DeterminantGaussianNormalTube20260924.AffineC1AlignedFirstNormalTubeCell.lintegral_gaussianPhysical_le_determinantConstant_mul_sliceCharge
#print axioms VPSP.G2_2AffineC1DeterminantGaussianNormalTube20260924.AffineC1AlignedFirstNormalTubeCell.determinantNormalConstant_ne_top
