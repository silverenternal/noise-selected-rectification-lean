import Research.NoiseSelectedRectification.G2_2AffineAlignedGaussianNormalTube20260924
import Research.NoiseSelectedRectification.G2_2AffineAlignedFirstCylinderSaturation20260924
import Research.NoiseSelectedRectification.G2_2AffineAlignedCoupledProjectedWindowHandoff20260924
import Research.NoiseSelectedRectification.G2_2AffineC1AlignedFirstNormalTubeCell20260924

/-!
# Coupled Gaussian consumer on the literal aligned cell

This module closes the cylinder, projected-window, envelope-measurability,
normal-integral, and retained base-weight interfaces of the aligned physical
normal-tube theorem.  Its sole density input is the exact live-to-coupled
pointwise comparison on the same product domain.
-/

namespace VPSP.G2_2AffineAlignedCoupledGaussianConsumer20260924

open MeasureTheory Set Metric
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSCanonicalComplementSuppression VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSSourceLocalNormalSectionEstimate VPSP.P2NSRSCanonicalSliceCharge
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.P2AffineSheetGeometry
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924
open VPSP.G2_2AffineAlignedGaussianNormalTube20260924
open VPSP.G2_2AffineAlignedFirstCylinderSaturation20260924
open VPSP.G2_2AffineAlignedCoupledEnvelopeMiddleware20260924
open VPSP.G2_2AffineAlignedCoupledProjectedWindowHandoff20260924
open VPSP.G2_2AffineCoupledNormalEnvelope20260923
open VPSP.G2_2AffineC1AlignedFirstNormalTubeCell20260924

noncomputable section

set_option maxHeartbeats 1200000

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane
abbrev AffineLine := VPSP.G2_2AffineSheetSkeleton20260923.Line

/-- All normal-tube interfaces after physical inverse-COV are closed on the
same aligned cell.  The remaining density premise mentions the literal live
inverse-COV density and the literal projected cylinder domain. -/
theorem AffineAlignedFirstNormalTubeCell.lintegral_gaussianPhysical_le_projectedCoupledConstant_mul_sliceCharge
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (coordinateWindow : Set (WithLp 2
      ((fderiv ℝ affineSheetNSRSSkeleton.forward
        (P.R.A.allocation.anchored.center 0 : Plane)).toLinearMap.range ×
       (fderiv ℝ (derivativeRangeResidual affineSheetNSRSSkeleton.forward
        (P.R.A.allocation.anchored.center 0 : Plane))
        (P.R.A.allocation.anchored.center 0 : Plane)).toLinearMap.ker)))
    (hcoordinateWindow : ∀ z ∈ P.cell,
      euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane) z ∈ coordinateWindow)
    (htarget : coordinateWindow ⊆
      (euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane)).target)
    (hagree : ∀ z ∈ coordinateWindow,
      euclideanRankSelectedProductCoordinateLocalInverse
        affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane) z =
      (euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane)).symm z)
    (hc1 : ∀ z ∈ coordinateWindow, ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse
        affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane)) z)
    (epsilon : ℝ)
    (hphysical_int : IntegrableOn (fun z =>
      (prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight z) *
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z) P.cell volume)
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
        (e ⁻¹' ((euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward hf x) ''
          P.cell)) volume)
    (hcoordinateCell :
      let x : Plane := P.R.A.allocation.anchored.center 0
      let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
      let e := euclideanRankSelectedProductDerivativeEquiv
        affineSheetNSRSSkeleton.forward hf x
      MeasurableSet (e ⁻¹' ((euclideanRankSelectedProductChart
        affineSheetNSRSSkeleton.forward hf x) '' P.cell)))
    (hproductMeasurable : Measurable
      (frozenHaarPulledProductDensity
        (euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (P.R.A.allocation.anchored.center 0 : Plane))
        (affineAlignedLiveInverseCOVDensity P prior epsilon)))
    (hlive : ∀ p ∈ alignedNormalWindow P ×ˢ
      canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (P.R.A.allocation.anchored.center 0 : Plane) P.cell,
      frozenHaarPulledProductDensity
        (euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (P.R.A.allocation.anchored.center 0 : Plane))
        (affineAlignedLiveInverseCOVDensity P prior epsilon) p ≤
        affineCoupledDensity (lineToScalar (p.1 : AffineLine))
          (planeToPair (p.2 : Plane)).1) :
    ∫⁻ y in P.cell, affineAlignedPhysicalWeight P prior epsilon y ∂volume ≤
      affineAlignedProjectedCoupledNormalConstant P *
        sliceCharge q affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape
          affineSheet_zeroFibre_nonempty affineSheetStratumDim 0 := by
  obtain ⟨henvelope, hnormal, hbase, hweight⟩ :=
    affineAligned_coupledEnvelope_certificate P
      (affineAlignedLiveInverseCOVDensity P prior epsilon)
      (alignedNormalWindow P) hlive
  exact _root_.VPSP.G2_2AffineAlignedGaussianNormalTube20260924.AffineAlignedFirstNormalTubeCell.lintegral_gaussianPhysical_le_normalConstant_mul_sliceCharge P prior
    coordinateWindow hcoordinateWindow htarget hagree hc1 epsilon
    hphysical_int hcoordinate_int hcoordinateCell hproductMeasurable
    (alignedNormalWindow P)
    (VPSP.G2_2AffineAlignedNormalWindowIntegral20260924.measurableSet_alignedNormalWindow P)
    (_root_.VPSP.G2_2AffineAlignedFirstCylinderSaturation20260924.AffineAlignedFirstNormalTubeCell.cylindricalNormalDomain P)
    (affineAlignedNormalEnvelope P) (affineAlignedBaseWeight P)
    henvelope hnormal hbase
    (affineAlignedProjectedCoupledNormalConstant P)
    (lintegral_affineAlignedNormalEnvelope_alignedNormalWindow_le P)
    hweight

/-- The C1-refined aligned cell supplies the inverse-agreement window
internally.  Cylinder, projected normal integral, envelope measurability and
base charge are also discharged, leaving only integrability/measurability and
the exact live-density comparison. -/
theorem AffineC1AlignedFirstNormalTubeCell.lintegral_gaussianPhysical_le_projectedCoupledConstant_mul_sliceCharge
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (Q : AffineC1AlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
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
        (affineAlignedLiveInverseCOVDensity Q.P prior epsilon)))
    (hlive : ∀ p ∈ alignedNormalWindow Q.P ×ˢ
      canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (Q.P.R.A.allocation.anchored.center 0 : Plane) Q.P.cell,
      frozenHaarPulledProductDensity
        (euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (Q.P.R.A.allocation.anchored.center 0 : Plane))
        (affineAlignedLiveInverseCOVDensity Q.P prior epsilon) p ≤
        affineCoupledDensity (lineToScalar (p.1 : AffineLine))
          (planeToPair (p.2 : Plane)).1) :
    ∫⁻ y in Q.P.cell, affineAlignedPhysicalWeight Q.P prior epsilon y ∂volume ≤
      affineAlignedProjectedCoupledNormalConstant Q.P *
        sliceCharge q affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape
          affineSheet_zeroFibre_nonempty affineSheetStratumDim 0 := by
  rcases Q.inverseCOV_window with ⟨hwindow, htarget, hagree, hc1⟩
  exact AffineAlignedFirstNormalTubeCell.lintegral_gaussianPhysical_le_projectedCoupledConstant_mul_sliceCharge
    Q.P prior
    (ball
      (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (Q.P.R.A.allocation.anchored.center 0 : Plane)
        (Q.P.R.A.allocation.anchored.center 0 : Plane)) Q.inverseRadius)
    hwindow htarget hagree hc1 epsilon hphysical_int hcoordinate_int
    hcoordinateCell hproductMeasurable hlive

end
end VPSP.G2_2AffineAlignedCoupledGaussianConsumer20260924

#print axioms VPSP.G2_2AffineAlignedCoupledGaussianConsumer20260924.AffineAlignedFirstNormalTubeCell.lintegral_gaussianPhysical_le_projectedCoupledConstant_mul_sliceCharge
#print axioms VPSP.G2_2AffineAlignedCoupledGaussianConsumer20260924.AffineC1AlignedFirstNormalTubeCell.lintegral_gaussianPhysical_le_projectedCoupledConstant_mul_sliceCharge
