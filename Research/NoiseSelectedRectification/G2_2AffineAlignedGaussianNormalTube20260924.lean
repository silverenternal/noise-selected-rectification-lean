import Research.NoiseSelectedRectification.G2_2AffineAlignedPhysicalInverseCOV20260924

/-!
# Aligned affine Gaussian normal-tube composition

This module inserts the exact live physical inverse-COV identity on the
aligned first cell into its canonical same-child normal-tube charge consumer.
-/

namespace VPSP.G2_2AffineAlignedGaussianNormalTube20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSCanonicalComplementSuppression VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSCylindricalNormalDomain VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility VPSP.P2NSRSCanonicalSliceCharge
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.G2_2AffineCertifiedNormalTubeChargeClosure20260924
open VPSP.G2_2AffineSameCrossImageAreaCertificate20260924
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The exact aligned physical COV and exact same-child area certificate
compose without a caller-supplied COV equality. -/
theorem AffineAlignedFirstNormalTubeCell.lintegral_gaussianPhysical_le_normalConstant_mul_sliceCharge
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
    (normalWindow : Set (SourceNormal affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane)))
    (hwindow : MeasurableSet normalWindow)
    (hcylinder : IsCylindricalNormalDomain affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (P.R.A.allocation.anchored.center 0 : Plane) P.cell normalWindow)
    (normalEnvelope : SourceNormal affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane) → ℝ≥0∞)
    (baseWeight : SourceTangent affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane) → ℝ≥0∞)
    (henvelope : ∀ p ∈ normalWindow ×ˢ
      canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (P.R.A.allocation.anchored.center 0 : Plane) P.cell,
      frozenHaarPulledProductDensity
        (euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (P.R.A.allocation.anchored.center 0 : Plane))
        (affineAlignedLiveInverseCOVDensity P prior epsilon) p ≤
          normalEnvelope p.1 * baseWeight p.2)
    (hnormal : Measurable normalEnvelope) (hbase : Measurable baseWeight)
    (normalConstant : ℝ≥0∞)
    (hnormal_bound : ∫⁻ a in normalWindow, normalEnvelope a ∂volume ≤ normalConstant)
    (hweight : ∀ t ∈ affineBaseFootprint P.R.A P.cell 0,
      baseWeight t ≤ P.R.c 0) :
    ∫⁻ y in P.cell, affineAlignedPhysicalWeight P prior epsilon y ∂volume ≤
      normalConstant * sliceCharge q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape
        affineSheet_zeroFibre_nonempty affineSheetStratumDim 0 := by
  apply P.lintegral_cell_le_normalConstant_mul_sliceCharge
    (affineAlignedPhysicalWeight P prior epsilon)
    (affineAlignedLiveInverseCOVDensity P prior epsilon)
  · exact _root_.VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924.AffineAlignedFirstNormalTubeCell.lintegral_physicalWeight_eq_frozenHaar
        P prior coordinateWindow hcoordinateWindow htarget hagree hc1 epsilon
        hphysical_int hcoordinate_int hcoordinateCell hproductMeasurable
  · exact hwindow
  · exact hcylinder
  · exact henvelope
  · exact hnormal
  · exact hbase
  · exact hnormal_bound
  · exact hweight

end
end VPSP.G2_2AffineAlignedGaussianNormalTube20260924

#print axioms VPSP.G2_2AffineAlignedGaussianNormalTube20260924.AffineAlignedFirstNormalTubeCell.lintegral_gaussianPhysical_le_normalConstant_mul_sliceCharge
