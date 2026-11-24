import Research.NoiseSelectedRectification.G2_2AffineAlignedPhysicalInverseCOV20260924
import Research.NoiseSelectedRectification.G2_2AffineSameCrossImageAreaCertificate20260924

/-!
# Aligned affine Gaussian bound retaining the same cross-image

The existing aligned consumer weakens its base-footprint estimate to a whole
canonical-child charge.  That is convenient locally but loses the one-use
`(anchored, canonical)` incidence needed for global reassembly.  This module
retains the sharper weighted area of the exact `(0,0)` cross-image through the
same COV, cylinder, and product-envelope calculation.
-/

namespace VPSP.G2_2AffineAlignedGaussianSameCrossImage20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSCanonicalComplementSuppression VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSCylindricalNormalDomain VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924
open VPSP.G2_2AffineCertifiedNormalTubeChargeClosure20260924
open VPSP.G2_2AffineSameCrossImageAreaCertificate20260924
open VPSP.G2_2AffineBaseFootprintAreaChargeMiddleware20260924
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The aligned local normal-tube estimate before replacing its exact
cross-image by the coarser canonical-child charge. -/
theorem AffineAlignedFirstNormalTubeCell.lintegral_gaussianPhysical_le_normalConstant_mul_sameCrossImage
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
      normalConstant * (P.R.c 0 * Measure.euclideanHausdorffMeasure 1
        (affineJointImage P.R.A hnonescape affineSheet_zeroFibre_nonempty (0, 0))) := by
  have hCOV :=
    _root_.VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924.AffineAlignedFirstNormalTubeCell.lintegral_physicalWeight_eq_frozenHaar
      P prior coordinateWindow hcoordinateWindow htarget hagree hc1 epsilon
      hphysical_int hcoordinate_int hcoordinateCell hproductMeasurable
  rw [hCOV]
  letI : FiniteDimensional ℝ (SourceNormal affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane)) :=
    LinearMap.finiteDimensional_range
      (fderiv ℝ affineSheetNSRSSkeleton.forward
        (P.R.A.allocation.anchored.center 0 : Plane)).toLinearMap
  letI : FiniteDimensional ℝ (SourceTangent affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane)) :=
    Submodule.finiteDimensional_of_le le_top
  letI : SigmaFinite (volume : Measure (SourceNormal affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane))) :=
    inferInstance
  letI : SigmaFinite (volume : Measure (SourceTangent affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane))) :=
    inferInstance
  letI : SFinite (volume : Measure (SourceNormal affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane))) :=
    inferInstance
  letI : SFinite (volume : Measure (SourceTangent affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane))) :=
    inferInstance
  letI : SFinite (volume : Measure (SourceNormal affineSheetNSRSSkeleton
      (affineAnchoredStratumCenter P.R.A 0 : Plane))) :=
    inferInstance
  letI : SFinite (volume : Measure (SourceTangent affineSheetNSRSSkeleton
      (affineAnchoredStratumCenter P.R.A 0 : Plane))) :=
    inferInstance
  calc
    (∫⁻ p in canonicalOwnedCoordinateSubcell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (P.R.A.allocation.anchored.center 0 : Plane) P.cell,
        frozenHaarPulledProductDensity
          (euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
            (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
            (P.R.A.allocation.anchored.center 0 : Plane))
          (affineAlignedLiveInverseCOVDensity P prior epsilon) p ∂
          ((volume : Measure (SourceNormal affineSheetNSRSSkeleton
            (P.R.A.allocation.anchored.center 0 : Plane))).prod volume)) ≤
      (∫⁻ a in normalWindow, normalEnvelope a ∂volume) *
        (∫⁻ t in canonicalOwnedBaseFootprint affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          (P.R.A.allocation.anchored.center 0 : Plane) P.cell,
          baseWeight t ∂volume) :=
      @VPSP.P2NSRSCylindricalNormalDomain.IsCylindricalNormalDomain.lintegral_canonicalOwnedCoordinateSubcell_le_normalWindow_baseFootprint_of_cylindrical
        _ _ _ _ affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership ()
        (affineAnchoredStratumCenter P.R.A 0) P.covRadius P.covShift
        P.window.criterion.canonical P.cell P.cell_measurable P.cell_subset_localSource
        (volume : Measure (SourceNormal affineSheetNSRSSkeleton
          (affineAnchoredStratumCenter P.R.A 0 : Plane)))
        (volume : Measure (SourceTangent affineSheetNSRSSkeleton
          (affineAnchoredStratumCenter P.R.A 0 : Plane)))
        inferInstance inferInstance normalWindow hwindow hcylinder
        (frozenHaarPulledProductDensity
          (euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
            (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
            (P.R.A.allocation.anchored.center 0 : Plane))
          (affineAlignedLiveInverseCOVDensity P prior epsilon))
        normalEnvelope baseWeight henvelope hnormal hbase
    _ ≤ normalConstant * (P.R.c 0 * Measure.euclideanHausdorffMeasure 1
          (affineJointImage P.R.A hnonescape affineSheet_zeroFibre_nonempty (0, 0))) := by
      apply mul_le_mul hnormal_bound
      · exact lintegral_affineSelected_baseFootprint_le_crossImage_of_area
          (affineAnchoredStratumCenter P.R.A 0) P.cell P.R.A hnonescape
          affineSheet_zeroFibre_nonempty 0 0 (P.R.c 0) baseWeight hweight
          (volume_affineBaseFootprint_le_same_crossImage P.R.A hnonescape
            affineSheet_zeroFibre_nonempty P.cell 0 0 P.areaCertificate)
      · exact bot_le
      · exact bot_le

end
end VPSP.G2_2AffineAlignedGaussianSameCrossImage20260924

#print axioms VPSP.G2_2AffineAlignedGaussianSameCrossImage20260924.AffineAlignedFirstNormalTubeCell.lintegral_gaussianPhysical_le_normalConstant_mul_sameCrossImage
