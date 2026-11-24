import Research.NoiseSelectedRectification.N1AffineSelectedSubsetIntegrabilityInheritance20260924
import Research.NoiseSelectedRectification.G2_2FrozenHaarGaussianDensityMatch20260923

/-!
# Subsetwise affine selected inverse-COV producer

The parent inverse-COV hypotheses are inherited by every physical preimage of
a measurable selected-product set.  Applying the existing generic refined COV
theorem to that literal child gives the required subsetwise mass identity.
-/

namespace VPSP.N1AffineSelectedSubsetCOVProducer20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCanonicalPhysicalRegion VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineCertifiedNormalTubeChargeClosure20260924
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.N1AffineTranslatedRawLiveSelectedBridge20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineSelectedSubsetCoordinateIdentity20260924
open VPSP.N1AffineSelectedSubsetIntegrabilityInheritance20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- Every measurable selected-product subset inherits the exact live
inverse-COV mass identity from the parent aligned cell. -/
theorem lintegral_affineAlignedPhysicalSubset_eq_liveSelected_inter
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (window : Set (WithLp 2
      ((fderiv ℝ affineSheetNSRSSkeleton.forward
        (P.R.A.allocation.anchored.center 0 : Plane)).toLinearMap.range ×
       (fderiv ℝ (derivativeRangeResidual affineSheetNSRSSkeleton.forward
        (P.R.A.allocation.anchored.center 0 : Plane))
        (P.R.A.allocation.anchored.center 0 : Plane)).toLinearMap.ker)))
    (hwindow : ∀ z ∈ P.cell,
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
        (e ⁻¹' ((euclideanRankSelectedProductChart
          affineSheetNSRSSkeleton.forward hf x) '' P.cell)) volume)
    (hcoordinateCell :
      let x : Plane := P.R.A.allocation.anchored.center 0
      let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
      let e := euclideanRankSelectedProductDerivativeEquiv
        affineSheetNSRSSkeleton.forward hf x
      MeasurableSet (e ⁻¹' ((euclideanRankSelectedProductChart
        affineSheetNSRSSkeleton.forward hf x) '' P.cell)))
    (hproductMeasurable : Measurable
      (affineAlignedLiveSelectedProductWeight P prior epsilon))
    (hmapMeasurable : Measurable (affineAlignedPhysicalToSelectedProduct P))
    (S : Set (AffineAlignedSelectedProductSpace P)) (hS : MeasurableSet S) :
    (∫⁻ z in affineAlignedPhysicalSubset P S,
      affineAlignedPhysicalWeight P prior epsilon z ∂volume) =
      ∫⁻ p in affineAlignedSelectedProductCell P ∩ S,
        affineAlignedLiveSelectedProductWeight P prior epsilon p ∂
          ((volume : Measure (SourceNormal affineSheetNSRSSkeleton
            (P.R.A.allocation.anchored.center 0 : Plane))).prod volume) := by
  let B := affineAlignedPhysicalSubset P S
  have hB : MeasurableSet B :=
    measurableSet_affineAlignedPhysicalSubset P hmapMeasurable hS
  have hsource : B ⊆
      (euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane)).source := by
    intro z hz
    exact P.window.criterion.square_subset_selectedSource hz.1
  have hwindowB : ∀ z ∈ B,
      euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane) z ∈ window := by
    intro z hz
    exact hwindow z hz.1
  have hintegrability :=
    VPSP.N1AffineSelectedSubsetIntegrabilityInheritance20260924.AffineAlignedFirstNormalTubeCell.selectedSubset_integrability
      P prior epsilon S hphysical_int hcoordinate_int
  have hphysicalB := hintegrability.1
  have hcoordinateB := hintegrability.2
  have hcoordinateCellB :=
    measurableSet_affineAlignedSubset_derivativeCoordinateCell P hS hcoordinateCell
  have hproductB : MeasurableSet
      (canonicalOwnedCoordinateSubcell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (P.R.A.allocation.anchored.center 0 : Plane) B) := by
    exact measurableSet_canonicalOwnedCoordinateSubcell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership ()
      (affineAnchoredStratumCenter P.R.A 0) P.covRadius P.covShift
      P.window.criterion.canonical hB
      (fun z hz => P.cell_subset_localSource hz.1)
  have hcov := lintegral_refinedSubcell_gaussianPhysical_eq_frozenHaarProduct
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility prior
    (P.R.A.allocation.anchored.center 0 : Plane) B hB hsource
    window hwindowB htarget hagree hc1 epsilon hphysicalB hcoordinateB
    hcoordinateCellB hproductB hproductMeasurable
  rw [show canonicalOwnedCoordinateSubcell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (P.R.A.allocation.anchored.center 0 : Plane) B =
      affineAlignedSelectedProductCell P ∩ S by
    simpa only [B] using
      canonicalOwnedCoordinateSubcell_affineAlignedPhysicalSubset P S] at hcov
  exact hcov

end
end VPSP.N1AffineSelectedSubsetCOVProducer20260924

#print axioms VPSP.N1AffineSelectedSubsetCOVProducer20260924.lintegral_affineAlignedPhysicalSubset_eq_liveSelected_inter
