import Research.NoiseSelectedRectification.N1AffineAllChildLiveMeasureCOV20260924
import Research.NoiseSelectedRectification.G2_2CoordinateCellExactPreimage20260923
import Research.NoiseSelectedRectification.G2_2CanonicalEuclideanCoordinateIdentification20260921
import Research.NoiseSelectedRectification.G2_2FrozenHaarGaussianDensityMatch20260923

/-!
# Analytic subset-COV producer for every affine child

The inverse-COV calculation depends only on the retained allocation, centre,
window and physical square.  This module reruns that calculation directly on
`AffineAlignedNormalTubeCOVData`; no canonical-child field is introduced and
no cell, map, density or measure is transported to a replacement object.

The parent physical and derivative-coordinate integrability hypotheses descend
to every selected preimage by set inclusion.  Measurability of the derivative
coordinate cell is obtained from the exact Euclidean/canonical preimage
identity and the same canonical cell certificate used by the inverse-COV
theorem.
-/

namespace VPSP.N1AffineAllChildIntegralSubsetCOVProducer20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineCertifiedNormalTubeChargeClosure20260924
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.G2_2CoordinateCellExactPreimage20260923
open VPSP.G2_2CanonicalEuclideanCoordinateIdentification20260921
open VPSP.N1AffineAllChildLiveMeasureCOV20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The canonical selected coordinate cell of a literal selected physical
preimage is exactly the corresponding intersection. -/
theorem canonicalOwnedCoordinateSubcell_physicalSubset
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q)
    (S : Set P.SelectedProductSpace) :
    canonicalOwnedCoordinateSubcell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (P.R.A.allocation.anchored.center 0 : Plane) (P.physicalSubset S) =
      P.selectedProductCell ∩ S := by
  let f := rankSelectedOrthogonalProductChart affineSheetNSRSSkeleton.forward
    (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
    (P.R.A.allocation.anchored.center 0 : Plane)
  have hleft := canonicalOwnedCoordinateSubcell_eq_rankSelectedChart_image
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    (P.R.A.allocation.anchored.center 0 : Plane) (P.physicalSubset S)
  have hright := canonicalOwnedCoordinateSubcell_eq_rankSelectedChart_image
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    (P.R.A.allocation.anchored.center 0 : Plane) P.cell
  have himage : f '' (P.cell ∩ f ⁻¹' S) = f '' P.cell ∩ S := by
    ext p
    constructor
    · rintro ⟨z, ⟨hzcell, hzS⟩, rfl⟩
      exact ⟨⟨z, hzcell, rfl⟩, hzS⟩
    · rintro ⟨⟨z, hzcell, rfl⟩, hzS⟩
      exact ⟨z, ⟨hzcell, hzS⟩, rfl⟩
  calc
    canonicalOwnedCoordinateSubcell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (P.R.A.allocation.anchored.center 0 : Plane) (P.physicalSubset S) =
      f '' (P.cell ∩ f ⁻¹' S) := by
        simpa only [f, AffineAlignedNormalTubeCOVData.physicalSubset,
          AffineAlignedNormalTubeCOVData.physicalToSelected] using hleft
    _ = f '' P.cell ∩ S := himage
    _ = P.selectedProductCell ∩ S := by
      exact congrArg (fun C => C ∩ S) (by simpa only [f] using hright.symm)

/-- The real inverse-COV producer on the child-independent data.  Its output
is precisely the proposition consumed by the registered all-child measure-COV
interface. -/
theorem AffineAlignedNormalTubeCOVData.hasIntegralSubsetCOV
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q)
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
    (hproductMeasurable : Measurable (P.liveSelectedProductWeight prior epsilon)) :
    HasAffineAllChildIntegralSubsetCOV P prior epsilon := by
  intro S hS
  let B := P.physicalSubset S
  have hB : MeasurableSet B :=
    P.cell_measurable.inter (hS.preimage P.measurable_physicalToSelected)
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
  have hphysicalB := hphysical_int.mono_set (show B ⊆ P.cell from inter_subset_left)
  have hcoordinateB := hcoordinate_int.mono_set
    (Set.preimage_mono (Set.image_mono (show B ⊆ P.cell from inter_subset_left)))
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
  have hcoordinateBMeasurable :
      let x : Plane := P.R.A.allocation.anchored.center 0
      let hf : ContDiff ℝ 1 affineSheetNSRSSkeleton.forward :=
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
      let chart := euclideanRankSelectedProductChart
        affineSheetNSRSSkeleton.forward hf x
      let e := euclideanRankSelectedProductDerivativeEquiv
        affineSheetNSRSSkeleton.forward hf x
      MeasurableSet (e ⁻¹' (chart '' B)) := by
    dsimp only
    rw [euclideanCoordinateCell_eq_preimage_canonicalOwnedCoordinateSubcell]
    exact hproductB.preimage
      ((WithLp.prod_continuous_ofLp 2 _ _).measurable.comp
        (euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (P.R.A.allocation.anchored.center 0 : Plane)).continuous.measurable)
  have hcov := lintegral_refinedSubcell_gaussianPhysical_eq_frozenHaarProduct
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility prior
    (P.R.A.allocation.anchored.center 0 : Plane) B hB hsource
    window hwindowB htarget hagree hc1 epsilon hphysicalB hcoordinateB
    hcoordinateBMeasurable hproductB hproductMeasurable
  rw [show canonicalOwnedCoordinateSubcell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (P.R.A.allocation.anchored.center 0 : Plane) B =
      P.selectedProductCell ∩ S by
    simpa only [B] using canonicalOwnedCoordinateSubcell_physicalSubset P S] at hcov
  exact hcov

end
end VPSP.N1AffineAllChildIntegralSubsetCOVProducer20260924

#print axioms VPSP.N1AffineAllChildIntegralSubsetCOVProducer20260924.canonicalOwnedCoordinateSubcell_physicalSubset
#print axioms VPSP.N1AffineAllChildIntegralSubsetCOVProducer20260924.AffineAlignedNormalTubeCOVData.hasIntegralSubsetCOV
