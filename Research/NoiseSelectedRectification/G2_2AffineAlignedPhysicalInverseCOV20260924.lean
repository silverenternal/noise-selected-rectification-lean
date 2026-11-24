import Research.NoiseSelectedRectification.G2_2AffineAlignedFirstNormalTubeCell20260924

/-!
# Physical inverse-COV on the aligned affine first cell

The aligned first canonical cell already retains the literal measurable
physical square, its selected-chart source containment, and its canonical
owned-COV certificate.  This module applies the existing live Euclidean
inverse-COV theorem on that exact cell and derives the product-subcell
measurability premise from the retained certificate.

The inverse agreement/C1 window, integrability, Euclidean pullback
measurability, and live-density measurability remain explicit.  No global raw
seed or explicit-global allocation is substituted for the selected local
inverse density.
-/

namespace VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.G2_2AffineCertifiedNormalTubeChargeClosure20260924
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The literal physical Gaussian-likelihood density on an aligned first
cell.  The definition is independent of the cell set, but its `P` parameter
fixes the exact affine skeleton used by the downstream interface. -/
abbrev affineAlignedPhysicalWeight
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (_P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (y : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal ((prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight y) *
    residualGaussianLikelihood affineSheetNSRSSkeleton epsilon y)

/-- The live inverse-Jacobian density selected at the exact anchored centre of
an aligned first cell.  This is the `rho` occurring in the frozen-Haar COV
consumer; it is not the synthetic global raw seed. -/
abbrev affineAlignedLiveInverseCOVDensity
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (w : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal
    (|(fderiv ℝ (fun v =>
        euclideanRankSelectedProductCoordinateLocalInverse affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (P.R.A.allocation.anchored.center 0 : Plane)
          ((euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
            (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
            (P.R.A.allocation.anchored.center 0 : Plane)) v)) w).det| *
      ((prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight
        (euclideanRankSelectedProductCoordinateLocalInverse affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (P.R.A.allocation.anchored.center 0 : Plane)
          ((euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
            (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
            (P.R.A.allocation.anchored.center 0 : Plane)) w))) *
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon
          (euclideanRankSelectedProductCoordinateLocalInverse affineSheetNSRSSkeleton.forward
            (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
            (P.R.A.allocation.anchored.center 0 : Plane)
            ((euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
              (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
              (P.R.A.allocation.anchored.center 0 : Plane)) w))))

/-- The retained selected square has the exact physical inverse-COV equality
consumed by the aligned normal-tube theorem.  Every cell, centre, coordinate,
measure, and density in the conclusion is the corresponding literal object
stored by `P`. -/
theorem AffineAlignedFirstNormalTubeCell.lintegral_physicalWeight_eq_frozenHaar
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
        (affineAlignedLiveInverseCOVDensity P prior epsilon))) :
    ∫⁻ y in P.cell, affineAlignedPhysicalWeight P prior epsilon y ∂volume =
      ∫⁻ p in canonicalOwnedCoordinateSubcell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (P.R.A.allocation.anchored.center 0 : Plane) P.cell,
        frozenHaarPulledProductDensity
          (euclideanRankSelectedProductDerivativeEquiv affineSheetNSRSSkeleton.forward
            (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
            (P.R.A.allocation.anchored.center 0 : Plane))
          (affineAlignedLiveInverseCOVDensity P prior epsilon) p ∂
        ((volume : Measure (SourceNormal affineSheetNSRSSkeleton
          (P.R.A.allocation.anchored.center 0 : Plane))).prod volume) := by
  have hproductCell : MeasurableSet
      (canonicalOwnedCoordinateSubcell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (P.R.A.allocation.anchored.center 0 : Plane) P.cell) := by
    exact measurableSet_canonicalOwnedCoordinateSubcell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership ()
      (affineAnchoredStratumCenter P.R.A 0) P.covRadius P.covShift
      P.window.criterion.canonical P.cell_measurable P.cell_subset_localSource
  simpa only [affineAlignedPhysicalWeight, affineAlignedLiveInverseCOVDensity] using
    (lintegral_refinedSubcell_gaussianPhysical_eq_frozenHaarProduct
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility prior
      (P.R.A.allocation.anchored.center 0 : Plane) P.cell P.cell_measurable
      P.window.criterion.square_subset_selectedSource window hwindow htarget hagree hc1
      epsilon hphysical_int hcoordinate_int hcoordinateCell hproductCell
      (by simpa only [affineAlignedLiveInverseCOVDensity] using hproductMeasurable))

end
end VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924

#print axioms VPSP.G2_2AffineAlignedPhysicalInverseCOV20260924.AffineAlignedFirstNormalTubeCell.lintegral_physicalWeight_eq_frozenHaar
