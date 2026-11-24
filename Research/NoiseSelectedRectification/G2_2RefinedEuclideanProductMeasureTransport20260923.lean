import Research.NoiseSelectedRectification.G2_2GaussianPhysicalCoordinateMass20260921
import Research.NoiseSelectedRectification.G2_2EuclideanCoordinateProductPullback20260921
import Research.NoiseSelectedRectification.G2_2EuclideanCanonicalCoordinateTransition20260921

/-!
# Explicit product-measure transport for a refined Gaussian COV cell

This is the concrete G2-2 composition point.  The Euclidean inverse-COV
formula and the canonical normal×tangent formula are joined only by an
explicit restricted-pushforward certificate and an on-cell density identity.
The preceding coordinate-transition theorem identifies the two *sets*, but is
not used to manufacture either measure premise.
-/

namespace VPSP.G2_2RefinedEuclideanProductMeasureTransport20260923

open MeasureTheory Set
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSPhysicalBaseIncidence VPSP.P2NSRSCylindricalNormalDomain
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalSliceCharge VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G2_2GaussianPhysicalCoordinateMass20260921
open VPSP.G2_2EuclideanCoordinateProductPullback20260921

noncomputable section

/-- A refined C¹ inverse-COV Gaussian identity becomes the canonical product
mass identity when a chosen transport has the stated restricted pushforward.
`hpushforward` is a genuine measure-level obligation; it is intentionally not
derived from `withLpOfLp_euclideanInverse_preimage_image_eq_canonicalOwnedCoordinateSubcell`. -/
theorem lintegral_refinedSubcell_gaussianPhysical_eq_canonicalProduct_of_restricted_pushforward
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {priorMeasure : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data priorMeasure)
    (x : NSRSAmbient d) (cell : Set (NSRSAmbient d))
    (hcell : MeasurableSet cell)
    (hsource : cell ⊆
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).source)
    (window : Set (WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)))
    (hwindow : ∀ z ∈ cell,
      euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x z ∈ window)
    (htarget : window ⊆
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).target)
    (hagree : ∀ q ∈ window,
      euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x q =
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm q)
    (hc1 : ∀ q ∈ window, ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q)
    (epsilon : ℝ)
    (hphysical_int : IntegrableOn (fun z =>
      (prior.normalizingConstant * data.gaussianWeight z) *
        residualGaussianLikelihood data epsilon z) cell volume)
    (hcoordinate_int :
      let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x
      let e := euclideanRankSelectedProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x
      IntegrableOn (fun w =>
        |(fderiv ℝ (fun v => Xi (e v)) w).det| *
          ((prior.normalizingConstant * data.gaussianWeight (Xi (e w))) *
            residualGaussianLikelihood data epsilon (Xi (e w))))
        (e ⁻¹' ((euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x) '' cell)) volume)
    {normalMeasure : Measure (SourceNormal data x)}
    {tangentMeasure : Measure (SourceTangent data x)}
    [SFinite normalMeasure] [SFinite tangentMeasure]
    (transport : NSRSAmbient d → SourceNormal data x × SourceTangent data x)
    (coordinateWeight : SourceNormal data x × SourceTangent data x → ℝ≥0∞)
    (hcoordinateCell : MeasurableSet
      ((euclideanRankSelectedProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x) ⁻¹'
        ((euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x) '' cell)))
    (htransport : Measurable transport)
    (hcoordinateWeight : Measurable coordinateWeight)
    (hpushforward :
      Measure.map transport (volume.restrict
        ((euclideanRankSelectedProductDerivativeEquiv data.forward
          (hclean.1.of_le (by norm_num)) x) ⁻¹'
          ((euclideanRankSelectedProductChart data.forward
            (hclean.1.of_le (by norm_num)) x) '' cell))) =
        (normalMeasure.prod tangentMeasure).restrict
          (canonicalOwnedCoordinateSubcell data hclean x cell))
    (hweight : ∀ w ∈
      ((euclideanRankSelectedProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x) ⁻¹'
        ((euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x) '' cell)),
      ENNReal.ofReal
        (|(fderiv ℝ (fun v =>
          (euclideanRankSelectedProductCoordinateLocalInverse data.forward
            (hclean.1.of_le (by norm_num)) x)
            ((euclideanRankSelectedProductDerivativeEquiv data.forward
              (hclean.1.of_le (by norm_num)) x) v)) w).det| *
          ((prior.normalizingConstant * data.gaussianWeight
            ((euclideanRankSelectedProductCoordinateLocalInverse data.forward
              (hclean.1.of_le (by norm_num)) x)
              ((euclideanRankSelectedProductDerivativeEquiv data.forward
                (hclean.1.of_le (by norm_num)) x) w))) *
            residualGaussianLikelihood data epsilon
              ((euclideanRankSelectedProductCoordinateLocalInverse data.forward
                (hclean.1.of_le (by norm_num)) x)
                ((euclideanRankSelectedProductDerivativeEquiv data.forward
                  (hclean.1.of_le (by norm_num)) x) w)))) =
        coordinateWeight (transport w)) :
    ∫⁻ y in cell, ENNReal.ofReal
      ((prior.normalizingConstant * data.gaussianWeight y) *
        residualGaussianLikelihood data epsilon y) ∂volume =
      ∫⁻ p in canonicalOwnedCoordinateSubcell data hclean x cell,
        coordinateWeight p ∂(normalMeasure.prod tangentMeasure) := by
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let coordinateCell := e ⁻¹' ((euclideanRankSelectedProductChart data.forward
    (hclean.1.of_le (by norm_num)) x) '' cell)
  let euclideanWeight : NSRSAmbient d → ℝ≥0∞ := fun w => ENNReal.ofReal
    (|(fderiv ℝ (fun v => Xi (e v)) w).det| *
      ((prior.normalizingConstant * data.gaussianWeight (Xi (e w))) *
        residualGaussianLikelihood data epsilon (Xi (e w))))
  have hCOV := lintegral_refinedSubcell_gaussianPhysical_eq_coordinate
    hclean prior x cell hcell hsource window hwindow htarget hagree hc1 epsilon
      hphysical_int hcoordinate_int
  have hproduct := lintegral_euclideanCoordinate_eq_normalTangentProduct_of_map_restrict_eq
    volume normalMeasure tangentMeasure coordinateCell
      (canonicalOwnedCoordinateSubcell data hclean x cell) transport euclideanWeight
      coordinateWeight (by simpa [coordinateCell, e] using hcoordinateCell)
      htransport hcoordinateWeight (by simpa [coordinateCell, e] using hpushforward)
      (by simpa [coordinateCell, euclideanWeight, Xi, e] using hweight)
  exact hCOV.trans (by simpa [coordinateCell, euclideanWeight, Xi, e] using hproduct)

end
end VPSP.G2_2RefinedEuclideanProductMeasureTransport20260923

#print axioms VPSP.G2_2RefinedEuclideanProductMeasureTransport20260923.lintegral_refinedSubcell_gaussianPhysical_eq_canonicalProduct_of_restricted_pushforward
