import Research.NoiseSelectedRectification.G2_2CoordinateCellExactPreimage20260923
import Research.NoiseSelectedRectification.G2_2NonlinearProductDisintegrationInterface20260923
import Research.NoiseSelectedRectification.G2_2GaussianPhysicalCoordinateMass20260921

/-!
# Refined G2-2 Gaussian COV composed with a global weighted product transport

The exact source-preimage theorem turns the existing canonical coordinate
subcell into a literal preimage of the explicit map
`w ↦ WithLp.ofLp (e w)`.  Thus a *global*, explicitly Jacobian/RN-weighted
pushforward can be restricted to that cell.  This theorem does not produce the
global pushforward, nor does it identify its density with a normal/tangent
product density: both remain displayed hypotheses.
-/

namespace VPSP.G2_2RefinedGlobalWeightedCOVComposition20260923

open MeasureTheory Set
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSLocalCOVCell VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSPhysicalBaseIncidence VPSP.P2NSRSCylindricalNormalDomain
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalSliceCharge VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G2_2GaussianPhysicalCoordinateMass20260921
open VPSP.G2_2CoordinateCellExactPreimage20260923
open VPSP.G2_2NonlinearProductDisintegrationInterface20260923

noncomputable section

/-- A local refined inverse-COV Gaussian mass is a canonical product integral
when the explicit Euclidean-to-canonical map has a certified **global**
weighted pushforward.  The source factor `J` is the full Jacobian/RN density;
the on-cell equation `hfactor` is where it is matched to the inverse-COV
Jacobian and the desired product integrand. -/
theorem lintegral_refinedSubcell_gaussianPhysical_eq_canonicalProduct_of_global_weighted_COV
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
    (J : NSRSAmbient d → ℝ≥0∞)
    (productWeight : SourceNormal data x × SourceTangent data x → ℝ≥0∞)
    (hcoordinateCell : MeasurableSet
      ((euclideanRankSelectedProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x) ⁻¹'
        ((euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x) '' cell)))
    (hproductCell : MeasurableSet (canonicalOwnedCoordinateSubcell data hclean x cell))
    (hJ : Measurable J) (hproductWeight : Measurable productWeight)
    (hglobal :
      Measure.map (fun w : NSRSAmbient d => WithLp.ofLp
        ((euclideanRankSelectedProductDerivativeEquiv data.forward
          (hclean.1.of_le (by norm_num)) x) w)) (volume.withDensity J) =
        normalMeasure.prod tangentMeasure)
    (hfactor : ∀ w ∈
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
        J w * productWeight (WithLp.ofLp
          ((euclideanRankSelectedProductDerivativeEquiv data.forward
            (hclean.1.of_le (by norm_num)) x) w)) ) :
    ∫⁻ y in cell, ENNReal.ofReal
      ((prior.normalizingConstant * data.gaussianWeight y) *
        residualGaussianLikelihood data epsilon y) ∂volume =
      ∫⁻ p in canonicalOwnedCoordinateSubcell data hclean x cell,
        productWeight p ∂(normalMeasure.prod tangentMeasure) := by
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let T : NSRSAmbient d → SourceNormal data x × SourceTangent data x :=
    fun w => WithLp.ofLp (e w)
  let coordinateCell := e ⁻¹' ((euclideanRankSelectedProductChart data.forward
    (hclean.1.of_le (by norm_num)) x) '' cell)
  let euclideanWeight : NSRSAmbient d → ℝ≥0∞ := fun w => ENNReal.ofReal
    (|(fderiv ℝ (fun v => Xi (e v)) w).det| *
      ((prior.normalizingConstant * data.gaussianWeight (Xi (e w))) *
        residualGaussianLikelihood data epsilon (Xi (e w))))
  have hCOV := lintegral_refinedSubcell_gaussianPhysical_eq_coordinate
    hclean prior x cell hcell hsource window hwindow htarget hagree hc1 epsilon
      hphysical_int hcoordinate_int
  have hpreimage : coordinateCell = T ⁻¹' canonicalOwnedCoordinateSubcell data hclean x cell := by
    simpa [coordinateCell, T, e] using
      euclideanCoordinateCell_eq_preimage_canonicalOwnedCoordinateSubcell data hclean x cell
  have hT : Measurable T := by
    exact ((WithLp.prod_continuous_ofLp 2 _ _).measurable.comp e.continuous.measurable)
  have hprod := setLIntegral_product_eq_setLIntegral_weighted_source_of_global
    volume (normalMeasure.prod tangentMeasure) T J coordinateCell
      (canonicalOwnedCoordinateSubcell data hclean x cell) productWeight
      (by simpa [coordinateCell, e] using hcoordinateCell) hproductCell hT hJ
      hproductWeight (by simpa [T, e] using hglobal) hpreimage
  have hfactor' : ∀ w ∈ coordinateCell, euclideanWeight w = J w * productWeight (T w) := by
    intro w hw
    simpa [coordinateCell, euclideanWeight, Xi, T, e] using hfactor w (by simpa [coordinateCell, e] using hw)
  calc
    ∫⁻ y in cell, ENNReal.ofReal ((prior.normalizingConstant * data.gaussianWeight y) *
        residualGaussianLikelihood data epsilon y) ∂volume =
        ∫⁻ w in coordinateCell, euclideanWeight w ∂volume := hCOV
    _ = ∫⁻ w in coordinateCell, J w * productWeight (T w) ∂volume := by
      apply setLIntegral_congr_fun (by simpa [coordinateCell, e] using hcoordinateCell)
      intro w hw
      exact hfactor' w hw
    _ = ∫⁻ p in canonicalOwnedCoordinateSubcell data hclean x cell,
        productWeight p ∂(normalMeasure.prod tangentMeasure) := hprod.symm

end
end VPSP.G2_2RefinedGlobalWeightedCOVComposition20260923

#print axioms VPSP.G2_2RefinedGlobalWeightedCOVComposition20260923.lintegral_refinedSubcell_gaussianPhysical_eq_canonicalProduct_of_global_weighted_COV
