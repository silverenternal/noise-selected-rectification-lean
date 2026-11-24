import Research.NoiseSelectedRectification.G2_2GaussianPhysicalCoordinateMass20260921
import Research.NoiseSelectedRectification.G2_2NormalTubeSameCellChargeBridge20260921

/-!
# Refined C¹-cell Gaussian mass to normal-tube slice charge

This composition records the remaining exact interface between the live
Euclidean inverse-coordinate mass and the canonical normal×tangent product
mass.  Once that measure/coordinate identification is supplied, the C¹ COV
formula, cylindrical geometry, product envelope, and base charge give the
same-cell canonical slice bound in one theorem.
-/

namespace VPSP.G2_2RefinedC1GaussianNormalTubeComposition20260921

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
open VPSP.G2_2NormalTubeSameCellChargeBridge20260921

noncomputable section

/-- A refined C¹-window cell has its actual Gaussian-likelihood mass charged
to its literal canonical slice if its live Euclidean inverse-coordinate mass
is identified with the canonical normal×tangent product mass.  That
identification is deliberately explicit: the existing `WithLp` product
measure theorem does not by itself identify the nonlinear inverse coordinate
set with `canonicalOwnedCoordinateSubcell`. -/
theorem lintegral_refinedC1_gaussian_cell_le_normalConstant_mul_canonicalSliceCharge
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {priorMeasure : Measure (NSRSAmbient d)}
    (q : ℕ) (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data priorMeasure)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ)
    (alpha : ι) (x : data.stratum alpha) (r c : ℝ)
    (hcertificate : IsCanonicalOwnedCOVCell data hclean alpha x r c)
    (n : ℕ) {cell : Set (NSRSAmbient d)} (hcell : MeasurableSet cell)
    (hcanonical_source : cell ⊆ localCOVCellSource (x : NSRSAmbient d) r)
    (heuclidean_source : cell ⊆
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)).source)
    (window : Set (WithLp 2
      ((fderiv ℝ data.forward (x : NSRSAmbient d)).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward (x : NSRSAmbient d))
          (x : NSRSAmbient d)).toLinearMap.ker)))
    (hwindow : ∀ z ∈ cell,
      euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) z ∈ window)
    (htarget : window ⊆
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)).target)
    (hagree : ∀ z ∈ window,
      euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) z =
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)).symm z)
    (hc1 : ∀ z ∈ window, ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)) z)
    (epsilon : ℝ)
    (hphysical_int : IntegrableOn (fun z =>
      (prior.normalizingConstant * data.gaussianWeight z) *
        residualGaussianLikelihood data epsilon z) cell volume)
    (hcoordinate_int :
      let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)
      let e := euclideanRankSelectedProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)
      IntegrableOn (fun w => |(fderiv ℝ (fun v => Xi (e v)) w).det| *
        ((prior.normalizingConstant * data.gaussianWeight (Xi (e w))) *
          residualGaussianLikelihood data epsilon (Xi (e w))))
        (e ⁻¹' ((euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)) '' cell)) volume)
    {normalMeasure : Measure (SourceNormal data (x : NSRSAmbient d))}
    {tangentMeasure : Measure (SourceTangent data (x : NSRSAmbient d))}
    [SFinite normalMeasure] [SFinite tangentMeasure]
    (coordinateWeight : SourceNormal data (x : NSRSAmbient d) ×
      SourceTangent data (x : NSRSAmbient d) → ℝ≥0∞)
    (hcoordinate_product :
      let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)
      let e := euclideanRankSelectedProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)
      (∫⁻ w in e ⁻¹' ((euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)) '' cell), ENNReal.ofReal
        (|(fderiv ℝ (fun v => Xi (e v)) w).det| *
          ((prior.normalizingConstant * data.gaussianWeight (Xi (e w))) *
            residualGaussianLikelihood data epsilon (Xi (e w)))) ∂volume) =
      ∫⁻ p in canonicalOwnedCoordinateSubcell data hclean (x : NSRSAmbient d) cell,
        coordinateWeight p ∂(normalMeasure.prod tangentMeasure))
    (normalWindow : Set (SourceNormal data (x : NSRSAmbient d)))
    (hwindow_meas : MeasurableSet normalWindow)
    (hcylinder : IsCylindricalNormalDomain data hclean (x : NSRSAmbient d)
      cell normalWindow)
    (normalGaussian : SourceNormal data (x : NSRSAmbient d) → ℝ≥0∞)
    (baseWeight : SourceTangent data (x : NSRSAmbient d) → ℝ≥0∞)
    (henvelope : ∀ p ∈ normalWindow ×ˢ canonicalOwnedBaseFootprint data hclean
      (x : NSRSAmbient d) cell,
      coordinateWeight p ≤ normalGaussian p.1 * baseWeight p.2)
    (hnormal : Measurable normalGaussian) (hbase : Measurable baseWeight)
    (normalConstant : ℝ≥0∞)
    (hnormal_bound : (∫⁻ a, normalGaussian a ∂(normalMeasure.restrict normalWindow)) ≤ normalConstant)
    (hbase_charge : (∫⁻ t, baseWeight t ∂(tangentMeasure.restrict
      (canonicalOwnedBaseFootprint data hclean (x : NSRSAmbient d) cell))) ≤
        sliceCharge q data hclean howner hnonescape hne stratumDim n) :
    ∫⁻ y in cell, ENNReal.ofReal
      ((prior.normalizingConstant * data.gaussianWeight y) *
        residualGaussianLikelihood data epsilon y) ∂volume ≤
      normalConstant * sliceCharge q data hclean howner hnonescape hne stratumDim n := by
  have hCOV_euclidean := lintegral_refinedSubcell_gaussianPhysical_eq_coordinate
    hclean prior (x : NSRSAmbient d) cell hcell heuclidean_source window hwindow
    htarget hagree hc1 epsilon hphysical_int hcoordinate_int
  have hCOV :
      ∫⁻ y in cell, ENNReal.ofReal
        ((prior.normalizingConstant * data.gaussianWeight y) *
          residualGaussianLikelihood data epsilon y) ∂volume =
        ∫⁻ p in canonicalOwnedCoordinateSubcell data hclean (x : NSRSAmbient d) cell,
          coordinateWeight p ∂(normalMeasure.prod tangentMeasure) :=
    hCOV_euclidean.trans hcoordinate_product
  exact lintegral_cell_le_normalConstant_mul_canonicalSliceCharge_of_normalTube
    q data hclean howner hnonescape hne stratumDim alpha x r c hcertificate n hcell
    hcanonical_source normalWindow hwindow_meas hcylinder
    (fun y => ENNReal.ofReal ((prior.normalizingConstant * data.gaussianWeight y) *
      residualGaussianLikelihood data epsilon y)) coordinateWeight normalGaussian baseWeight
    hCOV henvelope hnormal hbase normalConstant hnormal_bound hbase_charge

end
end VPSP.G2_2RefinedC1GaussianNormalTubeComposition20260921

#print axioms VPSP.G2_2RefinedC1GaussianNormalTubeComposition20260921.lintegral_refinedC1_gaussian_cell_le_normalConstant_mul_canonicalSliceCharge
