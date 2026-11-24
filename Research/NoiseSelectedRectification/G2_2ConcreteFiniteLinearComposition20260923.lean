import Research.NoiseSelectedRectification.G2_2FrozenHaarCoupledNormalTube20260923

/-!
# Conditional finite-linear physical-cell composition

This is the concrete caller-facing composition of the checked frozen-Haar
Gaussian coordinate identity and the coupled normal-tube envelope theorem.
All allocation, cylinder, integrability, and envelope hypotheses remain
explicit.  In particular, this does not apply a toy affine rectangle to a
canonical NSR-S cell without an actual coordinate and charge realization.
-/
namespace VPSP.G2_2ConcreteFiniteLinearComposition20260923

open MeasureTheory Set
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSPhysicalBaseIncidence VPSP.P2NSRSCylindricalNormalDomain
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalSliceCharge VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.G2_2FrozenHaarCoupledNormalTube20260923

noncomputable section

/-- For an explicitly certified finite-dimensional cell, the live Gaussian
physical mass is bounded by the supplied normal constant times the same
canonical child's slice charge.  The conclusion retains the frozen-Haar
coordinate density through its hypotheses; no unweighted COV or general
allocation claim is made. -/
theorem gaussianPhysical_cell_le_normalConstant_mul_sliceCharge
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {priorMeasure : Measure (NSRSAmbient d)}
    (q : ℕ) (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ)
    (prior : GaussianPriorCompatibility data priorMeasure)
    (alpha : ι) (x : data.stratum alpha) (r c : ℝ)
    (hcertificate : IsCanonicalOwnedCOVCell data hclean alpha x r c)
    (n : ℕ) (cell : Set (NSRSAmbient d)) (hcell : MeasurableSet cell)
    (hsource : cell ⊆ localCOVCellSource (x : NSRSAmbient d) r)
    (hchartsource : cell ⊆
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)).source)
    (window : Set (WithLp 2
      ((fderiv ℝ data.forward (x : NSRSAmbient d)).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward (x : NSRSAmbient d))
          (x : NSRSAmbient d)).toLinearMap.ker)))
    (hwindow : ∀ z ∈ cell,
      euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) z ∈ window)
    (htarget : window ⊆ (euclideanRankSelectedProductChart data.forward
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
      IntegrableOn (fun w =>
        |(fderiv ℝ (fun v => Xi (e v)) w).det| *
          ((prior.normalizingConstant * data.gaussianWeight (Xi (e w))) *
            residualGaussianLikelihood data epsilon (Xi (e w))))
        (e ⁻¹' ((euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)) '' cell)) volume)
    (hcoordinateCell : MeasurableSet
      ((euclideanRankSelectedProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)) ⁻¹'
        ((euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)) '' cell)))
    (hproductCell : MeasurableSet
      (canonicalOwnedCoordinateSubcell data hclean (x : NSRSAmbient d) cell))
    (rho : NSRSAmbient d → ℝ≥0∞)
    (hrho : rho = fun w => ENNReal.ofReal
    (|(fderiv ℝ (fun v =>
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d))
        ((euclideanRankSelectedProductDerivativeEquiv data.forward
          (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)) v)) w).det| *
      ((prior.normalizingConstant * data.gaussianWeight
        ((euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d))
          ((euclideanRankSelectedProductDerivativeEquiv data.forward
            (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)) w))) *
        residualGaussianLikelihood data epsilon
          ((euclideanRankSelectedProductCoordinateLocalInverse data.forward
            (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d))
            ((euclideanRankSelectedProductDerivativeEquiv data.forward
              (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)) w)))))
    (hproductMeasurable : Measurable
      (frozenHaarPulledProductDensity
        (euclideanRankSelectedProductDerivativeEquiv data.forward
          (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)) rho))
    (normalWindow : Set (SourceNormal data (x : NSRSAmbient d)))
    (hnormalWindow : MeasurableSet normalWindow)
    (hcylinder : IsCylindricalNormalDomain data hclean (x : NSRSAmbient d)
      cell normalWindow)
    (normalEnvelope : SourceNormal data (x : NSRSAmbient d) → ℝ≥0∞)
    (baseWeight : SourceTangent data (x : NSRSAmbient d) → ℝ≥0∞)
    (henvelope : ∀ p ∈ normalWindow ×ˢ canonicalOwnedBaseFootprint data hclean
      (x : NSRSAmbient d) cell,
      frozenHaarPulledProductDensity
        (euclideanRankSelectedProductDerivativeEquiv data.forward
          (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)) rho p ≤
        normalEnvelope p.1 * baseWeight p.2)
    (hnormal : Measurable normalEnvelope) (hbase : Measurable baseWeight)
    (normalConstant : ℝ≥0∞)
    (hnormal_bound : ∫⁻ a in normalWindow, normalEnvelope a ∂volume ≤ normalConstant)
    (hbase_charge : ∫⁻ t in canonicalOwnedBaseFootprint data hclean
      (x : NSRSAmbient d) cell, baseWeight t ∂volume ≤
        sliceCharge q data hclean howner hnonescape hne stratumDim n) :
    ∫⁻ y in cell, ENNReal.ofReal
      ((prior.normalizingConstant * data.gaussianWeight y) *
        residualGaussianLikelihood data epsilon y) ∂volume ≤
      normalConstant * sliceCharge q data hclean howner hnonescape hne stratumDim n := by
  have hCOV : ∫⁻ y in cell, ENNReal.ofReal
      ((prior.normalizingConstant * data.gaussianWeight y) *
        residualGaussianLikelihood data epsilon y) ∂volume =
      ∫⁻ p in canonicalOwnedCoordinateSubcell data hclean (x : NSRSAmbient d) cell,
        frozenHaarPulledProductDensity
          (euclideanRankSelectedProductDerivativeEquiv data.forward
            (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)) rho p ∂
          ((volume : Measure (SourceNormal data (x : NSRSAmbient d))).prod volume) := by
    simpa [hrho] using
      lintegral_refinedSubcell_gaussianPhysical_eq_frozenHaarProduct
        hclean prior (x : NSRSAmbient d) cell hcell (by
          intro z hz
          exact hchartsource hz) window hwindow htarget hagree hc1 epsilon hphysical_int
        hcoordinate_int hcoordinateCell hproductCell (by simpa [hrho] using hproductMeasurable)
  exact lintegral_cell_le_normalConstant_mul_canonicalSliceCharge_of_frozenHaar_envelope
    q data hclean howner hnonescape hne stratumDim alpha x r c hcertificate n hcell hsource
    (fun y => ENNReal.ofReal ((prior.normalizingConstant * data.gaussianWeight y) *
      residualGaussianLikelihood data epsilon y)) rho hCOV normalWindow hnormalWindow hcylinder
    normalEnvelope baseWeight henvelope hnormal hbase normalConstant
    hnormal_bound hbase_charge

end
end VPSP.G2_2ConcreteFiniteLinearComposition20260923

#print axioms VPSP.G2_2ConcreteFiniteLinearComposition20260923.gaussianPhysical_cell_le_normalConstant_mul_sliceCharge
