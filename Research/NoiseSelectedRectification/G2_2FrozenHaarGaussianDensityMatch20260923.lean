import Research.NoiseSelectedRectification.G2_2FiniteLinearSubclassWeightedProductCOV20260923
import Research.NoiseSelectedRectification.G2_2RefinedGlobalWeightedCOVComposition20260923

/-!
# Frozen-Haar calibration of the refined inverse-COV density

For the finite-dimensional frozen rank-selected derivative, its Haar factor
is a derived measure calibration.  This file records the exact density which
that calibration induces on normal×tangent coordinates: it is the **full**
live inverse-COV density pulled back by the frozen linear inverse and
multiplied by the Haar factor.  The scalar cancellation is kernel checked.

This is deliberately not called a normal/tangent factorization: the resulting
product-coordinate density may still couple normal and tangent variables.
-/
namespace VPSP.G2_2FrozenHaarGaussianDensityMatch20260923

open MeasureTheory Set
open scoped ENNReal
open VPSP.P2LinearProductRescaling
open VPSP.G2_2FiniteLinearSubclassWeightedProductCOV20260923
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSLocalCOVCell VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSPhysicalBaseIncidence VPSP.P2NSRSCylindricalNormalDomain
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalSliceCharge VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G2_2RefinedGlobalWeightedCOVComposition20260923

noncomputable section

variable {E A T : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [MeasurableSpace T] [BorelSpace T]

/-- The density on literal normal×tangent coordinates induced by a frozen
linear equivalence and an arbitrary Euclidean-coordinate density. -/
def frozenHaarPulledProductDensity
    (e : E ≃L[ℝ] WithLp 2 (A × T)) (rho : E → ℝ≥0∞) : A × T → ℝ≥0∞ :=
  fun p =>
    (linearProductHaarFactor
      (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ A T)) : ℝ≥0∞) *
      rho (e.symm (WithLp.toLp 2 p))

/-- The derived reciprocal Haar density and the induced product density cancel
exactly.  Thus the finite frozen COV theorem supplies the `hfactor` premise of
the refined global composition for this pulled density. -/
theorem frozenHaar_density_match
    (e : E ≃L[ℝ] WithLp 2 (A × T)) (rho : E → ℝ≥0∞) (w : E) :
    ((linearProductHaarFactor
      (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ A T)) : ℝ≥0∞)⁻¹) *
      frozenHaarPulledProductDensity e rho (WithLp.ofLp (e w)) = rho w := by
  unfold frozenHaarPulledProductDensity
  rw [WithLp.toLp_ofLp, e.symm_apply_apply]
  have hpos : (0 : ℝ≥0∞) <
      (linearProductHaarFactor
        (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ A T)) : ℝ≥0∞) := by
    exact_mod_cast linearProductHaarFactor_pos
      (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ A T))
  rw [← mul_assoc, ENNReal.inv_mul_cancel hpos.ne' ENNReal.coe_ne_top, one_mul]

/-- The frozen rank-selected derivative gives the exact product-coordinate
version of the live Euclidean inverse-COV Gaussian density.  No product
separation is asserted: `rho` still contains the nonlinear inverse Jacobian,
prior, and likelihood. -/
theorem nsrs_frozenHaar_inverseCOV_density_match
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {priorMeasure : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data priorMeasure)
    (x : NSRSAmbient d) (epsilon : ℝ) (w : NSRSAmbient d) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
    let rho : NSRSAmbient d → ℝ≥0∞ := fun v => ENNReal.ofReal
      (|(fderiv ℝ (fun u => Xi (e u)) v).det| *
        ((prior.normalizingConstant * data.gaussianWeight (Xi (e v))) *
          residualGaussianLikelihood data epsilon (Xi (e v))))
    let J : NSRSAmbient d → ℝ≥0∞ := fun _ =>
      ((linearProductHaarFactor
        (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ
          (SourceNormal data x) (SourceTangent data x)) :
          NSRSAmbient d ≃L[ℝ] SourceNormal data x × SourceTangent data x) : ℝ≥0∞)⁻¹)
    J w * frozenHaarPulledProductDensity e rho (WithLp.ofLp (e w)) = rho w := by
  dsimp
  exact frozenHaar_density_match _ _ _


/-- The finite-dimensional frozen Haar COV supplies both the measure transport
and density equality in the refined mass theorem, once measurability of the
pulled live density is available.  It is an exact COV identity, but the right
side is a coupled product-coordinate density; no normal tube bound follows
without further geometric estimates. -/
theorem lintegral_refinedSubcell_gaussianPhysical_eq_frozenHaarProduct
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
    (hcoordinateCell : MeasurableSet
      ((euclideanRankSelectedProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x) ⁻¹'
        ((euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x) '' cell)))
    (hproductCell : MeasurableSet (canonicalOwnedCoordinateSubcell data hclean x cell))
    (hproductMeasurable : Measurable
      (frozenHaarPulledProductDensity
        (euclideanRankSelectedProductDerivativeEquiv data.forward
          (hclean.1.of_le (by norm_num)) x)
        (fun w => ENNReal.ofReal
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
                    (hclean.1.of_le (by norm_num)) x) w))))))) :
    ∫⁻ y in cell, ENNReal.ofReal
      ((prior.normalizingConstant * data.gaussianWeight y) *
        residualGaussianLikelihood data epsilon y) ∂volume =
      ∫⁻ p in canonicalOwnedCoordinateSubcell data hclean x cell,
        frozenHaarPulledProductDensity
          (euclideanRankSelectedProductDerivativeEquiv data.forward
            (hclean.1.of_le (by norm_num)) x)
          (fun w => ENNReal.ofReal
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
                      (hclean.1.of_le (by norm_num)) x) w))))) p ∂
        ((volume : Measure (SourceNormal data x)).prod volume) := by
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let rho : NSRSAmbient d → ℝ≥0∞ := fun w => ENNReal.ofReal
    (|(fderiv ℝ (fun v =>
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) (e v)) w).det| *
      ((prior.normalizingConstant * data.gaussianWeight
        ((euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x) (e w))) *
        residualGaussianLikelihood data epsilon
          ((euclideanRankSelectedProductCoordinateLocalInverse data.forward
            (hclean.1.of_le (by norm_num)) x) (e w))))
  let J : NSRSAmbient d → ℝ≥0∞ := fun _ =>
    ((linearProductHaarFactor
      (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ
        (SourceNormal data x) (SourceTangent data x)) :
        NSRSAmbient d ≃L[ℝ] SourceNormal data x × SourceTangent data x) : ℝ≥0∞)⁻¹)
  have hJ : Measurable J := measurable_const
  have hglobal : Measure.map (fun w : NSRSAmbient d => WithLp.ofLp (e w))
      (volume.withDensity J) =
      (volume : Measure (SourceNormal data x)).prod volume := by
    simpa [e, J] using
      nsrs_frozenDerivative_global_weighted_productCOV data hclean x
  have hfactor : ∀ w ∈ e ⁻¹'
      ((euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x) '' cell),
      rho w = J w * frozenHaarPulledProductDensity e rho (WithLp.ofLp (e w)) := by
    intro w _
    symm
    exact frozenHaar_density_match e rho w
  simpa only [e, rho] using
    lintegral_refinedSubcell_gaussianPhysical_eq_canonicalProduct_of_global_weighted_COV
      hclean prior x cell hcell hsource window hwindow htarget hagree hc1 epsilon
      hphysical_int hcoordinate_int J (frozenHaarPulledProductDensity e rho)
      (by simpa [e] using hcoordinateCell) hproductCell hJ
      (by simpa [e, rho] using hproductMeasurable) hglobal (by simpa [e, rho] using hfactor)

end
end VPSP.G2_2FrozenHaarGaussianDensityMatch20260923

#print axioms VPSP.G2_2FrozenHaarGaussianDensityMatch20260923.frozenHaar_density_match
#print axioms VPSP.G2_2FrozenHaarGaussianDensityMatch20260923.nsrs_frozenHaar_inverseCOV_density_match
#print axioms VPSP.G2_2FrozenHaarGaussianDensityMatch20260923.lintegral_refinedSubcell_gaussianPhysical_eq_frozenHaarProduct
