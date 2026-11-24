import Research.NoiseSelectedRectification.P2NSRSCompactNormalDCT
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Exact whole-normal Gaussian integrals for injective rectangular maps,
and their specialization to the actual NSR-S derivative normal space. The
temporary orthonormal range coordinates disappear from the final formula;
no nonlinear chart Jacobian or coarea identity is asserted here. -/

namespace VPSP.P2LinearNormalGaussianMass

open MeasureTheory
open VPSP.P1RectangularNormalGram
open VPSP.P1FiniteDimensionalSubmersionNormal

noncomputable section

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace U] [BorelSpace U]

theorem integral_standardGaussian :
    (∫ u : U, Real.exp (-‖u‖ ^ 2 / 2)) =
      (2 * Real.pi) ^ ((Module.finrank ℝ U : ℝ) / 2) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm
    (V := U) (by norm_num : 0 < (1 / 2 : ℝ))
  convert h using 1
  · congr 1
    ext u
    congr 1
    ring
  · congr 1
    norm_num [div_eq_mul_inv, mul_comm]

theorem integral_gaussian_square (A : U →L[ℝ] U) (hA : Function.Injective A) :
    (∫ u : U, Real.exp (-‖A u‖ ^ 2 / 2)) =
      (2 * Real.pi) ^ ((Module.finrank ℝ U : ℝ) / 2) / normalGramFactor A := by
  have hdet : A.det ≠ 0 := by
    apply abs_ne_zero.mp
    rw [← normalGramFactor_eq_abs_det_square]
    exact (normalGramFactor_pos_of_injective A hA).ne'
  have hg : StronglyMeasurable (fun u : U => Real.exp (-‖u‖ ^ 2 / 2)) :=
    (Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const 2)).stronglyMeasurable
  rw [← integral_map_of_stronglyMeasurable A.continuous.measurable hg]
  have hmap : Measure.map A (volume : Measure U) =
      ENNReal.ofReal |A.det⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
    smul_eq_mul, integral_standardGaussian, normalGramFactor_eq_abs_det_square,
    abs_inv]
  ring

omit [FiniteDimensional ℝ V] in
/-- Rectangular linear normal Gaussians have reciprocal intrinsic-Gram mass.
The temporary orthonormal range coordinates disappear from the conclusion. -/
theorem integral_gaussian_injective (A : U →L[ℝ] V) (hA : Function.Injective A) :
    (∫ u : U, Real.exp (-‖A u‖ ^ 2 / 2)) =
      (2 * Real.pi) ^ ((Module.finrank ℝ U : ℝ) / 2) / normalGramFactor A := by
  obtain ⟨b⟩ := (A.toLinearMap.normDet_ne_zero_tfae.out 4 3).mp hA
  let e : A.toLinearMap.range ≃ₗᵢ[ℝ] U :=
    b.equiv (stdOrthonormalBasis ℝ U) (Equiv.refl _)
  let S : U →L[ℝ] U := e.toContinuousLinearEquiv.toContinuousLinearMap.comp
    A.toLinearMap.rangeRestrict.toContinuousLinearMap
  have hnorm (u : U) : ‖S u‖ = ‖A u‖ := by
    exact e.norm_map (A.toLinearMap.rangeRestrict u)
  have hS : Function.Injective S := by
    intro u v huv
    apply hA
    exact congrArg Subtype.val (e.injective huv)
  have hdim : Module.finrank ℝ U = Module.finrank ℝ A.toLinearMap.range :=
    (LinearMap.finrank_range_of_inj hA).symm
  have hfactor : normalGramFactor S = normalGramFactor A := by
    change (e.toLinearMap.comp A.toLinearMap.rangeRestrict).normDet = A.toLinearMap.normDet
    have he : e.toLinearMap.normDet = 1 := e.toLinearIsometry.normDet_eq_one
    rw [LinearMap.normDet_comp_of_finrank_eq _ _ hdim, he, one_mul]
    exact LinearMap.normDet_codRestrict (fun u => LinearMap.mem_range_self A.toLinearMap u)
  simpa only [hnorm, hfactor] using integral_gaussian_square S hS

omit [FiniteDimensional ℝ V] in
theorem integrable_gaussian_injective (A : U →L[ℝ] V) (hA : Function.Injective A) :
    Integrable (fun u : U => Real.exp (-‖A u‖ ^ 2 / 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_gaussian_injective A hA]
  exact (div_pos (Real.rpow_pos_of_pos (mul_pos (by norm_num) Real.pi_pos) _)
    (normalGramFactor_pos_of_injective A hA)).ne'

open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSCompactNormalDCT

/-- The actual F-derived linear normal likelihood has the intrinsic
reciprocal-Gram Gaussian mass in its true derivative rank. -/
theorem integral_linearNormalLikelihood
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d) :
    (∫ u : submersionNormalSpace data.forward x, linearNormalLikelihood data x u) =
      (2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2) / data.normalGram x := by
  have hdim : Module.finrank ℝ (submersionNormalSpace data.forward x) = data.normalRank x := by
    rw [submersionNormalSpace, canonicalNormalSpace_eq_adjoint_range,
      LinearMap.finrank_range_adjoint]
    rfl
  rw [normalGram_eq_trueNormalGram]
  have h := integral_gaussian_injective (submersionNormalRestriction data.forward x)
    (canonicalNormalRestriction_injective (fderiv ℝ data.forward x))
  rw [hdim] at h
  convert h using 1
  congr 1
  ext u
  change Real.exp (-(‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖ ^ 2 / 2)) =
    Real.exp (-‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖ ^ 2 / 2)
  rw [neg_div]

theorem integrable_linearNormalLikelihood
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d) :
    Integrable (linearNormalLikelihood data x) := by
  have h := integrable_gaussian_injective (submersionNormalRestriction data.forward x)
    (canonicalNormalRestriction_injective (fderiv ℝ data.forward x))
  convert h using 1
  ext u
  change Real.exp (-(‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖ ^ 2 / 2)) =
    Real.exp (-‖fderiv ℝ data.forward x (u : NSRSAmbient d)‖ ^ 2 / 2)
  rw [neg_div]

end
end VPSP.P2LinearNormalGaussianMass

#print axioms VPSP.P2LinearNormalGaussianMass.integral_gaussian_square
#print axioms VPSP.P2LinearNormalGaussianMass.integral_gaussian_injective
#print axioms VPSP.P2LinearNormalGaussianMass.integrable_gaussian_injective
#print axioms VPSP.P2LinearNormalGaussianMass.integral_linearNormalLikelihood
#print axioms VPSP.P2LinearNormalGaussianMass.integrable_linearNormalLikelihood
