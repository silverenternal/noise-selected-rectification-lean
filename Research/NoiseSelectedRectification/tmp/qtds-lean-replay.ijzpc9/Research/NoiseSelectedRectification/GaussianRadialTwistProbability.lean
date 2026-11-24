import Research.NoiseSelectedRectification.GaussianRadialTwistDifferential
import Mathlib.Probability.Distributions.Gaussian.Real

namespace VPSP.GaussianRadialTwistProbability

open MeasureTheory
open ProbabilityTheory
open scoped ENNReal
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential

noncomputable section

private lemma standardGaussianDensity_eq_productPDF (z : ℝ × ℝ) :
    standardGaussianDensity z = gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2 := by
  unfold standardGaussianDensity gaussianPDF
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 z.1)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  have hnorm : (2 * Real.pi)⁻¹ = (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 := by
    rw [inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
  rw [hnorm]
  rw [show -(radiusSquared z) / 2 = -z.1 ^ 2 / 2 + -z.2 ^ 2 / 2 by
    simp [radiusSquared]
    ring]
  rw [Real.exp_add]
  ring

/-- The named planar density is exactly the product of two standard real
Gaussians; in particular, it really is a probability measure. -/
theorem standardGaussianMeasure_eq_prod :
    standardGaussianMeasure = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  rw [prod_withDensity]
  · unfold standardGaussianMeasure
    rw [Measure.volume_eq_prod]
    congr 1
    funext z
    exact standardGaussianDensity_eq_productPDF z
  · fun_prop
  · fun_prop

instance : IsProbabilityMeasure standardGaussianMeasure := by
  rw [standardGaussianMeasure_eq_prod]
  infer_instance

end

end VPSP.GaussianRadialTwistProbability

#print axioms VPSP.GaussianRadialTwistProbability.standardGaussianMeasure_eq_prod
