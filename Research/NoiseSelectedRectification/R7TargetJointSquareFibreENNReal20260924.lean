import Research.NoiseSelectedRectification.R7TargetSquareFibreENNReal20260924
import Research.NoiseSelectedRectification.R7TargetBindDensityBridge20260923

/-!
# R7 raw joint square-density fibre evaluation

This atom separates the literal outer square Gaussian factor from the raw
target-square density and evaluates only the normal-coordinate fibre.
-/

namespace VPSP.R7TargetJointSquareFibreENNReal20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.R7SkewBindConditionalTransport20260923
open VPSP.R7TargetBindDensityBridge20260923
open VPSP.R7TargetSquareFibreENNReal20260924
open VPSP.R7LiteralWeightedNormalFibreMap20260923
open VPSP.R7LogTailScalarGaussianNormalizer
noncomputable section

lemma scalarPolynomialPhaseCoefficientSq_pos_of_pos
    (beta t : ℝ) (ht : 0 < t) :
    0 < scalarPolynomialPhaseCoefficientSq beta t := by
  unfold scalarPolynomialPhaseCoefficientSq
  exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by linarith) _)

/-- For a positive square coordinate, the raw joint square-density normal
fibre is the outer literal square Gaussian factor times the explicit fibre
Gaussian factor.  This does not include a physical normalizer or identify a
full posterior marginal. -/
theorem lintegral_r7TargetJointSquareDensity_univ_eq_outer_mul_gaussianFactor
    (L beta t : ℝ) (ht : 0 < t) :
    ∫⁻ u : ℝ, r7TargetJointSquareDensity L beta Set.univ t u =
      ENNReal.ofReal (Real.exp (-t / 2) / Real.sqrt (2 * Real.pi)) *
        ENNReal.ofReal
          ((1 + (scalarPolynomialPhaseCoefficientSq beta t / Real.exp (-L)) ^ 2) ^
            (-((1 : ℝ) / 2))) := by
  have hmeas : Measurable (r7TargetSquareDensity L beta Set.univ t) := by
    unfold r7TargetSquareDensity
    simp only [Set.indicator_univ]
    unfold literalFibreWeight scalarStandardGaussianDensity scalarLogTailFibreLikelihood
      scalarPolynomialPhaseCoefficientSq
    fun_prop
  unfold r7TargetJointSquareDensity
  rw [lintegral_const_mul _ hmeas]
  rw [lintegral_r7TargetSquareDensity_univ_eq_gaussianFactor L beta t
    (scalarPolynomialPhaseCoefficientSq_pos_of_pos beta t ht)]

end
end VPSP.R7TargetJointSquareFibreENNReal20260924

#print axioms VPSP.R7TargetJointSquareFibreENNReal20260924.scalarPolynomialPhaseCoefficientSq_pos_of_pos
#print axioms VPSP.R7TargetJointSquareFibreENNReal20260924.lintegral_r7TargetJointSquareDensity_univ_eq_outer_mul_gaussianFactor
