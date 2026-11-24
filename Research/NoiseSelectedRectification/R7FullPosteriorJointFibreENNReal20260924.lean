import Research.NoiseSelectedRectification.R7FullPosteriorCriticalNormalMarginal20260924
import Research.NoiseSelectedRectification.R7TargetJointSquareFibreENNReal20260924

/-!
# R7 full-posterior normal marginal on one positive square fibre

This atom combines the literal full-density normalizer with the evaluated raw
joint normal fibre.  It remains before the escape-coordinate Jacobian.
-/

namespace VPSP.R7FullPosteriorJointFibreENNReal20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.R7TargetBindDensityBridge20260923
open VPSP.R7SkewBindConditionalTransport20260923
open VPSP.R7LiteralWeightedNormalFibreMap20260923
open VPSP.R7LogTailScalarGaussianNormalizer
open VPSP.R7FullPosteriorCriticalNormalMarginal20260924
open VPSP.R7TargetJointSquareFibreENNReal20260924
open VPSP.R7EscapeNormalMarginalFubini20260924
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7SelectedRootTaggedCandidateDensity20260923
open VPSP.R7NormalizedFiniteWindowTransport20260923
noncomputable section

/-- On a positive square coordinate, the full physical posterior's tagged
normal marginal is its literal physical normalizer times the raw joint-fibre
outer Gaussian and normal Gaussian factors.  The sign tag is absent because
the underlying raw joint density factors through the square coordinate. -/
theorem taggedNormalMarginal_D_eq_normalizer_mul_outer_mul_gaussianFactor
    (L beta t s : ℝ) (ht : 0 < t) :
    taggedNormalMarginal (D L beta) (t, s) =
      r7PhysicalNormalizerInv L beta *
        ENNReal.ofReal (Real.exp (-t / 2) / Real.sqrt (2 * Real.pi)) *
          ENNReal.ofReal
            ((1 + (scalarPolynomialPhaseCoefficientSq beta t / Real.exp (-L)) ^ 2) ^
              (-((1 : ℝ) / 2))) := by
  have htarget : Measurable (r7TargetSquareDensity L beta Set.univ t) := by
    unfold r7TargetSquareDensity
    simp only [Set.indicator_univ]
    unfold literalFibreWeight scalarStandardGaussianDensity scalarLogTailFibreLikelihood
      scalarPolynomialPhaseCoefficientSq
    fun_prop
  have hjoint : Measurable (r7TargetJointSquareDensity L beta Set.univ t) := by
    unfold r7TargetJointSquareDensity
    apply Measurable.mul
    · fun_prop
    · exact htarget
  rw [taggedNormalMarginal_D_eq_lintegral_jointSquareDensity]
  change (∫⁻ u : ℝ, r7PhysicalNormalizerInv L beta *
    r7TargetJointSquareDensity L beta Set.univ t u) = _
  rw [lintegral_const_mul _ hjoint]
  rw [lintegral_r7TargetJointSquareDensity_univ_eq_outer_mul_gaussianFactor L beta t ht]
  ac_rfl

end
end VPSP.R7FullPosteriorJointFibreENNReal20260924

#print axioms VPSP.R7FullPosteriorJointFibreENNReal20260924.taggedNormalMarginal_D_eq_normalizer_mul_outer_mul_gaussianFactor
