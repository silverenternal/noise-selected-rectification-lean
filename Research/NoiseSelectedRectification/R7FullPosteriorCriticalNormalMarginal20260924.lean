import Research.NoiseSelectedRectification.R7FullPosteriorEscapeReferenceDensity20260924

/-!
# R7 full critical normal-marginal source expansion

This atom unfolds the actual full tagged density `D` before any escape-limit
argument.  It identifies the literal one-dimensional normal-coordinate
integrand and checks that the critical coefficient agrees with the manuscript
coefficient on the square coordinate.  It does not evaluate the integral.
-/

namespace VPSP.R7FullPosteriorCriticalNormalMarginal20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.R7EscapeNormalMarginalFubini20260924
open VPSP.R7SelectedRootTaggedCandidateDensity20260923
open VPSP.R7TaggedTargetCommonReference20260923
open VPSP.R7TargetBindDensityBridge20260923
open VPSP.R7SkewBindConditionalTransport20260923
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7NormalizedFiniteWindowTransport20260923
noncomputable section

/-- Before any limiting operation, the `D` normal marginal is exactly the
one-dimensional integral of the literal normalized square-coordinate joint
density.  The sign tag is absent from this integrand because the actual
tagged target density factors through the square coordinate. -/
theorem taggedNormalMarginal_D_eq_lintegral_jointSquareDensity
    (L beta t s : ℝ) :
    taggedNormalMarginal (D L beta) (t, s) =
      ∫⁻ u : ℝ, r7PhysicalNormalizerInv L beta •
        r7TargetJointSquareDensity L beta Set.univ t u := by
  rfl

/-- The project's critical square coefficient is exactly the manuscript
coefficient `exp (-t/2) * sqrt (1+t)`.  This algebraic match is pointwise;
it does not evaluate the normal marginal or identify its normalizer. -/
theorem scalarPolynomialPhaseCoefficientSq_critical_eq_manuscript
    (t : ℝ) :
    scalarPolynomialPhaseCoefficientSq ((1 : ℝ) / 2) t =
      Real.exp (-t / 2) * Real.sqrt (1 + t) := by
  unfold scalarPolynomialPhaseCoefficientSq
  rw [← Real.sqrt_eq_rpow]

end
end VPSP.R7FullPosteriorCriticalNormalMarginal20260924

#print axioms VPSP.R7FullPosteriorCriticalNormalMarginal20260924.taggedNormalMarginal_D_eq_lintegral_jointSquareDensity
#print axioms VPSP.R7FullPosteriorCriticalNormalMarginal20260924.scalarPolynomialPhaseCoefficientSq_critical_eq_manuscript
