import Research.NoiseSelectedRectification.R7LiteralKernelMeasurability20260923

/-!
# R7 square-coordinate density factorization

The finite-window normal-coordinate source and target densities depend on the
base variable only through its square.  This is the exact density-level bridge
needed before applying the separately certified positive and negative tagged
square transports; it does not yet assert their two-dimensional composition.
-/
namespace VPSP.R7SkewBindConditionalTransport20260923
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
open VPSP.R7LiteralWeightedNormalFibreMap20260923
open VPSP.R7FiniteNormalScaleMap20260923
open VPSP.R7LogTailScalarPhaseFactorization
noncomputable section

/-- The R7 normal coefficient written directly in the square coordinate. -/
def scalarPolynomialPhaseCoefficientSq (beta t : ℝ) : ℝ :=
  Real.exp (-t / 2) * (1 + t) ^ beta

lemma scalarPolynomialPhaseCoefficient_eq_sq (beta x : ℝ) :
    scalarPolynomialPhaseCoefficient beta x = scalarPolynomialPhaseCoefficientSq beta (x ^ 2) := by
  rfl

/-- The normal-coordinate scale expressed with square base coordinate `t`. -/
def r7NormalScaleSq (L beta t y : ℝ) : ℝ :=
  normalScaleMap (scalarPolynomialPhaseCoefficientSq beta t) (Real.exp (-L)) y

lemma r7NormalScale_eq_sq (L beta x y : ℝ) :
    r7NormalScale L beta x y = r7NormalScaleSq L beta (x ^ 2) y := by
  rfl

/-- Literal finite-window source density in `(t,y)`, where `t=x²`. -/
def r7SourceSquareDensity (L beta : ℝ) (J : Set ℝ) (t y : ℝ) : ENNReal :=
  (Function.uncurry (r7NormalScaleSq L beta) ⁻¹' J).indicator
    (fun p : ℝ × ℝ => ENNReal.ofReal (literalFibreWeight
      (scalarPolynomialPhaseCoefficientSq beta p.1) (Real.exp (-L)) p.2)) (t, y)

/-- Literal finite-window rescaled target density in `(t,u)`, where `t=x²`. -/
def r7TargetSquareDensity (L beta : ℝ) (J : Set ℝ) (t u : ℝ) : ENNReal :=
  J.indicator (fun _ => ENNReal.ofReal
    ((Real.exp (-L) / scalarPolynomialPhaseCoefficientSq beta t) *
      literalFibreWeight (scalarPolynomialPhaseCoefficientSq beta t) (Real.exp (-L))
        (Real.exp (-L) / scalarPolynomialPhaseCoefficientSq beta t * u))) u

/-- Source density factors exactly through `x²`, including its moving normal window. -/
lemma r7SourceDensity_eq_squareDensity (L beta : ℝ) (J : Set ℝ) (x y : ℝ) :
    r7SourceDensity L beta J x y = r7SourceSquareDensity L beta J (x ^ 2) y := by
  rfl

/-- Target density factors exactly through `x²`. -/
lemma r7TargetDensity_eq_squareDensity (L beta : ℝ) (J : Set ℝ) (x u : ℝ) :
    r7TargetDensity L beta J x u = r7TargetSquareDensity L beta J (x ^ 2) u := by
  rfl

lemma measurable_r7SourceSquareDensity (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) :
    Measurable (Function.uncurry (r7SourceSquareDensity L beta J)) := by
  unfold r7SourceSquareDensity
  apply Measurable.indicator
  · unfold literalFibreWeight scalarStandardGaussianDensity scalarLogTailFibreLikelihood
      scalarPolynomialPhaseCoefficientSq
    fun_prop
  · exact hJ.preimage (by
      unfold r7NormalScaleSq normalScaleMap scalarPolynomialPhaseCoefficientSq
      fun_prop)

lemma measurable_r7TargetSquareDensity (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) :
    Measurable (Function.uncurry (r7TargetSquareDensity L beta J)) := by
  unfold r7TargetSquareDensity
  apply Measurable.indicator
  · unfold literalFibreWeight scalarStandardGaussianDensity scalarLogTailFibreLikelihood
      scalarPolynomialPhaseCoefficientSq
    fun_prop
  · exact hJ.preimage measurable_snd

end
end VPSP.R7SkewBindConditionalTransport20260923

#print axioms VPSP.R7SkewBindConditionalTransport20260923.r7SourceDensity_eq_squareDensity
#print axioms VPSP.R7SkewBindConditionalTransport20260923.r7TargetDensity_eq_squareDensity
