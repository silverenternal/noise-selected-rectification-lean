import Research.NoiseSelectedRectification.R7RescaledNormalGaussianIntegral20260924

/-!
# R7 square-coordinate target fibre as an `ENNReal` integral

This atom lifts the fixed-fibre real Gaussian calculation to the literal
unbounded `r7TargetSquareDensity` `lintegral`.  It is deliberately prior to
the outer square Gaussian factor and the normalized full density `D`.
-/

namespace VPSP.R7TargetSquareFibreENNReal20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.R7SkewBindConditionalTransport20260923
open VPSP.R7LiteralWeightedNormalFibreMap20260923
open VPSP.R7LogTailScalarGaussianNormalizer
open VPSP.R7RescaledNormalGaussianIntegral20260924
noncomputable section

/-- On a fixed positive square-coordinate fibre, the literal unbounded target
`ENNReal` density integral equals its explicit Gaussian factor.  Positivity
of the coefficient is retained as a premise because this is a normal-scale
change of variables, not a claim on arbitrary formal `t : ℝ`. -/
theorem lintegral_r7TargetSquareDensity_univ_eq_gaussianFactor
    (L beta t : ℝ)
    (ha : 0 < scalarPolynomialPhaseCoefficientSq beta t) :
    ∫⁻ u : ℝ, r7TargetSquareDensity L beta Set.univ t u =
      ENNReal.ofReal
        ((1 + (scalarPolynomialPhaseCoefficientSq beta t / Real.exp (-L)) ^ 2) ^
          (-((1 : ℝ) / 2))) := by
  let a : ℝ := scalarPolynomialPhaseCoefficientSq beta t
  let eps : ℝ := Real.exp (-L)
  have ha' : 0 < a := by simpa [a] using ha
  have heps : 0 < eps := by dsimp [eps]; exact Real.exp_pos _
  have hscale : eps / a ≠ 0 := ne_of_gt (div_pos heps ha')
  have hint : Integrable (fun u : ℝ => (eps / a) *
      literalFibreWeight a eps (eps / a * u)) volume := by
    exact ((integrable_comp_mul_left_iff (literalFibreWeight a eps) hscale).mpr
      (literalFibreWeight_integrable a eps)).const_mul (eps / a)
  have hnonneg : ∀ u : ℝ, 0 ≤ (eps / a) *
      literalFibreWeight a eps (eps / a * u) := by
    intro u
    exact mul_nonneg (div_nonneg heps.le ha'.le)
      (literalFibreWeight_nonneg a eps _)
  change (∫⁻ u : ℝ, Set.univ.indicator (fun _ => ENNReal.ofReal ((eps / a) *
      literalFibreWeight a eps (eps / a * u))) u) =
    ENNReal.ofReal ((1 + (a / eps) ^ 2) ^ (-((1 : ℝ) / 2)))
  simp only [Set.indicator_univ]
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall hnonneg)]
  apply congrArg ENNReal.ofReal
  rw [integral_const_mul]
  exact integral_rescaled_literalFibreWeight_eq_gaussianFactor a eps ha' heps

end
end VPSP.R7TargetSquareFibreENNReal20260924

#print axioms VPSP.R7TargetSquareFibreENNReal20260924.lintegral_r7TargetSquareDensity_univ_eq_gaussianFactor
