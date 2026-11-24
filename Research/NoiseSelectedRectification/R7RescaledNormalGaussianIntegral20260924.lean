import Research.NoiseSelectedRectification.R7FullPosteriorCriticalNormalMarginal20260924

/-!
# R7 rescaled normal Gaussian integral

This is the real-valued fixed-fibre calculation underneath the target normal
coordinate.  It combines the checked positive normal-rescaling Jacobian with
the existing literal Gaussian--likelihood integral.  It does not turn the
result into an `ENNReal` normal marginal of `D`.
-/

namespace VPSP.R7RescaledNormalGaussianIntegral20260924

open MeasureTheory Set
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7LogTailScalarGaussianNormalizer
open VPSP.R7LiteralWeightedNormalFibreMap20260923
noncomputable section

/-- The literal rescaled normal fibre has the explicit Gaussian factor.  The
left side retains the positive normal-coordinate Jacobian `eps / a`; this is
the real density underlying `r7TargetSquareDensity` on its unbounded target
window. -/
theorem integral_rescaled_literalFibreWeight_eq_gaussianFactor
    (a eps : ℝ) (ha : 0 < a) (heps : 0 < eps) :
    (eps / a) * ∫ u : ℝ,
      literalFibreWeight a eps (eps / a * u) =
      (1 + (a / eps) ^ 2) ^ (-((1 : ℝ) / 2)) := by
  rw [← integral_scalarStandardGaussian_mul_scalarLogTailFibreLikelihood a eps]
  simpa [literalFibreWeight] using
    (integral_comp_normalRescale_mul (fun _ : ℝ => 1)
      (literalFibreWeight a eps) ha heps).symm

end
end VPSP.R7RescaledNormalGaussianIntegral20260924

#print axioms VPSP.R7RescaledNormalGaussianIntegral20260924.integral_rescaled_literalFibreWeight_eq_gaussianFactor
