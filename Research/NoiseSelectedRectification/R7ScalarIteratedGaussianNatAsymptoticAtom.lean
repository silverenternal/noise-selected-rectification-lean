import Research.NoiseSelectedRectification.R7ScalarManuscriptNormalizerScaleBridgeAtom
import Research.NoiseSelectedRectification.R7CriticalNormalizerNatAsymptoticAtom

/-!
# R7 literal scalar iterated-Gaussian normalizer: natural-cutoff asymptotic

For any selected nonnegative critical roots at the integer cutoffs, the literal
iterated Gaussian fibre integral, restored by its exact physical factor
`sqrt (2*pi) * exp n`, has logarithmic leading ratio one.  This is a scalar
identity-plus-limit result only.
-/
namespace VPSP.R7ScalarIteratedGaussianNatAsymptoticAtom

open Filter MeasureTheory
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarGaussianNormalizer
open VPSP.R7LogTailScalarPhaseFactorization
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7ScalarManuscriptNormalizerScaleBridgeAtom
open VPSP.R7CriticalNormalizerNatAsymptoticAtom

noncomputable section

/-- At selected nonnegative literal critical roots, the iterated scalar
Gaussian fibre integral has unit leading logarithmic ratio after the exact
physical restoration factor `sqrt (2*pi) * exp n`. -/
theorem tendsto_rescaled_iteratedGaussianTiltNormalizer_div_log_nat
    (T : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ, scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto
      (fun n : ℕ =>
        ((Real.sqrt (2 * Real.pi) * Real.exp (n : ℝ)) *
          (∫ x : ℝ, scalarStandardGaussianDensity x *
            (∫ y : ℝ, scalarStandardGaussianDensity y *
              scalarLogTailFibreLikelihood
                (scalarPolynomialPhaseCoefficient ((1 : ℝ) / 2) x)
                (Real.exp (-(n : ℝ))) y))) /
          Real.log (n : ℝ))
      atTop (nhds 1) := by
  have hK := tendsto_critical_normalizer_div_log_nat T hT hroot
  apply hK.congr'
  filter_upwards with n
  rw [← scalarEquation49K_eq_rescaled_iteratedGaussianTiltNormalizer]

end
end VPSP.R7ScalarIteratedGaussianNatAsymptoticAtom

#print axioms VPSP.R7ScalarIteratedGaussianNatAsymptoticAtom.tendsto_rescaled_iteratedGaussianTiltNormalizer_div_log_nat
