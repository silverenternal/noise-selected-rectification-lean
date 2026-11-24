import Research.NoiseSelectedRectification.R7LogTailScalarEquation49Normalizer

/-!
# R7 scalar manuscript normalizer: reverse physical scaling bridge
-/
namespace VPSP.R7ScalarManuscriptNormalizerScaleBridgeAtom
open MeasureTheory
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarGaussianNormalizer
open VPSP.R7LogTailScalarPhaseFactorization
noncomputable section

/-- The literal equation-(49) normalizer is exactly the physical iterated
Gaussian tilt normalizer after restoring its displayed scale factor. -/
theorem scalarEquation49K_eq_rescaled_iteratedGaussianTiltNormalizer
    (L beta : ℝ) :
    scalarEquation49K L beta =
      (Real.sqrt (2 * Real.pi) * Real.exp L) *
        (∫ x : ℝ, scalarStandardGaussianDensity x *
          (∫ y : ℝ, scalarStandardGaussianDensity y *
            scalarLogTailFibreLikelihood
              (scalarPolynomialPhaseCoefficient beta x) (Real.exp (-L)) y)) := by
  rw [scalar_iteratedGaussianTiltNormalizer_eq_equation49]
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hexp : Real.exp L ≠ 0 := (Real.exp_pos _).ne'
  have hcancel : Real.exp L * Real.exp (-L) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  field_simp [hpi, hexp]
  rw [mul_assoc, hcancel, mul_one]
end
end VPSP.R7ScalarManuscriptNormalizerScaleBridgeAtom
#print axioms VPSP.R7ScalarManuscriptNormalizerScaleBridgeAtom.scalarEquation49K_eq_rescaled_iteratedGaussianTiltNormalizer
