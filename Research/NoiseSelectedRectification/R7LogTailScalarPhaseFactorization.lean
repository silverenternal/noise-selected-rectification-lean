import Research.NoiseSelectedRectification.R7LogTailScalarGaussianNormalizer

/-!
# Scalar phase factorization behind the R7 log-tail normalizer

This module formalizes the exact scalar algebra which turns the Gaussian
fibre normalizer into the soft-cutoff phase used in equation (49) of the
active fixed-matrix manuscript.  It is a literal `d = 1`, `A = 1` member of
that family.  It does not assert the remaining tangential integration or any
asymptotic conclusion.
-/

namespace VPSP.R7LogTailScalarPhaseFactorization

open MeasureTheory
open VPSP.R7LogTailScalarGaussianNormalizer

noncomputable section

/-- The scalar coefficient in the `d = 1` polynomial log-tail family. -/
def scalarPolynomialPhaseCoefficient (beta x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / 2) * (1 + x ^ 2) ^ beta

/-- The scalar `S_L(x²)` phase after writing `ε = exp (-L)`. -/
def scalarLogTailPhase (L beta x : ℝ) : ℝ :=
  x ^ 2 - 2 * L - 2 * beta * Real.log (1 + x ^ 2)

/-- The exact squared precision is `exp (-S_L)`. -/
theorem coefficient_div_exp_neg_sq_eq_exp_neg_phase (L beta x : ℝ) :
    (scalarPolynomialPhaseCoefficient beta x / Real.exp (-L)) ^ 2 =
      Real.exp (-scalarLogTailPhase L beta x) := by
  have hbase : 0 < 1 + x ^ 2 := by positivity
  unfold scalarPolynomialPhaseCoefficient scalarLogTailPhase
  rw [show (1 + x ^ 2) ^ beta = Real.exp (Real.log (1 + x ^ 2) * beta) by
    rw [Real.rpow_def_of_pos hbase beta]]
  rw [div_eq_mul_inv, ← Real.exp_neg]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]
  congr 1
  ring

/-- The scalar Gaussian-prior fibre normalizer is exactly the negative-phase
soft cutoff.  This is the conditional normal integral occurring before the
remaining `x` (or `t=x²`) integration in equation (49). -/
theorem scalarGaussianFibreNormalizer_eq_negativePhaseSoftCutoff
    (L beta x : ℝ) :
    (∫ y : ℝ,
      scalarStandardGaussianDensity y *
        scalarLogTailFibreLikelihood
          (scalarPolynomialPhaseCoefficient beta x) (Real.exp (-L)) y) =
      (1 + Real.exp (-scalarLogTailPhase L beta x)) ^ (-((1 : ℝ) / 2)) := by
  rw [integral_scalarStandardGaussian_mul_scalarLogTailFibreLikelihood,
    coefficient_div_exp_neg_sq_eq_exp_neg_phase]

/-- Factoring the negative-phase scalar normalizer produces the positive
soft-cutoff form.  This is the exact cancellation algebra used after the
fibre integral in the active manuscript. -/
theorem negativePhaseSoftCutoff_eq_exp_half_phase_mul_positiveSoftCutoff
    (s : ℝ) :
    (1 + Real.exp (-s)) ^ (-((1 : ℝ) / 2)) =
      Real.exp (s / 2) * (1 + Real.exp s) ^ (-((1 : ℝ) / 2)) := by
  have hpos : 0 < 1 + Real.exp s := by positivity
  have hrewrite : 1 + Real.exp (-s) = Real.exp (-s) * (1 + Real.exp s) := by
    rw [Real.exp_neg]
    field_simp
    ring
  rw [hrewrite, Real.mul_rpow (Real.exp_nonneg _) hpos.le]
  have hpow : Real.exp (-s) ^ (-((1 : ℝ) / 2)) = Real.exp (s / 2) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _) _, Real.log_exp]
    congr 1
    ring
  rw [hpow]

/-- Combined literal scalar form of the equation-(49) fibre calculation. -/
theorem scalarGaussianFibreNormalizer_eq_phaseFactoredSoftCutoff
    (L beta x : ℝ) :
    (∫ y : ℝ,
      scalarStandardGaussianDensity y *
        scalarLogTailFibreLikelihood
          (scalarPolynomialPhaseCoefficient beta x) (Real.exp (-L)) y) =
      Real.exp (scalarLogTailPhase L beta x / 2) *
        (1 + Real.exp (scalarLogTailPhase L beta x)) ^ (-((1 : ℝ) / 2)) := by
  rw [scalarGaussianFibreNormalizer_eq_negativePhaseSoftCutoff,
    negativePhaseSoftCutoff_eq_exp_half_phase_mul_positiveSoftCutoff]

end

end VPSP.R7LogTailScalarPhaseFactorization

#print axioms VPSP.R7LogTailScalarPhaseFactorization.coefficient_div_exp_neg_sq_eq_exp_neg_phase
#print axioms VPSP.R7LogTailScalarPhaseFactorization.scalarGaussianFibreNormalizer_eq_negativePhaseSoftCutoff
#print axioms VPSP.R7LogTailScalarPhaseFactorization.negativePhaseSoftCutoff_eq_exp_half_phase_mul_positiveSoftCutoff
#print axioms VPSP.R7LogTailScalarPhaseFactorization.scalarGaussianFibreNormalizer_eq_phaseFactoredSoftCutoff
