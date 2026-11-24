import Research.NoiseSelectedRectification.R7LogTailScalarPhaseFactorization
import Research.NoiseSelectedRectification.R7ScalarSquareCoordinateAtom

/-!
# Exact scalar equation-(49) normalizer identity

This module assembles the already verified scalar Gaussian fibre integral,
its phase factorization, and the exact square-coordinate formula.  For the
literal `d = 1, A = 1` log-tail model it proves the exact reduction of the
outer (iterated) Gaussian normalizer to the `t = x^2` integral in manuscript
equation (49).  The theorem concerns the iterated integral, so no unproved
Fubini interchange is hidden in its statement.

It does not prove integrability of the remaining `t` integral, its
asymptotics, root estimates, or total-variation claims.
-/

namespace VPSP.R7LogTailScalarEquation49Normalizer

open MeasureTheory Set
open VPSP.R7LogTailScalarGaussianNormalizer
open VPSP.R7LogTailScalarPhaseFactorization
open VPSP.R7ScalarSquareCoordinateAtom

noncomputable section

/-- The scalar remaining weight in equation (49), for `d = 1, A = 1`. -/
def scalarEquation49Weight (beta t : ℝ) : ℝ :=
  t ^ (-((1 : ℝ) / 2)) * (1 + t) ^ (-beta)

/-- The scalar soft cutoff `D_A(S)` in equation (49), with `A = 1`. -/
def scalarEquation49SoftCutoff (s : ℝ) : ℝ :=
  (1 + Real.exp s) ^ (-((1 : ℝ) / 2))

/-- The scalar `K_{A,L}` from equation (49). -/
def scalarEquation49K (L beta : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ),
    scalarEquation49Weight beta t * scalarEquation49SoftCutoff (scalarLogTailPhase L beta (Real.sqrt t))

/-- The pointwise cancellation of the Gaussian `x` density with the
phase-factored fibre normalizer. -/
theorem scalarGaussianDensity_mul_phaseFactoredFibre_eq
    (L beta x : ℝ) :
    scalarStandardGaussianDensity x *
        (∫ y : ℝ,
          scalarStandardGaussianDensity y *
            scalarLogTailFibreLikelihood
              (scalarPolynomialPhaseCoefficient beta x) (Real.exp (-L)) y) =
      Real.exp (-L) / Real.sqrt (2 * Real.pi) *
        (1 + x ^ 2) ^ (-beta) * scalarEquation49SoftCutoff (scalarLogTailPhase L beta x) := by
  rw [scalarGaussianFibreNormalizer_eq_phaseFactoredSoftCutoff]
  unfold scalarStandardGaussianDensity scalarEquation49SoftCutoff scalarLogTailPhase
  have hbase : 0 < 1 + x ^ 2 := by positivity
  have hpow_neg : (1 + x ^ 2) ^ (-beta) = Real.exp (Real.log (1 + x ^ 2) * (-beta)) := by
    rw [Real.rpow_def_of_pos hbase (-beta)]
  have hprod :
      Real.exp (-x ^ 2 / 2) *
          Real.exp ((x ^ 2 - 2 * L - 2 * beta * Real.log (1 + x ^ 2)) / 2) =
        Real.exp (-L) * (1 + x ^ 2) ^ (-beta) := by
    rw [hpow_neg]
    calc
      Real.exp (-x ^ 2 / 2) *
          Real.exp ((x ^ 2 - 2 * L - 2 * beta * Real.log (1 + x ^ 2)) / 2) =
          Real.exp (-L - beta * Real.log (1 + x ^ 2)) := by
            rw [← Real.exp_add]
            congr 1
            ring
      _ = Real.exp (-L) * Real.exp (Real.log (1 + x ^ 2) * -beta) := by
            rw [← Real.exp_add]
            congr 1
            ring
  calc
    Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi) *
          (Real.exp ((x ^ 2 - 2 * L - 2 * beta * Real.log (1 + x ^ 2)) / 2) *
            (1 + Real.exp (x ^ 2 - 2 * L - 2 * beta * Real.log (1 + x ^ 2))) ^ (-((1 : ℝ) / 2))) =
        (Real.exp (-x ^ 2 / 2) *
          Real.exp ((x ^ 2 - 2 * L - 2 * beta * Real.log (1 + x ^ 2)) / 2)) /
          Real.sqrt (2 * Real.pi) *
            (1 + Real.exp (x ^ 2 - 2 * L - 2 * beta * Real.log (1 + x ^ 2))) ^ (-((1 : ℝ) / 2)) := by ring
    _ = _ := by rw [hprod]; ring

/-- The remaining factor is an even function of `x`, with its literal
`t=x²` form. -/
theorem integral_scalarGaussianDensity_mul_phaseFactoredFibre_eq_square
    (L beta : ℝ) :
    (∫ x : ℝ,
      scalarStandardGaussianDensity x *
        (∫ y : ℝ,
          scalarStandardGaussianDensity y *
            scalarLogTailFibreLikelihood
              (scalarPolynomialPhaseCoefficient beta x) (Real.exp (-L)) y)) =
      Real.exp (-L) / Real.sqrt (2 * Real.pi) *
        ∫ t in Ioi (0 : ℝ),
          t ^ (-((1 : ℝ) / 2)) *
            ((1 + t) ^ (-beta) * scalarEquation49SoftCutoff (scalarLogTailPhase L beta (Real.sqrt t))) := by
  rw [show (∫ x : ℝ,
      scalarStandardGaussianDensity x *
        (∫ y : ℝ,
          scalarStandardGaussianDensity y *
            scalarLogTailFibreLikelihood
              (scalarPolynomialPhaseCoefficient beta x) (Real.exp (-L)) y)) =
      ∫ x : ℝ, Real.exp (-L) / Real.sqrt (2 * Real.pi) *
        ((1 + x ^ 2) ^ (-beta) * scalarEquation49SoftCutoff (scalarLogTailPhase L beta x)) by
      apply integral_congr_ae
      filter_upwards [] with x
      simpa [mul_assoc] using scalarGaussianDensity_mul_phaseFactoredFibre_eq L beta x]
  rw [integral_const_mul]
  congr 1
  calc
    (∫ x : ℝ, (1 + x ^ 2) ^ (-beta) * scalarEquation49SoftCutoff (scalarLogTailPhase L beta x)) =
        ∫ x : ℝ, ((1 + x ^ 2) ^ (-beta) *
          scalarEquation49SoftCutoff (scalarLogTailPhase L beta (Real.sqrt (x ^ 2)))) := by
            apply integral_congr_ae
            filter_upwards [] with x
            have hphase : scalarLogTailPhase L beta (Real.sqrt (x ^ 2)) =
                scalarLogTailPhase L beta x := by
              unfold scalarLogTailPhase
              rw [Real.sq_sqrt (sq_nonneg x)]
            rw [hphase]
    _ = ∫ t in Ioi (0 : ℝ), t ^ (-((1 : ℝ) / 2)) *
          ((1 + t) ^ (-beta) * scalarEquation49SoftCutoff (scalarLogTailPhase L beta (Real.sqrt t))) := by
            simpa only using (integral_even_sq_eq_integral_Ioi_rpow
              (fun t => (1 + t) ^ (-beta) *
                scalarEquation49SoftCutoff (scalarLogTailPhase L beta (Real.sqrt t))))

/-- Exact scalar `d=1,A=1` equation-(49) normalizer reduction.  This is
stated for the iterated product integral, whose inner fibre integral is the
normalized Gaussian-prior calculation already proved in the imported atom. -/
theorem scalar_iteratedGaussianTiltNormalizer_eq_equation49
    (L beta : ℝ) :
    (∫ x : ℝ,
      scalarStandardGaussianDensity x *
        (∫ y : ℝ,
          scalarStandardGaussianDensity y *
            scalarLogTailFibreLikelihood
              (scalarPolynomialPhaseCoefficient beta x) (Real.exp (-L)) y)) =
      Real.exp (-L) / Real.sqrt (2 * Real.pi) * scalarEquation49K L beta := by
  rw [integral_scalarGaussianDensity_mul_phaseFactoredFibre_eq_square]
  unfold scalarEquation49K scalarEquation49Weight
  simp only [mul_assoc]

end

end VPSP.R7LogTailScalarEquation49Normalizer

#print axioms VPSP.R7LogTailScalarEquation49Normalizer.scalarGaussianDensity_mul_phaseFactoredFibre_eq
#print axioms VPSP.R7LogTailScalarEquation49Normalizer.integral_scalarGaussianDensity_mul_phaseFactoredFibre_eq_square
#print axioms VPSP.R7LogTailScalarEquation49Normalizer.scalar_iteratedGaussianTiltNormalizer_eq_equation49
