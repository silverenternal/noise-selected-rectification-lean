import Research.NoiseSelectedRectification.R7FullPosteriorJointFibreENNReal20260924
import Research.NoiseSelectedRectification.R7FullPosteriorEscapeReferenceDensity20260924

/-!
# R7 critical full escape-reference density on one positive escape fibre

This atom evaluates the literal full escape-reference density using its actual
inverse and square/log Jacobian.  It does not identify a manuscript density.
-/

namespace VPSP.R7CriticalFullEscapeReferenceFibreENNReal20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.R7ConventionalEscapeCoordinateReference20260924
open VPSP.R7GlobalLogEscapeCOV20260924
open VPSP.R7AEInverseFactor20260924
open VPSP.R7EscapeBranchJacobian20260924
open VPSP.R7EscapeNormalMarginalFubini20260924
open VPSP.R7FullPosteriorEscapeReferenceDensity20260924
open VPSP.R7FullPosteriorJointFibreENNReal20260924
open VPSP.R7SkewBindConditionalTransport20260923
open VPSP.R7NormalizedFiniteWindowTransport20260923
open VPSP.R7SelectedRootTaggedCandidateDensity20260923
noncomputable section

/-- At a strictly positive escape coordinate and the critical exponent, the
actual full escape-reference density is the literal square/log Jacobian times
the full-`D` fixed-fibre expression at `t = exp (A*r) - 1`. -/
theorem fullEscapeReferenceDensity_critical_eq_explicit
    (L A : ℝ) (s : EscapeSign) (r : ℝ) (hA : 0 < A) (hr : 0 < r) :
    fullEscapeReferenceDensity L ((1 : ℝ) / 2) A (s, r) =
      ENNReal.ofReal
        (A * Real.exp (A * r) / (2 * Real.sqrt (Real.exp (A * r) - 1))) *
        r7PhysicalNormalizerInv L ((1 : ℝ) / 2) *
        ENNReal.ofReal
          (Real.exp (-(Real.exp (A * r) - 1) / 2) / Real.sqrt (2 * Real.pi)) *
        ENNReal.ofReal
          ((1 +
            (scalarPolynomialPhaseCoefficientSq ((1 : ℝ) / 2)
              (Real.exp (A * r) - 1) / Real.exp (-L)) ^ 2) ^
            (-((1 : ℝ) / 2))) := by
  have ht : 0 < unescapeScalar A r := unescapeScalar_pos hA hr
  unfold fullEscapeReferenceDensity escapeInverseDensity
  simp only [Set.mem_Ioi, hr, if_pos]
  change escapeSquareLogDensity A (s, r) *
    taggedNormalMarginal (D L ((1 : ℝ) / 2))
      (unescapeScalar A r, if s then 1 else -1) = _
  rw [taggedNormalMarginal_D_eq_normalizer_mul_outer_mul_gaussianFactor
    L ((1 : ℝ) / 2) (unescapeScalar A r) (if s then 1 else -1) ht]
  unfold escapeSquareLogDensity unescapeScalar
  ac_rfl

end
end VPSP.R7CriticalFullEscapeReferenceFibreENNReal20260924

#print axioms VPSP.R7CriticalFullEscapeReferenceFibreENNReal20260924.fullEscapeReferenceDensity_critical_eq_explicit
