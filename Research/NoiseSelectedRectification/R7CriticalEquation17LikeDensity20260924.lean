import Research.NoiseSelectedRectification.R7CriticalFullEscapeReferenceFibreENNReal20260924
import Research.NoiseSelectedRectification.R7PhysicalNormalizerPhaseBridge20260918
import Research.NoiseSelectedRectification.R7FullPosteriorCriticalNormalMarginal20260924

/-!
# R7 critical equation-(17)-like density on the actual escape reference

This defines a Lean-side, critical density in the equation-(17) algebraic
shape, with its Boolean counting-sign reference and strict positive escape
carrier explicit.  It is not a claim that this is the manuscript's `q_L`.
-/

namespace VPSP.R7CriticalEquation17LikeDensity20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.R7ConventionalEscapeCoordinateReference20260924
open VPSP.R7FullPosteriorEscapeReferenceDensity20260924
open VPSP.R7CriticalFullEscapeReferenceFibreENNReal20260924
open VPSP.R7FullPosteriorCriticalNormalMarginal20260924
open VPSP.R7NormalizedFiniteWindowTransport20260923
open VPSP.R7PhysicalNormalizerPhaseBridge20260918
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7SkewBindConditionalTransport20260923
noncomputable section

/-- The critical equation-(17)-like expression on the actual Bool×Lebesgue
escape reference. Both Boolean signs carry this same density; positivity of
the real coordinate is explicit, and the value is zero outside that carrier. -/
noncomputable def criticalEquation17LikeDensity (L A : ℝ) : EscapeSign × ℝ → ENNReal :=
  fun z => if 0 < z.2 then
    ENNReal.ofReal
      (A * Real.exp (A * z.2) / (2 * Real.sqrt (Real.exp (A * z.2) - 1))) *
      (ENNReal.ofReal
        (Real.exp (-L) / Real.sqrt (2 * Real.pi) *
          scalarEquation49K L ((1 : ℝ) / 2)))⁻¹ *
      ENNReal.ofReal
        (Real.exp (-(Real.exp (A * z.2) - 1) / 2) / Real.sqrt (2 * Real.pi)) *
      ENNReal.ofReal
        ((1 +
          ((Real.exp (-(Real.exp (A * z.2) - 1) / 2) *
            Real.sqrt (1 + (Real.exp (A * z.2) - 1))) / Real.exp (-L)) ^ 2) ^
          (-((1 : ℝ) / 2)))
    else 0

/-- On the actual positive escape carrier, the full critical escape-reference
density equals the Lean equation-(17)-like expression. This is an exact
finite-parameter algebraic bridge; it is not an identification with the TeX
object named `q_L`. -/
theorem fullEscapeReferenceDensity_critical_eq_equation17LikeDensity
    (L A : ℝ) (s : EscapeSign) (r : ℝ) (hA : 0 < A) (hr : 0 < r) :
    fullEscapeReferenceDensity L ((1 : ℝ) / 2) A (s, r) =
      criticalEquation17LikeDensity L A (s, r) := by
  rw [fullEscapeReferenceDensity_critical_eq_explicit L A s r hA hr]
  unfold criticalEquation17LikeDensity
  simp only [hr, if_pos]
  have hnorm : r7PhysicalNormalizerInv L ((1 : ℝ) / 2) =
      (ENNReal.ofReal
        (Real.exp (-L) / Real.sqrt (2 * Real.pi) *
          scalarEquation49K L ((1 : ℝ) / 2)))⁻¹ := by
    unfold r7PhysicalNormalizerInv
    rw [scalarPhysicalIteratedNormalizer_eq_exp_neg_scale_mul_K]
  rw [hnorm]
  rw [scalarPolynomialPhaseCoefficientSq_critical_eq_manuscript]

end
end VPSP.R7CriticalEquation17LikeDensity20260924

#print axioms VPSP.R7CriticalEquation17LikeDensity20260924.fullEscapeReferenceDensity_critical_eq_equation17LikeDensity
