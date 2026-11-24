import Research.NoiseSelectedRectification.R7LogTailScalarEquation49Normalizer
import Research.NoiseSelectedRectification.R7ScalarSquareCoordinateAtom
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Scoped exact evaluation of the scalar equation-(49) tail weight

This module evaluates the literal un-cut equation-(49) Mellin weight only at
`β = 1`.  It is a checkable special case of the expected Beta/Gamma constant;
it does not provide a general-`β` Euler-Beta substitution.
-/

namespace VPSP.R7LogTailScalarBetaEvaluation

open MeasureTheory Set
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7ScalarSquareCoordinateAtom

noncomputable section

/-- At `β = 1`, the un-cut scalar equation-(49) integral has its exact
Gamma-product value.  The proof uses the already formalized square-coordinate
identity and Mathlib's improper Cauchy integral; no moving-cutoff claim is
made here. -/
theorem setIntegral_scalarEquation49Weight_one_eq_gamma_product :
    (∫ t in Ioi (0 : ℝ), scalarEquation49Weight 1 t) =
      Real.Gamma ((1 : ℝ) / 2) * Real.Gamma ((1 : ℝ) / 2) / Real.Gamma 1 := by
  have hsq := integral_even_sq_eq_integral_Ioi_rpow
    (fun t : ℝ => (1 + t) ^ (-((1 : ℝ))))
  have hleft : (∫ t in Ioi (0 : ℝ), scalarEquation49Weight 1 t) = Real.pi := by
    change (∫ t in Ioi (0 : ℝ), t ^ (-((1 : ℝ) / 2)) * (1 + t) ^ (-((1 : ℝ)))) = Real.pi
    rw [← hsq]
    have hfun : (fun y : ℝ => (1 + y ^ 2) ^ (-((1 : ℝ)))) =
        fun y : ℝ => (1 + y ^ 2)⁻¹ := by
      funext y
      rw [Real.rpow_neg_one]
    rw [hfun, integral_univ_inv_one_add_sq]
  rw [hleft, Real.Gamma_one_half_eq, Real.Gamma_one]
  rw [div_one, ← sq]
  exact (Real.sq_sqrt (le_of_lt Real.pi_pos)).symm

end

end VPSP.R7LogTailScalarBetaEvaluation

#print axioms VPSP.R7LogTailScalarBetaEvaluation.setIntegral_scalarEquation49Weight_one_eq_gamma_product
