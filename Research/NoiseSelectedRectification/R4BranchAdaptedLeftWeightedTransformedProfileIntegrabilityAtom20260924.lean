import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedLeftWeightedHalflineMajorantAtom20260924

/-!
# Integrability of the weighted fixed R4 left profile

This analytic atom proves only the finite positive-ray mass of the fixed
left-contact profile.
-/

namespace VPSP.R4BranchAdaptedLeftWeightedTransformedProfileIntegrabilityAtom20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedLeftTransformedMajorantAtom20260924
open VPSP.R4BranchAdaptedLeftWeightedHalflineMajorantAtom20260924

/-- The fixed weighted left profile has finite Lebesgue mass on the positive
ray whenever the contact order is positive and the weight exponent is
nonnegative. -/
theorem integrableOn_leftWeightedTransformedProfile_Ioi {m n : ℕ} {α : ℝ}
    (hm : 0 < m) (hα : 0 ≤ α) :
    Integrable (leftWeightedTransformedProfile m n α) (volume.restrict (Ioi 0)) := by
  have hp : (1 : ℝ) ≤ 2 * (m : ℝ) := by
    exact_mod_cast (show 1 ≤ 2 * m by omega)
  have hα' : -1 < α := by linarith
  have hb : 0 < ((2 : ℝ) ^ (2 * n))⁻¹ / 2 := by positivity
  have hstandard := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (2 * m : ℝ))
    (s := α) (hs := hα') hp hb
  refine hstandard.congr_fun (fun u hu => ?_) measurableSet_Ioi
  rw [show leftWeightedTransformedProfile m n α u =
      |u| ^ α * Real.exp (-(u ^ (2 * m) / (2 : ℝ) ^ (2 * n)) / 2) by rfl,
    abs_of_pos hu]
  rw [← Real.rpow_natCast (x := u) (n := 2 * m)]
  push_cast
  congr 2
  field_simp

#print axioms integrableOn_leftWeightedTransformedProfile_Ioi

end

end VPSP.R4BranchAdaptedLeftWeightedTransformedProfileIntegrabilityAtom20260924
