import Mathlib

/-!
# Integrability of the weighted fixed R4 right profile

This analytic atom proves only the finite positive-ray mass of the fixed
right-contact profile.  It is independent of a change of variables,
full-line integration, and display (13).
-/

namespace VPSP.R4BranchAdaptedRightWeightedTransformedProfileIntegrabilityAtom20260924

noncomputable section

open MeasureTheory Set

/-- The fixed weighted profile associated with the right contact after its
natural scaling. -/
def rightWeightedTransformedProfile (m n : ℕ) (α v : ℝ) : ℝ :=
  |v| ^ α * Real.exp (-(v ^ (2 * n) / (2 : ℝ) ^ (2 * m)) / 2)

/-- The fixed weighted right profile has finite Lebesgue mass on the positive
ray whenever the right-contact order is positive and the weight exponent is
nonnegative.  The frozen left order `m` is unrestricted. -/
theorem integrableOn_rightWeightedTransformedProfile_Ioi {m n : ℕ} {α : ℝ}
    (hn : 0 < n) (hα : 0 ≤ α) :
    Integrable (rightWeightedTransformedProfile m n α) (volume.restrict (Ioi 0)) := by
  have hp : (1 : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast (show 1 ≤ 2 * n by omega)
  have hα' : -1 < α := by linarith
  have hb : 0 < ((2 : ℝ) ^ (2 * m))⁻¹ / 2 := by positivity
  have hstandard := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (2 * n : ℝ))
    (s := α) (hs := hα') hp hb
  refine hstandard.congr_fun (fun v hv => ?_) measurableSet_Ioi
  rw [show rightWeightedTransformedProfile m n α v =
      |v| ^ α * Real.exp (-(v ^ (2 * n) / (2 : ℝ) ^ (2 * m)) / 2) by rfl,
    abs_of_pos hv]
  rw [← Real.rpow_natCast (x := v) (n := 2 * n)]
  push_cast
  congr 2
  field_simp

#print axioms integrableOn_rightWeightedTransformedProfile_Ioi

end

end VPSP.R4BranchAdaptedRightWeightedTransformedProfileIntegrabilityAtom20260924
