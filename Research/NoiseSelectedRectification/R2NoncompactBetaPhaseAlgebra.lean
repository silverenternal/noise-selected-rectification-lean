import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Algebraic phase boundary for the noncompact Gaussian witness

For `F_beta(x,y) = exp(-beta*x^2) * y`, the analytic argument has a
candidate remote exponent `1 / (2*beta)`.  This file deliberately records
only the exact algebra at the threshold `beta = 1/2`; it does not assert the
integral asymptotics, which remain in the conventional proof evidence.
-/

namespace VPSP.R2NoncompactBetaPhaseAlgebra

noncomputable section

/-- Remote-tail power predicted by the endpoint rescaling. -/
def remoteExponent (beta : Real) : Real := (2 * beta)⁻¹

theorem subcritical_iff_positive_local_gap {beta : Real} :
    beta < 1 / 2 ↔ 0 < 1 - 2 * beta := by
  constructor <;> intro h <;> nlinarith

theorem critical_iff_zero_local_gap {beta : Real} :
    beta = 1 / 2 ↔ 1 - 2 * beta = 0 := by
  constructor <;> intro h <;> nlinarith

theorem supercritical_iff_negative_local_gap {beta : Real} :
    1 / 2 < beta ↔ 1 - 2 * beta < 0 := by
  constructor <;> intro h <;> nlinarith

theorem remoteExponent_pos {beta : Real} (hbeta : 0 < beta) :
    0 < remoteExponent beta := by
  unfold remoteExponent
  positivity

/-- Above the phase boundary the remote power is strictly between zero and
one, so it decays more slowly than the local normal `epsilon` power. -/
theorem remoteExponent_lt_one {beta : Real} (hbeta : 1 / 2 < beta) :
    remoteExponent beta < 1 := by
  unfold remoteExponent
  have hden : 1 < 2 * beta := by linarith
  rw [inv_lt_one₀ (by linarith)]
  exact hden

theorem remoteExponent_eq_one_iff {beta : Real} (hbeta : 0 < beta) :
    remoteExponent beta = 1 ↔ beta = 1 / 2 := by
  unfold remoteExponent
  constructor
  · intro h
    have hne : 2 * beta ≠ 0 := by positivity
    apply (eq_div_iff (by norm_num : (2 : Real) ≠ 0)).mpr
    field_simp [hne] at h
    linarith
  · intro h
    rw [h]
    norm_num

end
end VPSP.R2NoncompactBetaPhaseAlgebra

#print axioms VPSP.R2NoncompactBetaPhaseAlgebra.remoteExponent_lt_one
