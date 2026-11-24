import Research.NoiseSelectedRectification.R7CriticalEscapeHGRealCancellation20260924

/-!
# R7 critical escape h/g ENNReal lift

This file transports the finite, positive real h/g cancellation through the
factorwise `ENNReal.ofReal` expression defining the internal per-sign escape
density.  It is a pointwise identity on the positive escape carrier only.
-/

namespace VPSP.R7CriticalEscapeHGEnnrealLift20260924

open scoped ENNReal
open VPSP.R7CriticalEscapeHGAlgebra20260924
open VPSP.R7ConventionalEscapeCoordinateReference20260924
open VPSP.R7CriticalEscapeHGRealCancellation20260924
open VPSP.R7LogTailScalarEquation49Normalizer
noncomputable section

lemma criticalEscapeHGDensity_factor_pos
    (_L A r : ℝ) (hA : 0 < A) (hr : 0 < r) :
    0 < A * Real.exp (A * r) / (2 * Real.sqrt (Real.exp (A * r) - 1)) := by
  have hu : 0 < A * r := mul_pos hA hr
  have he : 0 < Real.exp (A * r) - 1 := by
    rw [← Real.exp_zero]
    exact sub_pos.mpr ((Real.exp_lt_exp).2 hu)
  positivity

lemma criticalEscapeHG_normalizer_factor_pos
    (L : ℝ) (hK : 0 < scalarEquation49K L ((1 : ℝ) / 2)) :
    0 < Real.exp (-L) / Real.sqrt (2 * Real.pi) *
      scalarEquation49K L ((1 : ℝ) / 2) := by
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  positivity

lemma criticalEscapeHG_gaussian_factor_pos (u : ℝ) :
    0 < Real.exp (-(Real.exp u - 1) / 2) / Real.sqrt (2 * Real.pi) := by
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  positivity

lemma criticalEscapeHG_softCutoff_pos (L u : ℝ) :
    0 < criticalEscapeSoftCutoff L u := by
  unfold criticalEscapeSoftCutoff
  positivity

/-- On `r > 0`, with positive scale and exact positive normalizer, the actual
per-sign `Bool × Lebesgue` internal escape density is the `ENNReal.ofReal` of
its four-factor real form. -/
lemma criticalEscapeHGDensity_eq_ofReal_realFactor
    (L A : ℝ) (s : EscapeSign) (r : ℝ)
    (hA : 0 < A) (hr : 0 < r)
    (hK : 0 < scalarEquation49K L ((1 : ℝ) / 2)) :
    criticalEscapeHGDensity L A (s, r) =
      ENNReal.ofReal (criticalEscapeHGRealFactor L A (A * r)) := by
  have hf : 0 ≤ A * Real.exp (A * r) /
      (2 * Real.sqrt (Real.exp (A * r) - 1)) :=
    (criticalEscapeHGDensity_factor_pos L A r hA hr).le
  have hb : 0 < Real.exp (-L) / Real.sqrt (2 * Real.pi) *
      scalarEquation49K L ((1 : ℝ) / 2) :=
    criticalEscapeHG_normalizer_factor_pos L hK
  have hg : 0 ≤ Real.exp (-(Real.exp (A * r) - 1) / 2) /
      Real.sqrt (2 * Real.pi) :=
    (criticalEscapeHG_gaussian_factor_pos (A * r)).le
  have hc : 0 ≤ criticalEscapeSoftCutoff L (A * r) :=
    (criticalEscapeHG_softCutoff_pos L (A * r)).le
  unfold criticalEscapeHGDensity
  simp only [hr, if_pos]
  rw [← ENNReal.ofReal_inv_of_pos hb]
  rw [← ENNReal.ofReal_mul hf]
  rw [← ENNReal.ofReal_mul (mul_nonneg hf (inv_nonneg.mpr hb.le))]
  rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hf (inv_nonneg.mpr hb.le)) hg)]
  rfl

/-- The lifted real cancellation gives the internal h/g/Dsoft form on the
positive escape carrier.  This has no TeX-density, cutoff, reference-change,
integral, or limit interpretation. -/
lemma criticalEscapeHGDensity_eq_ofReal_h_dsoft
    (L A : ℝ) (s : EscapeSign) (r : ℝ)
    (hA : 0 < A) (hr : 0 < r)
    (hK : 0 < scalarEquation49K L ((1 : ℝ) / 2)) :
    criticalEscapeHGDensity L A (s, r) =
      ENNReal.ofReal
        (A / (2 * scalarEquation49K L ((1 : ℝ) / 2)) *
          criticalEscapeH (A * r) *
            criticalEscapeDsoft (criticalEscapeG (A * r) - 2 * L)) := by
  rw [criticalEscapeHGDensity_eq_ofReal_realFactor L A s r hA hr hK]
  rw [criticalEscapeHGRealFactor_eq_h_dsoft L A (A * r) (mul_pos hA hr) hK]

end
end VPSP.R7CriticalEscapeHGEnnrealLift20260924

#print axioms VPSP.R7CriticalEscapeHGEnnrealLift20260924.criticalEscapeHGDensity_factor_pos
#print axioms VPSP.R7CriticalEscapeHGEnnrealLift20260924.criticalEscapeHG_normalizer_factor_pos
#print axioms VPSP.R7CriticalEscapeHGEnnrealLift20260924.criticalEscapeHG_gaussian_factor_pos
#print axioms VPSP.R7CriticalEscapeHGEnnrealLift20260924.criticalEscapeHG_softCutoff_pos
#print axioms VPSP.R7CriticalEscapeHGEnnrealLift20260924.criticalEscapeHGDensity_eq_ofReal_realFactor
#print axioms VPSP.R7CriticalEscapeHGEnnrealLift20260924.criticalEscapeHGDensity_eq_ofReal_h_dsoft
