import Research.NoiseSelectedRectification.R7CriticalEscapeHGAlgebra20260924

/-!
# R7 critical escape real-factor cancellation

This file proves a finite-parameter real identity for the four real factors
underlying the internal per-sign h/g escape density. It deliberately does not
lift that identity through `ENNReal.ofReal`, identify a TeX density, or state
an integration or convergence result.
-/

namespace VPSP.R7CriticalEscapeHGRealCancellation20260924
open scoped ENNReal
open VPSP.R7CriticalEscapeHGAlgebra20260924
open VPSP.R7LogTailScalarEquation49Normalizer
noncomputable section

lemma sqrt_exp_sub_one_eq_exp_half_mul_sqrt_one_sub_exp_neg (u : ℝ) (hu : 0 < u) :
    Real.sqrt (Real.exp u - 1) =
      Real.exp (u / 2) * Real.sqrt (1 - Real.exp (-u)) := by
  have he : 0 < Real.exp u - 1 := by
    rw [← Real.exp_zero]
    exact sub_pos.mpr ((Real.exp_lt_exp).2 hu)
  have hn : 0 < 1 - Real.exp (-u) := by
    rw [← Real.exp_zero]
    exact sub_pos.mpr ((Real.exp_lt_exp).2 (neg_lt_zero.mpr hu))
  have hs : (Real.sqrt (Real.exp u - 1)) ^ 2 =
      (Real.exp (u / 2) * Real.sqrt (1 - Real.exp (-u))) ^ 2 := by
    rw [Real.sq_sqrt he.le, mul_pow, Real.sq_sqrt hn.le]
    rw [show (Real.exp (u / 2)) ^ 2 = Real.exp u by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring]
    rw [Real.exp_neg]
    field_simp [Real.exp_ne_zero]
  have hl : 0 ≤ Real.sqrt (Real.exp u - 1) := Real.sqrt_nonneg _
  have hr : 0 ≤ Real.exp (u / 2) * Real.sqrt (1 - Real.exp (-u)) :=
    mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  nlinarith

lemma exp_div_sqrt_exp_sub_one_eq_exp_half_mul_h (u : ℝ) (hu : 0 < u) :
    Real.exp u / Real.sqrt (Real.exp u - 1) =
      Real.exp (u / 2) * criticalEscapeH u := by
  have he : 0 < Real.exp u - 1 := by
    rw [← Real.exp_zero]
    exact sub_pos.mpr ((Real.exp_lt_exp).2 hu)
  have hn : 0 < 1 - Real.exp (-u) := by
    rw [← Real.exp_zero]
    exact sub_pos.mpr ((Real.exp_lt_exp).2 (neg_lt_zero.mpr hu))
  rw [criticalEscapeH]
  rw [Real.rpow_neg hn.le, ← Real.sqrt_eq_rpow]
  rw [sqrt_exp_sub_one_eq_exp_half_mul_sqrt_one_sub_exp_neg u hu]
  rw [show Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) by
    rw [← Real.exp_add]
    congr 1
    ring]
  field_simp [Real.sqrt_ne_zero'.mpr he, Real.exp_ne_zero]

lemma normalizer_gaussian_cancel (L K x : ℝ) (hK : 0 < K) :
    (Real.exp (-L) / Real.sqrt (2 * Real.pi) * K)⁻¹ *
      (Real.exp (-x / 2) / Real.sqrt (2 * Real.pi)) =
    Real.exp (L - x / 2) / K := by
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  field_simp [hs.ne', hK.ne']
  rw [← Real.exp_add]
  congr 1
  ring

noncomputable def criticalEscapeHGRealFactor (L A u : ℝ) : ℝ :=
  (A * Real.exp u / (2 * Real.sqrt (Real.exp u - 1))) *
    (Real.exp (-L) / Real.sqrt (2 * Real.pi) * scalarEquation49K L ((1 : ℝ) / 2))⁻¹ *
    (Real.exp (-(Real.exp u - 1) / 2) / Real.sqrt (2 * Real.pi)) *
    criticalEscapeSoftCutoff L u

lemma criticalEscapeHGRealFactor_eq_h_dsoft
    (L A u : ℝ) (hu : 0 < u)
    (hK : 0 < scalarEquation49K L ((1 : ℝ) / 2)) :
    criticalEscapeHGRealFactor L A u =
      A / (2 * scalarEquation49K L ((1 : ℝ) / 2)) *
        criticalEscapeH u * criticalEscapeDsoft (criticalEscapeG u - 2 * L) := by
  unfold criticalEscapeHGRealFactor
  rw [show (A * Real.exp u / (2 * Real.sqrt (Real.exp u - 1))) *
      (Real.exp (-L) / Real.sqrt (2 * Real.pi) * scalarEquation49K L ((1 : ℝ) / 2))⁻¹ *
      (Real.exp (-(Real.exp u - 1) / 2) / Real.sqrt (2 * Real.pi)) *
      criticalEscapeSoftCutoff L u =
      (A / 2) * (Real.exp u / Real.sqrt (Real.exp u - 1)) *
      ((Real.exp (-L) / Real.sqrt (2 * Real.pi) * scalarEquation49K L ((1 : ℝ) / 2))⁻¹ *
       (Real.exp (-(Real.exp u - 1) / 2) / Real.sqrt (2 * Real.pi))) *
      criticalEscapeSoftCutoff L u by ring]
  rw [exp_div_sqrt_exp_sub_one_eq_exp_half_mul_h u hu]
  rw [normalizer_gaussian_cancel L (scalarEquation49K L ((1 : ℝ) / 2))
    (Real.exp u - 1) hK]
  have hexp : Real.exp (u / 2) * Real.exp (L - (Real.exp u - 1) / 2) =
      Real.exp (-(criticalEscapeG u - 2 * L) / 2) := by
    rw [← Real.exp_add]
    unfold criticalEscapeG
    congr 1
    ring
  calc
    _ = A / (2 * scalarEquation49K L ((1 : ℝ) / 2)) * criticalEscapeH u *
        (Real.exp (u / 2) * Real.exp (L - (Real.exp u - 1) / 2)) *
        criticalEscapeSoftCutoff L u := by
      field_simp [hK.ne']
    _ = A / (2 * scalarEquation49K L ((1 : ℝ) / 2)) * criticalEscapeH u *
        criticalEscapeDsoft (criticalEscapeG u - 2 * L) := by
      rw [hexp]
      rw [show A / (2 * scalarEquation49K L ((1 : ℝ) / 2)) * criticalEscapeH u *
          Real.exp (-(criticalEscapeG u - 2 * L) / 2) * criticalEscapeSoftCutoff L u =
          A / (2 * scalarEquation49K L ((1 : ℝ) / 2)) * criticalEscapeH u *
            (Real.exp (-(criticalEscapeG u - 2 * L) / 2) * criticalEscapeSoftCutoff L u) by ring]
      rw [criticalEscapeSoftCutoff_reflected]

end
end VPSP.R7CriticalEscapeHGRealCancellation20260924

#print axioms VPSP.R7CriticalEscapeHGRealCancellation20260924.sqrt_exp_sub_one_eq_exp_half_mul_sqrt_one_sub_exp_neg
#print axioms VPSP.R7CriticalEscapeHGRealCancellation20260924.exp_div_sqrt_exp_sub_one_eq_exp_half_mul_h
#print axioms VPSP.R7CriticalEscapeHGRealCancellation20260924.normalizer_gaussian_cancel
#print axioms VPSP.R7CriticalEscapeHGRealCancellation20260924.criticalEscapeHGRealFactor_eq_h_dsoft
