import Mathlib

/-!
# Coalescing-contact scale algebra

This isolated module verifies only exact real-power algebra used in the
scalar coalescing-contact calculation.  It intentionally contains no
integral estimates, asymptotic limits, probability laws, or novelty claim.
-/

namespace VPSP.R4CoalescingContactLeanAtoms

open Real

noncomputable section

def criticalScale (epsilon : ℝ) (p : ℕ) : ℝ := epsilon ^ ((p : ℝ)⁻¹)

theorem criticalScale_pow_eq {epsilon : ℝ} {p : ℕ}
    (hepsilon : 0 ≤ epsilon) (hp : p ≠ 0) :
    criticalScale epsilon p ^ p = epsilon := by
  unfold criticalScale
  exact Real.rpow_inv_natCast_pow hepsilon hp

theorem exponent_left_width {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (m : ℝ)⁻¹ - (n : ℝ) / (m * (m + n) : ℕ) = ((m + n : ℕ) : ℝ)⁻¹ := by
  norm_num [Nat.cast_mul]
  field_simp
  ring

theorem left_width_identity {epsilon lambda : ℝ} {m n : ℕ}
    (hepsilon : 0 < epsilon) (hlambda : 0 < lambda)
    (hm : m ≠ 0) (hn : n ≠ 0) :
    criticalScale epsilon (m + n) * lambda ^ (-(n : ℝ) / m) =
      epsilon ^ ((m : ℝ)⁻¹) *
        (criticalScale epsilon (m + n) * lambda) ^ (-(n : ℝ) / m) := by
  unfold criticalScale
  rw [Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos hepsilon _)) hlambda.le]
  rw [← mul_assoc]
  rw [← Real.rpow_mul (le_of_lt hepsilon)]
  rw [← Real.rpow_add hepsilon]
  congr 1
  rw [show ((m + n : ℕ) : ℝ)⁻¹ * (-(n : ℝ) / m) =
      -(n : ℝ) / (m * (m + n) : ℕ) by
        norm_num [Nat.cast_mul, Nat.cast_add]
        field_simp]
  apply congrArg (fun z : ℝ => epsilon ^ z)
  rw [show -(n : ℝ) / (m * (m + n) : ℕ) =
      -((n : ℝ) / (m * (m + n) : ℕ)) by ring]
  exact (exponent_left_width hm hn).symm

theorem exponent_right_width {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (n : ℝ)⁻¹ - (m : ℝ) / (n * (m + n) : ℕ) = ((m + n : ℕ) : ℝ)⁻¹ := by
  norm_num [Nat.cast_mul]
  field_simp
  ring

theorem right_width_identity {epsilon lambda : ℝ} {m n : ℕ}
    (hepsilon : 0 < epsilon) (hlambda : 0 < lambda)
    (hm : m ≠ 0) (hn : n ≠ 0) :
    criticalScale epsilon (m + n) * lambda ^ (-(m : ℝ) / n) =
      epsilon ^ ((n : ℝ)⁻¹) *
        (criticalScale epsilon (m + n) * lambda) ^ (-(m : ℝ) / n) := by
  unfold criticalScale
  rw [Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos hepsilon _)) hlambda.le]
  rw [← mul_assoc]
  rw [← Real.rpow_mul (le_of_lt hepsilon)]
  rw [← Real.rpow_add hepsilon]
  congr 1
  rw [show ((m + n : ℕ) : ℝ)⁻¹ * (-(m : ℝ) / n) =
      -(m : ℝ) / (n * (m + n) : ℕ) by
        norm_num [Nat.cast_mul, Nat.cast_add]
        field_simp]
  apply congrArg (fun z : ℝ => epsilon ^ z)
  rw [show -(m : ℝ) / (n * (m + n) : ℕ) =
      -((m : ℝ) / (n * (m + n) : ℕ)) by ring]
  exact (exponent_right_width hm hn).symm

theorem project_2_4_critical_scale_pow {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    criticalScale epsilon 6 ^ 6 = epsilon := by
  exact criticalScale_pow_eq hepsilon (by norm_num)

theorem project_2_4_left_width {epsilon lambda : ℝ}
    (hepsilon : 0 < epsilon) (hlambda : 0 < lambda) :
    criticalScale epsilon 6 * lambda ^ (-2 : ℝ) =
      epsilon ^ ((2 : ℝ)⁻¹) * (criticalScale epsilon 6 * lambda) ^ (-2 : ℝ) := by
  convert left_width_identity (m := 2) (n := 4) hepsilon hlambda (by norm_num) (by norm_num) using 1 <;> norm_num

theorem project_2_4_right_width {epsilon lambda : ℝ}
    (hepsilon : 0 < epsilon) (hlambda : 0 < lambda) :
    criticalScale epsilon 6 * lambda ^ (-(1 : ℝ) / 2) =
      epsilon ^ ((4 : ℝ)⁻¹) * (criticalScale epsilon 6 * lambda) ^ (-(1 : ℝ) / 2) := by
  convert right_width_identity (m := 2) (n := 4) hepsilon hlambda (by norm_num) (by norm_num) using 1 <;> norm_num

end

end VPSP.R4CoalescingContactLeanAtoms

#print axioms VPSP.R4CoalescingContactLeanAtoms.criticalScale_pow_eq
#print axioms VPSP.R4CoalescingContactLeanAtoms.left_width_identity
#print axioms VPSP.R4CoalescingContactLeanAtoms.right_width_identity
#print axioms VPSP.R4CoalescingContactLeanAtoms.project_2_4_critical_scale_pow
#print axioms VPSP.R4CoalescingContactLeanAtoms.project_2_4_left_width
#print axioms VPSP.R4CoalescingContactLeanAtoms.project_2_4_right_width
