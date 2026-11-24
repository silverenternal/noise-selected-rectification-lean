import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedAlgebraicKernelPrelude20260924

/-!
# Compact-separation pointwise domination for the R4 kernel

For `0 ≤ L ≤ 2`, the weighted literal kernel has a uniform compact bound and
explicit one-sided tails.  These are pointwise ingredients only.
-/

namespace VPSP.R4CompactPointwiseDomination20260924

noncomputable section

open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924

private lemma even_pow_nonneg (x : ℝ) (k : ℕ) : 0 ≤ x ^ (2 * k) := by
  exact (Even.pow_nonneg ⟨k, by omega⟩ x)

/-- On the compact cylinder `0 ≤ L ≤ 2`, the weighted kernel is bounded by
the constant `3^α` throughout `[-1,3]`. -/
theorem abs_rpow_mul_h_le_three_rpow_on_compact
    {m n : ℕ} {α L y : ℝ} (hα : 0 ≤ α)
    (_hL0 : 0 ≤ L) (_hL2 : L ≤ 2)
    (hy : y ∈ Set.Icc (-1 : ℝ) 3) :
    |y| ^ α * h m n L y ≤ 3 ^ α := by
  have hyabs : |y| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith [hy.1, hy.2]
  have hweight : |y| ^ α ≤ 3 ^ α := by
    exact Real.rpow_le_rpow (abs_nonneg y) hyabs hα
  have hexp : h m n L y ≤ 1 := by
    unfold h
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (even_pow_nonneg y m)
        (even_pow_nonneg (y - L) n))) (by norm_num)
  calc
    |y| ^ α * h m n L y ≤ |y| ^ α * 1 :=
      mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg (abs_nonneg y) α)
    _ ≤ 3 ^ α := by simpa using hweight

/-- To the left of `-1`, the contact at `L ∈ [0,2]` is at least as far away
as the zero contact, so the literal weighted kernel has the stated tail
majorant. -/
theorem abs_rpow_mul_h_le_left_compact_tail
    {m n : ℕ} {α L y : ℝ} (hL0 : 0 ≤ L) (hy : y < -1) :
    |y| ^ α * h m n L y ≤
      |y| ^ α * Real.exp (-y ^ (2 * (m + n)) / 2) := by
  have hy0 : y < 0 := by linarith
  have hyabs : |y| = -y := abs_of_neg hy0
  have hylabs : |y| ≤ |y - L| := by
    rw [hyabs, abs_of_nonpos (by linarith : y - L ≤ 0)]
    linarith
  have hym : 0 ≤ y ^ (2 * m) := even_pow_nonneg y m
  have hyn : y ^ (2 * n) ≤ (y - L) ^ (2 * n) := by
    have heven : Even (2 * n) := ⟨n, by omega⟩
    calc
      y ^ (2 * n) = |y| ^ (2 * n) := by
        rw [← abs_pow, abs_of_nonneg (heven.pow_nonneg y)]
      _ ≤ |y - L| ^ (2 * n) :=
        pow_le_pow_left₀ (abs_nonneg y) hylabs (2 * n)
      _ = (y - L) ^ (2 * n) := by
        rw [← abs_pow, abs_of_nonneg (heven.pow_nonneg (y - L))]
  have hproduct : y ^ (2 * (m + n)) ≤ y ^ (2 * m) * (y - L) ^ (2 * n) := by
    rw [show 2 * (m + n) = 2 * m + 2 * n by omega, pow_add]
    exact mul_le_mul_of_nonneg_left hyn hym
  have hexp : h m n L y ≤ Real.exp (-y ^ (2 * (m + n)) / 2) := by
    unfold h
    apply Real.exp_le_exp.mpr
    linarith
  exact mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg (abs_nonneg y) α)

/-- To the right of `3`, the second contact is at least one third of the
coordinate when `0 ≤ L ≤ 2`, which yields the explicit uniform tail. -/
theorem abs_rpow_mul_h_le_right_compact_tail
    {m n : ℕ} {α L y : ℝ} (hL2 : L ≤ 2) (hy : 3 < y) :
    |y| ^ α * h m n L y ≤
      |y| ^ α * Real.exp (-y ^ (2 * (m + n)) / (2 * 3 ^ (2 * n))) := by
  have hy0 : 0 < y := by linarith
  have hyl0 : 0 ≤ y - L := by linarith
  have hthird : y / 3 ≤ y - L := by linarith
  have hym : 0 ≤ y ^ (2 * m) := even_pow_nonneg y m
  have hyn : (y / 3) ^ (2 * n) ≤ (y - L) ^ (2 * n) :=
    pow_le_pow_left₀ (by positivity) hthird (2 * n)
  have hscale : (y / 3) ^ (2 * n) = y ^ (2 * n) / 3 ^ (2 * n) := by
    rw [div_pow]
  have hproduct : y ^ (2 * (m + n)) / 3 ^ (2 * n) ≤
      y ^ (2 * m) * (y - L) ^ (2 * n) := by
    calc
      y ^ (2 * (m + n)) / 3 ^ (2 * n) =
          y ^ (2 * m) * (y ^ (2 * n) / 3 ^ (2 * n)) := by
        rw [show 2 * (m + n) = 2 * m + 2 * n by omega, pow_add]
        field_simp
      _ = y ^ (2 * m) * (y / 3) ^ (2 * n) := by rw [hscale]
      _ ≤ y ^ (2 * m) * (y - L) ^ (2 * n) :=
        mul_le_mul_of_nonneg_left hyn hym
  have hexp : h m n L y ≤
      Real.exp (-y ^ (2 * (m + n)) / (2 * 3 ^ (2 * n))) := by
    unfold h
    apply Real.exp_le_exp.mpr
    calc
      -(y ^ (2 * m) * (y - L) ^ (2 * n)) / 2 ≤
          -(y ^ (2 * (m + n)) / 3 ^ (2 * n)) / 2 := by linarith
      _ = -y ^ (2 * (m + n)) / (2 * 3 ^ (2 * n)) := by field_simp
  exact mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg (abs_nonneg y) α)

#print axioms abs_rpow_mul_h_le_three_rpow_on_compact
#print axioms abs_rpow_mul_h_le_left_compact_tail
#print axioms abs_rpow_mul_h_le_right_compact_tail

end

end VPSP.R4CompactPointwiseDomination20260924
