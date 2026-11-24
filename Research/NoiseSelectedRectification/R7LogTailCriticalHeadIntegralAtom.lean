import Research.NoiseSelectedRectification.R7LogTailCriticalHeadComparisonAtom

/-!
# Critical scalar log-tail: head-calculus algebra atom

This records the algebraic coefficient that arises on differentiating the
root-normalized head primitive.  It is intentionally limited to the exact
pointwise calculus inequality; the improper-integral passage remains open.
-/

namespace VPSP.R7LogTailCriticalHeadIntegralAtom

noncomputable section

/-- The derivative coefficient of the root-normalized head primitive is
uniformly bounded below on the positive half-line. -/
theorem critical_head_derivative_factor_half_le {t : ℝ} (ht : 0 ≤ t) :
    (1 : ℝ) / 2 ≤ (2 * t^2 + 1) / (1 + t) := by
  apply (le_div_iff₀ (by linarith)).2
  nlinarith [sq_nonneg (2 * t - (1 : ℝ) / 4)]

/-- Hence a positive root-normalized head kernel is at most twice the
corresponding derivative expression. -/
theorem critical_head_kernel_le_two_mul_derivative_expression
    {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) :
    k ≤ 2 * (k * ((2 * t^2 + 1) / (1 + t))) := by
  have hfac := critical_head_derivative_factor_half_le ht
  have hmul := mul_le_mul_of_nonneg_left hfac hk
  nlinarith

end
end VPSP.R7LogTailCriticalHeadIntegralAtom

#print axioms VPSP.R7LogTailCriticalHeadIntegralAtom.critical_head_derivative_factor_half_le
#print axioms VPSP.R7LogTailCriticalHeadIntegralAtom.critical_head_kernel_le_two_mul_derivative_expression
