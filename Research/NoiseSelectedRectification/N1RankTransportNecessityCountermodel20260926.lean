import Mathlib

/-!
# N1 rank-transport necessity countermodel

The common-rank bridge used by variable zero-slice assembly has a genuine
hypothesis: in one-dimensional source/target, the zero map and identity map
have different kernel dimensions.  Thus a common Hausdorff dimension cannot be
transported from the ambient source alone when derivative range ranks are not
controlled.  This is deliberately a finite-dimensional necessity result, not
an NSR physical transport theorem.
-/

namespace VPSP.N1RankTransportNecessityCountermodel20260926

open scoped BigOperators

noncomputable section

theorem zero_and_id_have_different_kernel_dimensions :
    Module.finrank ℝ ((0 : ℝ →L[ℝ] ℝ).toLinearMap.ker) ≠
      Module.finrank ℝ ((ContinuousLinearMap.id ℝ ℝ).toLinearMap.ker) := by
  have hz : (0 : ℝ →L[ℝ] ℝ).toLinearMap.ker = (⊤ : Submodule ℝ ℝ) :=
    LinearMap.ker_zero
  have hi : (ContinuousLinearMap.id ℝ ℝ).toLinearMap.ker =
      (⊥ : Submodule ℝ ℝ) := by
    simpa using (LinearMap.ker_id : (LinearMap.id : ℝ →ₗ[ℝ] ℝ).ker = ⊥)
  rw [hz, hi]
  rw [finrank_top, finrank_bot, Module.finrank_self]
  norm_num

theorem range_ranks_differ_in_same_source :
    Module.finrank ℝ ((0 : ℝ →L[ℝ] ℝ).toLinearMap.range) ≠
      Module.finrank ℝ ((ContinuousLinearMap.id ℝ ℝ).toLinearMap.range) := by
  have hz : (0 : ℝ →L[ℝ] ℝ).toLinearMap.range = (⊥ : Submodule ℝ ℝ) := by
    simpa using (LinearMap.range_zero :
      (0 : ℝ →ₗ[ℝ] ℝ).range = (⊥ : Submodule ℝ ℝ))
  have hi : (ContinuousLinearMap.id ℝ ℝ).toLinearMap.range =
      (⊤ : Submodule ℝ ℝ) := by
    simpa using (LinearMap.range_id :
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ).range = (⊤ : Submodule ℝ ℝ))
  rw [hz, hi]
  rw [finrank_bot, finrank_top, Module.finrank_self]
  norm_num

end
end VPSP.N1RankTransportNecessityCountermodel20260926

#print axioms VPSP.N1RankTransportNecessityCountermodel20260926.zero_and_id_have_different_kernel_dimensions
#print axioms VPSP.N1RankTransportNecessityCountermodel20260926.range_ranks_differ_in_same_source
