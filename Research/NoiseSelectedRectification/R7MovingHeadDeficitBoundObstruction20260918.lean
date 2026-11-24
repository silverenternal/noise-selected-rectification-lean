import Mathlib

/-!
# Moving critical head deficit: a sharp logical obstruction

The available critical-head atoms give a uniform two-sided bound on the
nonnegative moving-head deficit (in particular, the full-head estimate gives
`0 ≤ D T ≤ C` for a fixed `C`).  This file records, in the kernel, that such
a bound alone cannot imply convergence: an explicitly bounded nonnegative
sequence can keep oscillating.  The result is deliberately abstract and does
not identify the actual scalar deficit with the counterexample.
-/

namespace VPSP.R7MovingHeadDeficitBoundObstruction20260918

open Filter Topology

noncomputable section

/-- A bounded alternating sequence used only to test the logical strength of
the currently available deficit estimates. -/
def alternatingBound (n : ℕ) : ℝ :=
  if n % 2 = 0 then 0 else 1

theorem alternatingBound_nonneg (n : ℕ) : 0 ≤ alternatingBound n := by
  unfold alternatingBound
  split <;> norm_num

theorem alternatingBound_le_one (n : ℕ) : alternatingBound n ≤ 1 := by
  unfold alternatingBound
  split <;> norm_num

theorem alternatingBound_not_tendsto_zero :
    ¬ Tendsto alternatingBound atTop (𝓝 (0 : ℝ)) := by
  intro h
  rw [Metric.tendsto_atTop] at h
  rcases h (1 / 2 : ℝ) (by norm_num) with ⟨N, hN⟩
  have hodd := hN (2 * N + 1) (by omega)
  have hvalue : alternatingBound (2 * N + 1) = 1 := by
    unfold alternatingBound
    norm_num
  rw [hvalue, Real.dist_eq] at hodd
  norm_num at hodd

/-- The package of bounds supplied by the current head estimates is therefore
insufficient, by itself, to establish convergence of a moving deficit. -/
theorem bounded_nonnegative_not_sufficient_for_convergence :
    ∃ f : ℕ → ℝ,
      (∀ n, 0 ≤ f n) ∧ (∀ n, f n ≤ 1) ∧
        ¬ Tendsto f atTop (𝓝 (0 : ℝ)) := by
  refine ⟨alternatingBound, alternatingBound_nonneg,
    alternatingBound_le_one, alternatingBound_not_tendsto_zero⟩

end
end VPSP.R7MovingHeadDeficitBoundObstruction20260918

#print axioms VPSP.R7MovingHeadDeficitBoundObstruction20260918.alternatingBound_not_tendsto_zero
#print axioms VPSP.R7MovingHeadDeficitBoundObstruction20260918.bounded_nonnegative_not_sufficient_for_convergence
