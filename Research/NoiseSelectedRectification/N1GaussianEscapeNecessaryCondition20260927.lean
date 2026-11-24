import Mathlib

/-!
An elementary scale obstruction for the smooth Gaussian model
`F(x) = x * exp (-x²)`.  The exact Gaussian interval argument is recorded in
the accompanying blueprint; these inequalities formalize its divergent
likelihood-to-noise ratio.  This is not an NSR-S counterexample because a
global nonescape hypothesis is not supplied.
-/

namespace VPSP.N1GaussianEscapeNecessaryCondition20260927

/-- The ratio of Gaussian mass at distance `x` to the near-zero residual
scale `x exp (-x²)` is bounded below by a linearly growing quantity. -/
theorem escape_ratio_lower_bound {x : ℝ} (hx : 2 ≤ x) :
    (x / 2 - 1) ≤ Real.exp (x ^ 2 / 2 - x - 1 / 2) / x := by
  have hxpos : 0 < x := by linarith
  have h := Real.add_one_le_exp (x ^ 2 / 2 - x - 1 / 2)
  apply (le_div_iff₀ hxpos).2
  nlinarith

/-- Consequently no fixed finite coefficient can dominate this escaping
Gaussian interval contribution after division by the noise scale. -/
theorem escape_ratio_unbounded (M : ℝ) :
    ∃ x : ℝ, 2 ≤ x ∧
      M < Real.exp (x ^ 2 / 2 - x - 1 / 2) / x := by
  let x : ℝ := max 2 (2 * M + 4)
  have hx : 2 ≤ x := le_max_left _ _
  have hM : 2 * M + 4 ≤ x := le_max_right _ _
  refine ⟨x, hx, ?_⟩
  have h := escape_ratio_lower_bound hx
  linarith

/-- The divergence is uniform over all sufficiently distant intervals. -/
theorem escape_ratio_eventually_large (M : ℝ) :
    ∃ R : ℝ, ∀ x : ℝ, R ≤ x →
      M < Real.exp (x ^ 2 / 2 - x - 1 / 2) / x := by
  refine ⟨max 2 (2 * M + 4), ?_⟩
  intro x hx
  have htwo : 2 ≤ x := (le_max_left _ _).trans hx
  have hM : 2 * M + 4 ≤ x := (le_max_right _ _).trans hx
  have h := escape_ratio_lower_bound htwo
  linarith

end VPSP.N1GaussianEscapeNecessaryCondition20260927

#print axioms VPSP.N1GaussianEscapeNecessaryCondition20260927.escape_ratio_lower_bound
#print axioms VPSP.N1GaussianEscapeNecessaryCondition20260927.escape_ratio_unbounded
#print axioms VPSP.N1GaussianEscapeNecessaryCondition20260927.escape_ratio_eventually_large
