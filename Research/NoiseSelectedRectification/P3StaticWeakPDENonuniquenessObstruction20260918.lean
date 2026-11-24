import Mathlib

/-!
# Static weak-PDE non-uniqueness obstruction (G3-1)

This finite-dimensional model isolates a logical gap in the G3-1 gate.  A
fixed noise/probability curve and a family of vanishing weak residuals do not,
by themselves, identify a unique static limit.  Two distinct constant paths
produce exactly the same curve and satisfy every test-function residual.  The
model is an obstruction only: it is not an NSR-S instance and does not claim
non-uniqueness for the NSR-S PDE.
-/
namespace VPSP.P3StaticWeakPDENonuniquenessObstruction

noncomputable section

/- A scalar state is enough to model two candidate stationary limits. -/
def statePath (u : ℝ) (n : ℕ) : ℝ := u

/- The measured noise/probability curve forgets the state entirely. -/
def noiseCurve (_u : ℝ) (_n : ℕ) : ℝ := 0

/- Weak testing against any scalar test function also forgets the state. -/
def weakResidual (_u φ : ℝ) : ℝ := 0

theorem both_paths_have_same_noise_curve :
    ∀ n : ℕ, noiseCurve 0 n = noiseCurve 1 n := by
  intro n
  rfl

theorem both_paths_satisfy_all_weak_tests :
    (∀ n : ℕ, ∀ φ : ℝ, weakResidual (statePath 0 n) φ = 0) ∧
    (∀ n : ℕ, ∀ φ : ℝ, weakResidual (statePath 1 n) φ = 0) := by
  constructor <;> intro n φ <;> rfl

theorem paths_are_distinct :
    ∃ n : ℕ, statePath 0 n ≠ statePath 1 n := by
  refine ⟨0, ?_⟩
  norm_num [statePath]

theorem fixed_curve_does_not_imply_unique_static_limit :
    ¬ (∀ u v : ℝ,
        (∀ n : ℕ, noiseCurve u n = noiseCurve v n) →
        (∀ n : ℕ, ∀ φ : ℝ, weakResidual (statePath u n) φ = 0) →
        (∀ n : ℕ, ∀ φ : ℝ, weakResidual (statePath v n) φ = 0) →
        u = v) := by
  intro h
  have hEq := h 0 1 both_paths_have_same_noise_curve
    (by exact both_paths_satisfy_all_weak_tests.1)
    (by exact both_paths_satisfy_all_weak_tests.2)
  norm_num at hEq

end
end VPSP.P3StaticWeakPDENonuniquenessObstruction

#print axioms VPSP.P3StaticWeakPDENonuniquenessObstruction.fixed_curve_does_not_imply_unique_static_limit
