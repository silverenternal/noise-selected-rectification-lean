import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionWitness

/-!
# Explicit periodic isolated-root conjugacy

The isolated source translations are not literal symmetries of the forward
map: odd roots require an output reflection. This module makes that reflection
explicit and proves the exact forward conjugacy needed before any attempt to
transport F-derived local inverse germs.
-/

namespace VPSP.P2NSRSPeriodicIsolatedConjugacy

open VPSP.P1PeriodicMixedCodimensionWitness

noncomputable section

/-- The output reflection attached to the `n`-th isolated root. -/
def periodicIsolatedOutputSign (n : ℤ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (((-1 : ℝ) ^ n) * z.1, z.2)

/-- The root-dependent reflection is an involution. -/
theorem periodicIsolatedOutputSign_involutive (n : ℤ) :
    Function.Involutive (periodicIsolatedOutputSign n) := by
  intro z
  have hsign : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    have hdouble : n + n = 2 * n := by ring
    rw [hdouble, zpow_mul]
    norm_num
  apply Prod.ext
  · simp only [periodicIsolatedOutputSign]
    rw [← mul_assoc, hsign, one_mul]
  · rfl

/-- In isolated translation coordinates, every periodic root is conjugate to
the root-zero germ by its explicit output sign reflection. -/
theorem periodicMixedForward_isolated_conjugacy (n : ℤ) (u v : ℝ) :
    periodicMixedForward (periodicIsolatedTubeCoordinate n (u, v)) =
      periodicIsolatedOutputSign n
        (periodicMixedForward (periodicIsolatedTubeCoordinate 0 (u, v))) := by
  rw [periodicMixedForward_isolated_normal_form,
    periodicMixedForward_isolated_normal_form]
  apply Prod.ext
  · simp only [periodicIsolatedOutputSign, zpow_zero, mul_one]
    ring
  · rfl

end
end VPSP.P2NSRSPeriodicIsolatedConjugacy

#print axioms VPSP.P2NSRSPeriodicIsolatedConjugacy.periodicIsolatedOutputSign_involutive
#print axioms VPSP.P2NSRSPeriodicIsolatedConjugacy.periodicMixedForward_isolated_conjugacy
