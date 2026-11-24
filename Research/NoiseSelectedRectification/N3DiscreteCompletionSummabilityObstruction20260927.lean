import Research.NoiseSelectedRectification.N3PeriodicOriginalSelectedDiscreteCompletionBridge20260927

/-! The discrete completion bridge needs an eventual summable majorant.  Pointwise
nonnegativity and a uniform bound alone do not provide one: the constant-one
sequence is a concrete obstruction.  This is an interface obstruction only;
it says nothing about the actual periodic coefficient sequence, where a
summable majorant is proved separately. -/
namespace VPSP.N3DiscreteCompletionSummabilityObstruction20260927

open scoped BigOperators

/-- Uniform pointwise bounds on a countable nonnegative family do not imply
summability.  Thus an eventual `Summable`/majorant hypothesis cannot be
silently inferred when consuming a discrete completion estimate. -/
theorem bounded_nonnegative_does_not_force_summable :
    ¬ (∀ M : ℕ → ℝ,
      (∀ i, 0 ≤ M i) → (∀ i, M i ≤ 1) → Summable M) := by
  intro h
  have hs : Summable (fun _ : ℕ => (1 : ℝ)) := by
    apply h (fun _ : ℕ => (1 : ℝ))
    · intro i
      norm_num
    · intro i
      norm_num
  have hz : (1 : ℝ) = 0 :=
    (summable_const_iff (β := ℕ) (G := ℝ) (1 : ℝ)).mp hs
  norm_num at hz

#print axioms bounded_nonnegative_does_not_force_summable

end VPSP.N3DiscreteCompletionSummabilityObstruction20260927
