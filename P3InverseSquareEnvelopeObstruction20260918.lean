import Mathlib

/-!
# Inverse-square noise envelope obstruction (G3-2)

The finite-noise energy estimate bounds the temporal likelihood derivative by
`A / (2 * ε^2)`.  This atom proves, in the smallest scalar model, that this
family has no noise-independent finite real majorant as `ε → 0+` whenever
`A > 0`.  It therefore records a concrete obstruction to instantiating the
conditional dominated-convergence bridge from the finite-noise estimate alone.
-/
namespace VPSP.P3InverseSquareEnvelopeObstruction

noncomputable section

/-- The inverse-square derivative envelope appearing in the finite-noise
energy estimate. -/
def energyEnvelope (A ε : ℝ) : ℝ := A / (2 * ε ^ 2)

/-- No finite real bound can dominate the inverse-square envelope along the
sequence `ε_n = (n+1)⁻¹` when the coefficient is positive. -/
theorem no_uniform_real_bound_of_positive_A {A : ℝ} (hA : 0 < A) :
    ¬ ∃ b : ℝ, ∀ n : ℕ,
      energyEnvelope A ((n + 1 : ℝ)⁻¹) ≤ b := by
  rintro ⟨b, hb⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 * b / A < n := exists_nat_gt (2 * b / A)
  have hnp : 0 < (n + 1 : ℝ) := by positivity
  have hsq : (n + 1 : ℝ) ^ 2 ≥ (n + 1 : ℝ) := by nlinarith [hnp]
  have hform : energyEnvelope A ((n + 1 : ℝ)⁻¹) =
      A * (n + 1 : ℝ)^2 / 2 := by
    unfold energyEnvelope
    field_simp
  have hbn := hb n
  rw [hform] at hbn
  have hlin : b < A * (n : ℝ) / 2 := by
    have hn' : 2 * b < (n : ℝ) * A := (div_lt_iff₀ hA).mp hn
    nlinarith
  have hquad : A * (n : ℝ) / 2 ≤ A * (n + 1 : ℝ)^2 / 2 := by
    gcongr
    nlinarith [hsq]
  linarith [hbn]

end
end VPSP.P3InverseSquareEnvelopeObstruction

#print axioms VPSP.P3InverseSquareEnvelopeObstruction.no_uniform_real_bound_of_positive_A
