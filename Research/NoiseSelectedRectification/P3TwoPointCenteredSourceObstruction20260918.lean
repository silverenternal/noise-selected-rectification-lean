import Mathlib

/-!
# Two-point centered-source obstruction (G3-2)

This is an object-level finite-support model of the energy likelihood source.
Both atoms have energy `1` at the reference time, while the first atom has
time derivative `1` and the second has derivative `0`.  The observable is
`0,1`.  The normalized centered source can then be evaluated exactly; it is
`1/(8 ε²)`, so the finite-support model itself has no noise-independent
majorant.  This does not assert that every NSR-S source diverges: it records
that positivity, bounded energy derivative, and bounded observable alone do
not supply the missing G3-2 uniform domination.
-/
namespace VPSP.P3TwoPointCenteredSourceObstruction

noncomputable section

def atomWeight (ε : ℝ) : ℝ := Real.exp (-1 / (2 * ε ^ 2))

def centeredSourceExpression (ε : ℝ) : ℝ :=
  (((0 - (1 / 2 : ℝ)) * (atomWeight ε * (-1 / (2 * ε ^ 2))) +
      ((1 : ℝ) - 1 / 2) * 0) / (atomWeight ε + atomWeight ε))

def centeredSourceValue (ε : ℝ) : ℝ := 1 / (8 * ε ^ 2)

theorem centeredSourceExpression_eq_value {ε : ℝ} (hε : ε ≠ 0) :
    centeredSourceExpression ε = centeredSourceValue ε := by
  unfold centeredSourceExpression centeredSourceValue
  have hw : atomWeight ε ≠ 0 := by
    dsimp [atomWeight]
    exact ne_of_gt (Real.exp_pos _)
  field_simp [hw, hε]
  ring

theorem no_uniform_real_bound :
    ¬ ∃ b : ℝ, ∀ n : ℕ,
      centeredSourceExpression ((n + 1 : ℝ)⁻¹) ≤ b := by
  rintro ⟨b, hb⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 8 * b < n := exists_nat_gt (8 * b)
  have hε : (n + 1 : ℝ)⁻¹ ≠ 0 := by positivity
  have hform : centeredSourceExpression ((n + 1 : ℝ)⁻¹) =
      ((n + 1 : ℝ) ^ 2) / 8 := by
    rw [centeredSourceExpression_eq_value hε]
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    simp [centeredSourceValue]
    field_simp [hn1]
  have hbn := hb n
  rw [hform] at hbn
  have hnreal : (n : ℝ) < (n + 1 : ℝ)^2 := by
    nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hlin : b < (n : ℝ) / 8 := by
    have : (8 : ℝ) * b < n := by exact_mod_cast hn
    nlinarith
  nlinarith

end
end VPSP.P3TwoPointCenteredSourceObstruction

#print axioms VPSP.P3TwoPointCenteredSourceObstruction.centeredSourceExpression_eq_value
#print axioms VPSP.P3TwoPointCenteredSourceObstruction.no_uniform_real_bound
