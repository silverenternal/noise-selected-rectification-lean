import Research.NoiseSelectedRectification.G1_2FiniteAreaRealError20260919

/-!
# Weighted finite-area truncation error

This module composes the real finite-area error interface with a nonnegative
Lipschitz weight.  It is a purely measure-level statement: no geometric
identification is added beyond an upstream countable `ENNReal` assembly.
-/

namespace VPSP.G1_2FiniteAreaWeightedError20260919

open MeasureTheory Set
open Filter Topology
open scoped ENNReal BigOperators

noncomputable section

/-- A fixed nonnegative weight preserves eventual vanishing of the
finite-range area error, with an arbitrary positive tolerance. -/
theorem range_subfamily_toReal_eventually_weighted_error_lt
    (assembledArea : ℝ≥0∞) (contribution : ℕ → ℝ≥0∞)
    (hassembly : assembledArea = ∑' i, contribution i)
    (hfinite : assembledArea ≠ ∞) (weight : ℝ) (hweight : 0 ≤ weight)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      weight * (assembledArea.toReal -
        (∑ i ∈ Finset.range N, contribution i).toReal) < ε := by
  by_cases hw : weight = 0
  · simp [hw, hε]
  · have hwpos : 0 < weight := lt_of_le_of_ne hweight (Ne.symm hw)
    have hε' : 0 < ε / weight := div_pos hε hwpos
    have herr :=
      VPSP.G1_2FiniteAreaRealError20260919.range_subfamily_toReal_eventually_error_lt
        assembledArea contribution hassembly hfinite hε'
    filter_upwards [herr] with N hN
    have hmul := mul_lt_mul_of_pos_left hN hwpos
    have hdiv : weight * (ε / weight) = ε := by
      field_simp
    simpa [hdiv] using hmul

/-- Two nonnegative weighted truncation errors can be made jointly smaller than
an arbitrary positive tolerance.  This is useful when two directional area
assemblies enter one observable. -/
theorem range_subfamily_toReal_eventually_two_weighted_errors_lt
    (assembledArea₁ assembledArea₂ : ℝ≥0∞)
    (contribution₁ contribution₂ : ℕ → ℝ≥0∞)
    (hassembly₁ : assembledArea₁ = ∑' i, contribution₁ i)
    (hassembly₂ : assembledArea₂ = ∑' i, contribution₂ i)
    (hfinite₁ : assembledArea₁ ≠ ∞) (hfinite₂ : assembledArea₂ ≠ ∞)
    (weight₁ weight₂ : ℝ) (hweight₁ : 0 ≤ weight₁) (hweight₂ : 0 ≤ weight₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      weight₁ * (assembledArea₁.toReal -
          (∑ i ∈ Finset.range N, contribution₁ i).toReal) +
        weight₂ * (assembledArea₂.toReal -
          (∑ i ∈ Finset.range N, contribution₂ i).toReal) < ε := by
  have hεhalf : 0 < ε / 2 := by linarith
  have h₁ := range_subfamily_toReal_eventually_weighted_error_lt
    assembledArea₁ contribution₁ hassembly₁ hfinite₁ weight₁ hweight₁ hεhalf
  have h₂ := range_subfamily_toReal_eventually_weighted_error_lt
    assembledArea₂ contribution₂ hassembly₂ hfinite₂ weight₂ hweight₂ hεhalf
  filter_upwards [h₁, h₂] with N hN₁ hN₂
  linarith

end
end VPSP.G1_2FiniteAreaWeightedError20260919

#print axioms VPSP.G1_2FiniteAreaWeightedError20260919.range_subfamily_toReal_eventually_weighted_error_lt
#print axioms VPSP.G1_2FiniteAreaWeightedError20260919.range_subfamily_toReal_eventually_two_weighted_errors_lt
