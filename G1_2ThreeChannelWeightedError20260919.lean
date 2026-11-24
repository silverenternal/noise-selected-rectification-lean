import Research.NoiseSelectedRectification.G1_2FiniteAreaWeightedAssembly20260919

/-!
# Three-channel weighted finite-area error

This is an explicit three-channel specialization of the finite-family weighted
assembly interface.  It is a measure-level result: each channel retains its
own countable `ENNReal` assembly and finiteness hypothesis, and no geometric
identification of the channels is inferred.
-/

namespace VPSP.G1_2ThreeChannelWeightedError20260919

open MeasureTheory Set
open Filter Topology
open scoped ENNReal BigOperators

noncomputable section

/-- Three nonnegative channel weights have a jointly vanishing common-range
real truncation error.  Splitting the tolerance into thirds makes the common
range explicit and is useful for three directional area channels. -/
theorem three_channel_weighted_error_eventually_lt
    (assembled₁ assembled₂ assembled₃ : ℝ≥0∞)
    (contribution₁ contribution₂ contribution₃ : ℕ → ℝ≥0∞)
    (hassembly₁ : assembled₁ = ∑' n, contribution₁ n)
    (hassembly₂ : assembled₂ = ∑' n, contribution₂ n)
    (hassembly₃ : assembled₃ = ∑' n, contribution₃ n)
    (hfinite₁ : assembled₁ ≠ ∞) (hfinite₂ : assembled₂ ≠ ∞)
    (hfinite₃ : assembled₃ ≠ ∞)
    (weight₁ weight₂ weight₃ : ℝ)
    (hweight₁ : 0 ≤ weight₁) (hweight₂ : 0 ≤ weight₂)
    (hweight₃ : 0 ≤ weight₃) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      weight₁ * (assembled₁.toReal -
          (∑ n ∈ Finset.range N, contribution₁ n).toReal) +
        weight₂ * (assembled₂.toReal -
          (∑ n ∈ Finset.range N, contribution₂ n).toReal) +
        weight₃ * (assembled₃.toReal -
          (∑ n ∈ Finset.range N, contribution₃ n).toReal) < ε := by
  have hεthird : 0 < ε / 3 := by linarith
  have h₁ := VPSP.G1_2FiniteAreaWeightedError20260919.range_subfamily_toReal_eventually_weighted_error_lt
      assembled₁ contribution₁ hassembly₁ hfinite₁ weight₁ hweight₁ hεthird
  have h₂ := VPSP.G1_2FiniteAreaWeightedError20260919.range_subfamily_toReal_eventually_weighted_error_lt
      assembled₂ contribution₂ hassembly₂ hfinite₂ weight₂ hweight₂ hεthird
  have h₃ := VPSP.G1_2FiniteAreaWeightedError20260919.range_subfamily_toReal_eventually_weighted_error_lt
      assembled₃ contribution₃ hassembly₃ hfinite₃ weight₃ hweight₃ hεthird
  filter_upwards [h₁, h₂, h₃] with N hN₁ hN₂ hN₃
  linarith

/-- The explicit three-channel weighted error is nonnegative at every range. -/
theorem three_channel_weighted_error_nonneg
    (assembled₁ assembled₂ assembled₃ : ℝ≥0∞)
    (contribution₁ contribution₂ contribution₃ : ℕ → ℝ≥0∞)
    (hassembly₁ : assembled₁ = ∑' n, contribution₁ n)
    (hassembly₂ : assembled₂ = ∑' n, contribution₂ n)
    (hassembly₃ : assembled₃ = ∑' n, contribution₃ n)
    (hfinite₁ : assembled₁ ≠ ∞) (hfinite₂ : assembled₂ ≠ ∞)
    (hfinite₃ : assembled₃ ≠ ∞)
    (weight₁ weight₂ weight₃ : ℝ)
    (hweight₁ : 0 ≤ weight₁) (hweight₂ : 0 ≤ weight₂)
    (hweight₃ : 0 ≤ weight₃) (N : ℕ) :
    0 ≤
      weight₁ * (assembled₁.toReal -
          (∑ n ∈ Finset.range N, contribution₁ n).toReal) +
        weight₂ * (assembled₂.toReal -
          (∑ n ∈ Finset.range N, contribution₂ n).toReal) +
        weight₃ * (assembled₃.toReal -
          (∑ n ∈ Finset.range N, contribution₃ n).toReal) := by
  have h₁ := VPSP.G1_2FiniteAreaWeightedError20260919.range_subfamily_toReal_error_nonneg assembled₁ contribution₁
      hassembly₁ hfinite₁ N
  have h₂ := VPSP.G1_2FiniteAreaWeightedError20260919.range_subfamily_toReal_error_nonneg assembled₂ contribution₂
      hassembly₂ hfinite₂ N
  have h₃ := VPSP.G1_2FiniteAreaWeightedError20260919.range_subfamily_toReal_error_nonneg assembled₃ contribution₃
      hassembly₃ hfinite₃ N
  have hw₁ := mul_nonneg hweight₁ h₁
  have hw₂ := mul_nonneg hweight₂ h₂
  have hw₃ := mul_nonneg hweight₃ h₃
  linarith

end
end VPSP.G1_2ThreeChannelWeightedError20260919

#print axioms VPSP.G1_2ThreeChannelWeightedError20260919.three_channel_weighted_error_eventually_lt
#print axioms VPSP.G1_2ThreeChannelWeightedError20260919.three_channel_weighted_error_nonneg
