import Research.NoiseSelectedRectification.R4BranchAdaptedNormalizedPartitionAtom20260919

/-!
# Fixed-scale normalized conditional window ratio atom

The normalized branch-adapted Gaussian has a useful conditional-ratio form:
conditioning on a positive-mass measurable window cancels the common global
normalizer, leaving the ratio of the corresponding unnormalized envelope
masses.  This is a fixed-scale identity only; no moving-scale or NSR-S claim
is made here.
-/

namespace VPSP.R4BranchAdaptedNormalizedConditionalRatioAtom

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedNormalizedWindowProbabilityAtom
open VPSP.R4BranchAdaptedWeightedGaussianProbabilityBridge
open VPSP.R4BranchAdaptedWeightedGaussianLowerMassAtom
open VPSP.R4BranchAdaptedWeightedGaussianMassBoundsAtom

private theorem normalized_denominator_pos_local
    {ρ : ℝ → ℝ} {δ σ l μ M : ℝ}
    (hσ : 0 < σ) (hμ : 0 < μ)
    (h0lo : μ ≤ ρ 0) (hllo : μ ≤ ρ (δ * l))
    (h0M : ρ 0 ≤ M) (hlM : ρ (δ * l) ≤ M) :
    0 < ∫ y : ℝ, weightedNearestGaussianEnvelope ρ δ σ l y := by
  have hbase : 0 < Real.sqrt (Real.pi / (1 / (2 * σ ^ 2))) := by positivity
  have hL : μ * Real.sqrt (Real.pi / (1 / (2 * σ ^ 2))) ≤
      ∫ y : ℝ, weightedNearestGaussianEnvelope ρ δ σ l y :=
    integral_weightedNearestGaussianEnvelope_lower hσ hμ h0lo hllo h0M hlM
  exact lt_of_lt_of_le (mul_pos hμ hbase) hL

/-- Conditioning the normalized envelope on a positive-mass window cancels
    the global normalizer exactly. -/
theorem normalized_weightedNearestGaussianEnvelope_conditional_ratio
    {ρ : ℝ → ℝ} {δ σ l μ M : ℝ} (s t : Set ℝ)
    (hσ : 0 < σ) (hμ : 0 < μ)
    (h0lo : μ ≤ ρ 0) (hllo : μ ≤ ρ (δ * l))
    (h0M : ρ 0 ≤ M) (hlM : ρ (δ * l) ≤ M)
    (htpos : 0 < ∫ y in t, weightedNearestGaussianEnvelope ρ δ σ l y) :
    (∫ y in s ∩ t, normalizedWeightedNearestGaussianEnvelope ρ δ σ l y) /
        (∫ y in t, normalizedWeightedNearestGaussianEnvelope ρ δ σ l y) =
      (∫ y in s ∩ t, weightedNearestGaussianEnvelope ρ δ σ l y) /
        (∫ y in t, weightedNearestGaussianEnvelope ρ δ σ l y) := by
  have hZ := normalized_denominator_pos_local hσ hμ h0lo hllo h0M hlM
  have hst := normalized_weightedNearestGaussianEnvelope_setIntegral_eq_ratio
    (s ∩ t) hσ hμ h0lo hllo h0M hlM
  have ht := normalized_weightedNearestGaussianEnvelope_setIntegral_eq_ratio
    t hσ hμ h0lo hllo h0M hlM
  rw [hst, ht]
  field_simp [ne_of_gt hZ, ne_of_gt htpos]

#print axioms normalized_weightedNearestGaussianEnvelope_conditional_ratio

end
end VPSP.R4BranchAdaptedNormalizedConditionalRatioAtom
