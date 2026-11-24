import Research.NoiseSelectedRectification.R4BranchAdaptedWeightedGaussianMassRatioAtom20260919
import Research.NoiseSelectedRectification.R4BranchAdaptedWeightedGaussianProbabilityBridge
import Research.NoiseSelectedRectification.R4BranchAdaptedWeightedGaussianLowerMassAtom20260919

/-!
# Fixed-scale normalized branch-window probability bridge

The literal normalized nearest-contact Gaussian turns every measurable window
mass into the corresponding unnormalized mass divided by the common positive
normalizer.  Combining this identity with the denominator sandwich gives a
quantitative window-probability bound.  This remains a fixed-scale atom; it
does not assert a moving-scale limit or an NSR-S identification.
-/

namespace VPSP.R4BranchAdaptedNormalizedWindowProbabilityAtom

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedWeightedGaussianMassRatioAtom
open VPSP.R4BranchAdaptedWeightedGaussianProbabilityBridge
open VPSP.R4BranchAdaptedWeightedGaussianLowerMassAtom
open VPSP.R4BranchAdaptedWeightedGaussianMassBoundsAtom

private theorem normalized_denominator_pos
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

/-- The normalized mass of any measurable window is exactly its unnormalized
    envelope mass divided by the total envelope mass. -/
theorem normalized_weightedNearestGaussianEnvelope_setIntegral_eq_ratio
    {ρ : ℝ → ℝ} {δ σ l μ M : ℝ} (s : Set ℝ)
    (hσ : 0 < σ) (hμ : 0 < μ)
    (h0lo : μ ≤ ρ 0) (hllo : μ ≤ ρ (δ * l))
    (h0M : ρ 0 ≤ M) (hlM : ρ (δ * l) ≤ M) :
    (∫ y in s, normalizedWeightedNearestGaussianEnvelope ρ δ σ l y) =
      (∫ y in s, weightedNearestGaussianEnvelope ρ δ σ l y) /
        (∫ y : ℝ, weightedNearestGaussianEnvelope ρ δ σ l y) := by
  have hZ := normalized_denominator_pos hσ hμ h0lo hllo h0M hlM
  unfold normalizedWeightedNearestGaussianEnvelope
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const]

/-- Every measurable normalized window has mass bounded by the explicit
    contact-cap/floor ratio `2 * M / μ`. -/
theorem normalized_weightedNearestGaussianEnvelope_setIntegral_le
    {ρ : ℝ → ℝ} {δ σ l μ M : ℝ} (s : Set ℝ)
    (hσ : 0 < σ) (hμ : 0 < μ)
    (h0lo : μ ≤ ρ 0) (hllo : μ ≤ ρ (δ * l))
    (h0M : ρ 0 ≤ M) (hlM : ρ (δ * l) ≤ M) :
    (∫ y in s, normalizedWeightedNearestGaussianEnvelope ρ δ σ l y) ≤
      2 * M / μ := by
  rw [normalized_weightedNearestGaussianEnvelope_setIntegral_eq_ratio s
    hσ hμ h0lo hllo h0M hlM]
  exact weightedNearestGaussian_setMass_ratio_le s hσ hμ h0lo hllo h0M hlM

#print axioms normalized_weightedNearestGaussianEnvelope_setIntegral_eq_ratio
#print axioms normalized_weightedNearestGaussianEnvelope_setIntegral_le

end
end VPSP.R4BranchAdaptedNormalizedWindowProbabilityAtom
