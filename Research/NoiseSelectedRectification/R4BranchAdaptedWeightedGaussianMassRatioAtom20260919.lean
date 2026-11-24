import Research.NoiseSelectedRectification.R4BranchAdaptedWeightedGaussianNormalizationBoundsAtom20260919
import Research.NoiseSelectedRectification.R4BranchAdaptedWeightedGaussianLowerMassAtom20260919

/-!
# Fixed-scale branch mass-ratio bound

The two-sided contact sandwich gives a quantitative upper bound for the mass
of any measurable branch window after division by the full envelope mass.  It
is a fixed-scale ratio estimate only; no moving-scale limit or NSR-S claim is
made.
-/

namespace VPSP.R4BranchAdaptedWeightedGaussianMassRatioAtom

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedWeightedGaussianMassBoundsAtom
open VPSP.R4BranchAdaptedWeightedGaussianNormalizationBoundsAtom
open VPSP.R4BranchAdaptedWeightedGaussianLowerMassAtom

/-- Every measurable window has normalized envelope mass at most `2 M / μ`
when the two selected contact values lie in `[μ,M]`, with `μ > 0`. -/
theorem weightedNearestGaussian_setMass_ratio_le
    {ρ : ℝ → ℝ} {δ σ l μ M : ℝ} (s : Set ℝ)
    (hσ : 0 < σ) (hμ : 0 < μ)
    (h0lo : μ ≤ ρ 0) (hllo : μ ≤ ρ (δ * l))
    (h0M : ρ 0 ≤ M) (hlM : ρ (δ * l) ≤ M) :
    (∫ y in s, weightedNearestGaussianEnvelope ρ δ σ l y) /
        (∫ y : ℝ, weightedNearestGaussianEnvelope ρ δ σ l y) ≤
      2 * M / μ := by
  have h0 : 0 ≤ ρ 0 := le_trans hμ.le h0lo
  have hl : 0 ≤ ρ (δ * l) := le_trans hμ.le hllo
  have hbase : 0 < Real.sqrt (Real.pi / (1 / (2 * σ ^ 2))) := by
    positivity
  have hL : μ * Real.sqrt (Real.pi / (1 / (2 * σ ^ 2))) ≤
      ∫ y : ℝ, weightedNearestGaussianEnvelope ρ δ σ l y :=
    integral_weightedNearestGaussianEnvelope_lower hσ hμ h0lo hllo h0M hlM
  have hZ : 0 < ∫ y : ℝ, weightedNearestGaussianEnvelope ρ δ σ l y :=
    lt_of_lt_of_le (mul_pos hμ hbase) hL
  have hnum_nonneg : 0 ≤ ∫ y in s, weightedNearestGaussianEnvelope ρ δ σ l y := by
    exact setIntegral_nonneg_of_ae
      (ae_of_all volume (fun y => weightedNearestGaussianEnvelope_nonneg h0 hl))
  have hnum : (∫ y in s, weightedNearestGaussianEnvelope ρ δ σ l y) ≤
      M * (2 * Real.sqrt (Real.pi / (1 / (2 * σ ^ 2)))) := by
    exact le_trans
      (setIntegral_le_integral
        (integrable_weightedNearestGaussianEnvelope hσ h0 hl h0M hlM)
        (ae_of_all volume (fun y => weightedNearestGaussianEnvelope_nonneg h0 hl)))
      (integral_weightedNearestGaussianEnvelope_le hσ h0 hl h0M hlM)
  have hM : 0 ≤ M := le_trans h0 h0M
  have hratio : 0 ≤ 2 * M / μ := by positivity
  apply (div_le_iff₀ hZ).2
  calc
    (∫ y in s, weightedNearestGaussianEnvelope ρ δ σ l y) ≤
        M * (2 * Real.sqrt (Real.pi / (1 / (2 * σ ^ 2)))) := hnum
    _ = (2 * M / μ) * (μ * Real.sqrt (Real.pi / (1 / (2 * σ ^ 2)))) := by
      field_simp
    _ ≤ (2 * M / μ) * (∫ y : ℝ, weightedNearestGaussianEnvelope ρ δ σ l y) := by
      exact mul_le_mul_of_nonneg_left hL hratio

#print axioms weightedNearestGaussian_setMass_ratio_le

end
end VPSP.R4BranchAdaptedWeightedGaussianMassRatioAtom
