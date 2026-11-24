import Research.NoiseSelectedRectification.R4BranchAdaptedWeightedGaussianMassBoundsAtom
import Research.NoiseSelectedRectification.R4BranchAdaptedNearestGaussianEnvelopeMassBoundsAtom

/-!
# Fixed-scale branch-adapted weighted Gaussian probability bridge

A strictly positive lower bound at both physical contacts, together with the
already checked upper cap, turns the fixed-scale branch-adapted Gaussian
envelope into a normalized Lebesgue probability density.  This is only a
fixed-scale normalization bridge: it does not identify the algebraic
coalescing-contact kernel in the R4 manuscript, and makes no moving-scale,
asymptotic, total-variation, or manuscript claim.
-/

namespace VPSP.R4BranchAdaptedWeightedGaussianProbabilityBridge

noncomputable section

open MeasureTheory
open VPSP.R4BranchAdaptedNearestContactWeightAtom
open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4BranchAdaptedTwoContactGaussianEnvelopeAtom
open VPSP.R4BranchAdaptedTwoContactGaussianIntegrabilityAtom
open VPSP.R4BranchAdaptedNearestGaussianEnvelopeMassBoundsAtom
open VPSP.R4BranchAdaptedWeightedGaussianMassBoundsAtom

/-- The normalized fixed-scale branch-adapted nearest-contact Gaussian
kernel.  Its denominator is intentionally literal; strict positivity is a
hypothesis of the theorem below. -/
def normalizedWeightedNearestGaussianEnvelope (ρ : ℝ → ℝ) (δ σ l y : ℝ) : ℝ :=
  weightedNearestGaussianEnvelope ρ δ σ l y /
    ∫ z : ℝ, weightedNearestGaussianEnvelope ρ δ σ l z

/-- If both selected physical-contact values lie between the same positive
floor and finite cap, the literal normalized weighted nearest-contact
Gaussian is integrable and has total Lebesgue mass one. -/
theorem normalized_weightedNearestGaussianEnvelope_probability
    {ρ : ℝ → ℝ} {δ σ l μ M : ℝ}
    (hσ : 0 < σ) (hμ : 0 < μ)
    (h0lo : μ ≤ ρ 0) (hllo : μ ≤ ρ (δ * l))
    (h0M : ρ 0 ≤ M) (hlM : ρ (δ * l) ≤ M) :
    Integrable (normalizedWeightedNearestGaussianEnvelope ρ δ σ l) volume ∧
      (∫ y : ℝ, normalizedWeightedNearestGaussianEnvelope ρ δ σ l y) = 1 := by
  have h0 : 0 ≤ ρ 0 := le_trans hμ.le h0lo
  have hl : 0 ≤ ρ (δ * l) := le_trans hμ.le hllo
  have hbase : 0 < Real.sqrt (Real.pi / (1 / (2 * σ ^ 2))) := by
    positivity
  have hweight_floor : ∀ y : ℝ, μ ≤ nearestContactWeight ρ δ l y := by
    intro y
    by_cases h : |y| ≤ |y - l|
    · rw [nearestContactWeight_eq_zero h]
      exact h0lo
    · rw [nearestContactWeight_eq_second (lt_of_not_ge h)]
      exact hllo
  have henv_nonneg : ∀ y : ℝ, 0 ≤ nearestGaussianEnvelope σ l y := by
    intro y
    unfold nearestGaussianEnvelope gaussianProfile
    exact Real.exp_nonneg _
  have hpoint : ∀ y : ℝ,
      μ * nearestGaussianEnvelope σ l y ≤ weightedNearestGaussianEnvelope ρ δ σ l y := by
    intro y
    unfold weightedNearestGaussianEnvelope
    exact mul_le_mul_of_nonneg_right (hweight_floor y) (henv_nonneg y)
  have hintermediate : μ * Real.sqrt (Real.pi / (1 / (2 * σ ^ 2))) ≤
      ∫ y : ℝ, weightedNearestGaussianEnvelope ρ δ σ l y := by
    calc
      μ * Real.sqrt (Real.pi / (1 / (2 * σ ^ 2))) ≤
          μ * ∫ y : ℝ, nearestGaussianEnvelope σ l y := by
        exact mul_le_mul_of_nonneg_left
          (gaussianProfile_mass_le_integral_nearestGaussianEnvelope (l := l) hσ) hμ.le
      _ = ∫ y : ℝ, μ * nearestGaussianEnvelope σ l y := by
        rw [integral_const_mul]
      _ ≤ ∫ y : ℝ, weightedNearestGaussianEnvelope ρ δ σ l y := by
        exact integral_mono
          ((integrable_nearestGaussianEnvelope (l := l) hσ).const_mul μ)
          (integrable_weightedNearestGaussianEnvelope hσ h0 hl h0M hlM)
          hpoint
  have hZpos : 0 < ∫ y : ℝ, weightedNearestGaussianEnvelope ρ δ σ l y :=
    lt_of_lt_of_le (mul_pos hμ hbase) hintermediate
  have hZne : (∫ y : ℝ, weightedNearestGaussianEnvelope ρ δ σ l y) ≠ 0 := ne_of_gt hZpos
  constructor
  · unfold normalizedWeightedNearestGaussianEnvelope
    exact (integrable_weightedNearestGaussianEnvelope hσ h0 hl h0M hlM).div_const _
  · unfold normalizedWeightedNearestGaussianEnvelope
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const]
    field_simp

#print axioms normalized_weightedNearestGaussianEnvelope_probability

end
end VPSP.R4BranchAdaptedWeightedGaussianProbabilityBridge
