import Research.NoiseSelectedRectification.R4BranchAdaptedTwoContactGaussianEnvelopeAtom

/-!
# Finite mass for the two-contact Gaussian envelope

At a fixed positive scale, the sum of the two translated Gaussian profiles is
Lebesgue integrable.  Together with the previously certified pointwise envelope
inequality, this supplies a finite-mass majorant for the literal nearest-contact
profile.  This file does not identify the mass, normalize a probability law, or
prove a limiting/TV statement.
-/

namespace VPSP.R4BranchAdaptedTwoContactGaussianIntegrabilityAtom

noncomputable section

open MeasureTheory
open VPSP.R4BranchAdaptedTwoContactGaussianEnvelopeAtom

/-- A fixed positive-scale Gaussian profile is Lebesgue integrable. -/
theorem integrable_gaussianProfile {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun y : ℝ => gaussianProfile σ y) volume := by
  have hbase : Integrable (fun y : ℝ => Real.exp (-(1 / (2 * σ ^ 2)) * y ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  convert hbase using 1
  funext y
  unfold gaussianProfile
  congr 1
  field_simp

/-- Translation preserves finite mass of the fixed-scale Gaussian profile. -/
theorem integrable_gaussianProfile_sub {σ l : ℝ} (hσ : 0 < σ) :
    Integrable (fun y : ℝ => gaussianProfile σ (y - l)) volume := by
  exact (integrable_gaussianProfile hσ).comp_sub_right l

/-- The two literal contact profiles form a finite-mass majorant. -/
theorem integrable_twoContactGaussianSum {σ l : ℝ} (hσ : 0 < σ) :
    Integrable (fun y : ℝ => gaussianProfile σ y + gaussianProfile σ (y - l)) volume := by
  exact (integrable_gaussianProfile hσ).add (integrable_gaussianProfile_sub hσ)

/-- The literal nearest-contact envelope has finite Lebesgue mass at each
fixed positive scale. -/
theorem integrable_nearestGaussianEnvelope {σ l : ℝ} (hσ : 0 < σ) :
    Integrable (fun y : ℝ => nearestGaussianEnvelope σ l y) volume := by
  apply Integrable.mono' (integrable_twoContactGaussianSum (l := l) hσ)
  · unfold nearestGaussianEnvelope gaussianProfile VPSP.R4BranchAdaptedCanonicalGeometryAtom.twoContactDistance
    fun_prop
  · filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact nearestGaussianEnvelope_le_twoContactSum σ l y
    · unfold nearestGaussianEnvelope gaussianProfile
      positivity

/-- The nearest-contact profile is pointwise dominated by an integrable
fixed-scale two-contact majorant. -/
theorem nearestGaussianEnvelope_le_integrable_majorant {σ l : ℝ} (hσ : 0 < σ) :
    (∀ y : ℝ, nearestGaussianEnvelope σ l y ≤
      gaussianProfile σ y + gaussianProfile σ (y - l)) ∧
    Integrable (fun y : ℝ => gaussianProfile σ y + gaussianProfile σ (y - l)) volume := by
  exact ⟨fun y => nearestGaussianEnvelope_le_twoContactSum σ l y,
    integrable_twoContactGaussianSum hσ⟩

#print axioms integrable_gaussianProfile
#print axioms integrable_gaussianProfile_sub
#print axioms integrable_twoContactGaussianSum
#print axioms integrable_nearestGaussianEnvelope
#print axioms nearestGaussianEnvelope_le_integrable_majorant

end
end VPSP.R4BranchAdaptedTwoContactGaussianIntegrabilityAtom
