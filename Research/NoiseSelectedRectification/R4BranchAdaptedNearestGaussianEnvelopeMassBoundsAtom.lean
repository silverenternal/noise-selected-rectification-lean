import Research.NoiseSelectedRectification.R4BranchAdaptedTwoContactGaussianExactMassAtom

/-!
# Fixed-scale mass bounds for the nearest-contact Gaussian envelope

For a positive fixed Gaussian scale, the literal nearest-contact envelope lies
between one contact profile and the sum of both profiles.  This module transfers
those pointwise inequalities to Lebesgue integrals and substitutes the already
certified exact mass of the two-contact sum.  It neither normalizes a law nor
states a limiting, TV, or manuscript result.
-/

namespace VPSP.R4BranchAdaptedNearestGaussianEnvelopeMassBoundsAtom

noncomputable section

open MeasureTheory
open VPSP.R4BranchAdaptedTwoContactGaussianEnvelopeAtom
open VPSP.R4BranchAdaptedTwoContactGaussianIntegrabilityAtom
open VPSP.R4BranchAdaptedTwoContactGaussianExactMassAtom

/-- At a fixed positive scale, the nearest-contact envelope has at least the
mass of either single Gaussian contact profile. -/
theorem gaussianProfile_mass_le_integral_nearestGaussianEnvelope {σ l : ℝ} (hσ : 0 < σ) :
    Real.sqrt (Real.pi / (1 / (2 * σ ^ 2))) ≤
      ∫ y : ℝ, nearestGaussianEnvelope σ l y := by
  rw [← integral_gaussianProfile hσ]
  exact integral_mono (integrable_gaussianProfile hσ)
    (integrable_nearestGaussianEnvelope (l := l) hσ)
    (fun y => gaussianProfile_left_le_nearestGaussianEnvelope hσ)

/-- At a fixed positive scale, the nearest-contact envelope has no more mass
than the sum of the two literal contact profiles. -/
theorem integral_nearestGaussianEnvelope_le_twoContactGaussianSum_mass {σ l : ℝ}
    (hσ : 0 < σ) :
    (∫ y : ℝ, nearestGaussianEnvelope σ l y) ≤
      2 * Real.sqrt (Real.pi / (1 / (2 * σ ^ 2))) := by
  rw [← integral_twoContactGaussianSum (l := l) hσ]
  exact integral_mono (integrable_nearestGaussianEnvelope (l := l) hσ)
    (integrable_twoContactGaussianSum (l := l) hσ)
    (fun y => nearestGaussianEnvelope_le_twoContactSum σ l y)

/-- Concrete fixed-scale two-sided mass bounds for the literal nearest-contact
Gaussian envelope. -/
theorem nearestGaussianEnvelope_integral_bounds {σ l : ℝ} (hσ : 0 < σ) :
    Real.sqrt (Real.pi / (1 / (2 * σ ^ 2))) ≤
      ∫ y : ℝ, nearestGaussianEnvelope σ l y ∧
    (∫ y : ℝ, nearestGaussianEnvelope σ l y) ≤
      2 * Real.sqrt (Real.pi / (1 / (2 * σ ^ 2))) := by
  exact ⟨gaussianProfile_mass_le_integral_nearestGaussianEnvelope (l := l) hσ,
    integral_nearestGaussianEnvelope_le_twoContactGaussianSum_mass (l := l) hσ⟩

#print axioms gaussianProfile_mass_le_integral_nearestGaussianEnvelope
#print axioms integral_nearestGaussianEnvelope_le_twoContactGaussianSum_mass
#print axioms nearestGaussianEnvelope_integral_bounds

end
end VPSP.R4BranchAdaptedNearestGaussianEnvelopeMassBoundsAtom
