import Research.NoiseSelectedRectification.P1TwoScalePosteriorAssembly
import Research.NoiseSelectedRectification.P1FullRadialTubeLaw

/-!
# Radial residual-gap complement as a two-scale input

This module does not claim that an arbitrary countable clean fibre has a
small complement.  It records the stronger fact available for the concrete
radial witness: the actual high-energy source complement has a quantitative
`O(epsilon)` mass bound.  The proof chain is geometric rather than
conventional bookkeeping:

1. outside the low-energy widening, the true contracted residual is at least
   `epsilon * sqrt(-log epsilon)`;
2. the actual rescaled Gaussian likelihood is consequently at most
   `(2 / pi) * epsilon` pointwise; and
3. integration uses the real standard-Gaussian source measure, whose mass is
   at most one.

Because this complement is independent of a finite branch head, its scalar
decay gives precisely the uniform-in-head hypothesis of the two-scale
assembly theorem.  It covers the radial high-energy region only; constructing
the corresponding arbitrary-fibre near-level cover remains an O2 task.
-/

namespace VPSP.P1RadialTwoScaleComplement

open Filter Topology MeasureTheory
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistMidpointCausticTubeDecomposition
open VPSP.RadialTwistMidpointAdaptiveTubeSeries
open VPSP.P1FullRadialTubeLaw
open VPSP.P1TwoScalePosteriorAssembly

noncomputable section

/-- The real rescaled source mass outside the epsilon-dependent radial
low-energy widening.  The dummy head index is intentional: the region is
fixed before the finite physical-circle head is chosen. -/
def radialHighEnergyComplement (epsilon : ℝ) (_head : ℕ) : ℝ :=
  ∫ x in midpointHighEnergyComplement epsilon,
    midpointRescaledDenominatorIntegrand Real.pi epsilon x
    ∂standardGaussianMeasure

theorem radialHighEnergyComplement_nonneg
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (head : ℕ) :
    0 ≤ radialHighEnergyComplement epsilon head := by
  unfold radialHighEnergyComplement
  apply integral_nonneg_of_ae
  filter_upwards with x
  exact midpointRescaledDenominatorIntegrand_nonneg hepsilon x

/-- Quantitative residual-gap decay for the actual high-energy complement.
The right hand side is not an assumed tail profile: it is the output of the
radial residual-separation estimate and the probability mass of the true
source measure. -/
theorem radialHighEnergyComplement_abs_le
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon_one : epsilon ≤ 1)
    (head : ℕ) :
    |radialHighEnergyComplement epsilon head| ≤ (2 / Real.pi) * epsilon := by
  rw [abs_of_nonneg (radialHighEnergyComplement_nonneg hepsilon head)]
  simpa [radialHighEnergyComplement] using
    setIntegral_midpointHighEnergyComplement_le hepsilon hepsilon_one

theorem radialHighEnergyComplement_tendsto_zero (head : ℕ) :
    Tendsto (fun epsilon : ℝ => radialHighEnergyComplement epsilon head)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa [radialHighEnergyComplement] using
    midpointHighEnergyComplementContribution_tendsto_zero

/-- The exact uniform-in-head complement condition expected by
`twoScaleNumerator_tendsto`.  Uniformity is valid here because changing the
physical-circle head cannot alter the residual-gap complement region. -/
theorem radialHighEnergyComplement_uniformInHead :
    ∀ eta : ℝ, 0 < eta → ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ), ∀ head : ℕ,
      |radialHighEnergyComplement epsilon head| < eta := by
  exact uniformInIndexComplement_of_tendsto
    (fun epsilon => radialHighEnergyComplement epsilon 0)
    (radialHighEnergyComplement_tendsto_zero 0)

end

end VPSP.P1RadialTwoScaleComplement

#print axioms VPSP.P1RadialTwoScaleComplement.radialHighEnergyComplement_abs_le
#print axioms VPSP.P1RadialTwoScaleComplement.radialHighEnergyComplement_uniformInHead
