import Research.NoiseSelectedRectification.RadialTwistCoreCenteredLimit
import Research.NoiseSelectedRectification.RadialTwistGlobalOutsideCenteredDefect

/-!
# Full fixed-centre posterior selection

This file closes the two-branch fixed-centre endpoint theorem.  The core
branch is controlled by the epsilon--radius argument.  The outside branch is
kept as one centred numerator, never divided by its own vanishing mass, and
is multiplied only by the inverse core mass, which has an independent
fixed-box bound.
-/

namespace VPSP.RadialTwistFullFixedCentreLimit

open Set Filter Topology Metric
open scoped ENNReal NNReal
open VPSP.GaussianRadialTwist
open VPSP.RadialTwistCoreInjectivity
open VPSP.RadialTwistCoreInteriorMargin
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistLocalPosteriorRescaling
open VPSP.RadialTwistLocalCorePosterior
open VPSP.RadialTwistCoreAnnulusSchedule
open VPSP.RadialTwistFixedWindowNormalizedCenteredLimit
open VPSP.RadialTwistCoreCenteredLimit
open VPSP.RadialTwistGlobalOutsideCenteredDefect
open VPSP.PosteriorMultibranchQuotient
open VPSP.TranslatedDilatedGaussianMass

noncomputable section

/-- At a strictly interior core source point, the complete positive-noise
posterior velocity at the contracted centre selects the terminal base drift.
This is a fixed-centre theorem; no characteristic or global polar-factor
selection is claimed here. -/
theorem posteriorVelocity_tendsto_terminalBaseDrift_at_contractedCentre
    {kappa alpha c delta r0 B0 : ℝ} {x0 : ℝ × ℝ}
    (hkappa : 0 < kappa) (hkappaSmall : 4 * |kappa| ≤ alpha)
    (hc : 0 < c) (hc1 : c ≤ 1) (halpha : 18 * alpha < 1)
    (hdelta : 0 < delta)
    (hmargin : radiusSquared x0 ≤ coreThreshold kappa alpha - delta)
    (hr0 : 0 < r0) (hx0B : radiusSquared x0 ≤ B0) :
    Tendsto
      (fun epsilon : ℝ =>
        posteriorVelocity kappa c (1 - epsilon)
          (ouContractedInterpolation kappa c (1 - epsilon) x0))
      (nhdsWithin (0 : ℝ) (Ioi 0))
      (nhds (terminalBaseDrift kappa c x0)) := by
  let l : Filter ℝ := nhdsWithin (0 : ℝ) (Ioi 0)
  let outsideDefect : ℝ → ℝ × ℝ := fun epsilon =>
    outsidePosteriorNumerator kappa alpha c (1 - epsilon)
        (ouContractedInterpolation kappa c (1 - epsilon) x0) -
      outsidePosteriorDenominatorReal kappa alpha c (1 - epsilon)
          (ouContractedInterpolation kappa c (1 - epsilon) x0) •
        terminalBaseDrift kappa c x0
  let coreInv : ℝ → ℝ := fun epsilon =>
    (corePosteriorDenominator kappa alpha c (1 - epsilon)
      (ouContractedInterpolation kappa c (1 - epsilon) x0)).toReal⁻¹
  let lowerInv : ℝ → ℝ := fun epsilon =>
    ((localMassLowerConstant B0 r0 *
      localKernelMassScale alpha c (1 - epsilon) r0).toReal)⁻¹
  have hQdelta : 0 ≤ coreThreshold kappa alpha - delta := by
    exact (show 0 ≤ radiusSquared x0 by
      unfold radiusSquared
      positivity).trans hmargin
  have hcore := normalizedCoreCenteredDefect_tendsto_zero
    hkappa.ne' hkappaSmall hc hc1 halpha hdelta hmargin hr0 hx0B
  have houtside : Tendsto outsideDefect l (nhds 0) := by
    exact outsideCenteredDefect_tendsto_zero_at_contractedCentre
      (Q := coreThreshold kappa alpha) rfl hQdelta hdelta hc hc1 hmargin
  have hlowerInv : Tendsto lowerInv l
      (nhds (((localMassLowerConstant B0 r0).toReal *
        terminalLocalKernelMassScaleReal alpha c r0)⁻¹)) := by
    exact denominatorLowerInverse_twoScale_tendsto
      (α := alpha) (B0 := B0) hc hr0
  have hupper : Tendsto (fun epsilon => lowerInv epsilon * ‖outsideDefect epsilon‖)
      l (nhds 0) := by
    simpa using hlowerInv.mul houtside.norm
  have hsafe0 := eventually_fixedRadius_safe (x0 := x0) (r0 := r0) hdelta
  have hone : ∀ᶠ epsilon in l, epsilon ≤ 1 :=
    (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
      inf_le_left
  have houtsideScaled : Tendsto
      (fun epsilon => coreInv epsilon * ‖outsideDefect epsilon‖)
      l (nhds 0) := by
    apply squeeze_zero'
    · filter_upwards with epsilon
      exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (norm_nonneg _)
    · filter_upwards [self_mem_nhdsWithin, hone, hsafe0]
        with epsilon hepsilon hepsilonOne hsafe
      have ht0 : 0 ≤ 1 - epsilon := by linarith
      have ht1 : 1 - epsilon < 1 := sub_lt_self 1 hepsilon
      have hinv := corePosteriorDenominator_toReal_inv_le_fixedLower
        hkappa.ne' hkappaSmall hc hc1 ht0 ht1 hdelta hmargin hr0 hsafe hx0B
      exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    · exact hupper
  have hsum : Tendsto
      (fun epsilon =>
        ‖normalizedCoreCenteredDefect kappa alpha c x0 epsilon‖ +
          coreInv epsilon * ‖outsideDefect epsilon‖)
      l (nhds 0) := by
    simpa using hcore.norm.add houtsideScaled
  have hnorm : Tendsto
      (fun epsilon =>
        ‖posteriorVelocity kappa c (1 - epsilon)
            (ouContractedInterpolation kappa c (1 - epsilon) x0) -
          terminalBaseDrift kappa c x0‖)
      l (nhds 0) := by
    apply squeeze_zero'
      (g := fun epsilon =>
        ‖normalizedCoreCenteredDefect kappa alpha c x0 epsilon‖ +
          coreInv epsilon * ‖outsideDefect epsilon‖)
    · filter_upwards with epsilon
      exact norm_nonneg _
    · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
      have ht1 : 1 - epsilon < 1 := sub_lt_self 1 hepsilon
      let z := ouContractedInterpolation kappa c (1 - epsilon) x0
      have hcorePos : 0 < corePosteriorDenominatorReal
          kappa alpha c (1 - epsilon) z :=
        corePosteriorDenominatorReal_pos hkappa hkappaSmall hc ht1 z
      have houtNonneg : 0 ≤ outsidePosteriorDenominatorReal
          kappa alpha c (1 - epsilon) z := by
        unfold outsidePosteriorDenominatorReal
        exact ENNReal.toReal_nonneg
      have hgate :=
        norm_fullVelocity_sub_reference_le_coreNormalized_add_outsideCentered
          (corePosteriorNumerator kappa alpha c (1 - epsilon) z)
          (outsidePosteriorNumerator kappa alpha c (1 - epsilon) z)
          (terminalBaseDrift kappa c x0) hcorePos houtNonneg
      rw [posteriorVelocity_eq_fullVelocity hc ht1]
      simpa [z, normalizedCoreCenteredDefect, coreInv, outsideDefect,
        corePosteriorDenominatorReal] using hgate
    · exact hsum
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact hnorm

end


end VPSP.RadialTwistFullFixedCentreLimit

#print axioms VPSP.RadialTwistFullFixedCentreLimit.posteriorVelocity_tendsto_terminalBaseDrift_at_contractedCentre
