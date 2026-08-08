import Research.NoiseSelectedRectification.RadialTwistFixedWindowCenteredLimit
import Research.NoiseSelectedRectification.RadialTwistCoreAnnulusSchedule

/-!
# Normalized fixed-window centred limit

The fixed-window dominated-convergence theorem previously accepted a bound
for `affineRadialTwistDerivative` as an external hypothesis.  Here that bound
is generated from the actual radial twist: the map is `C¹`, its bundled
Fréchet derivative is continuous, and a continuous derivative is bounded on
every closed ball.

The second half combines the resulting unnormalized centred limit with an
independent fixed-radius lower bound for the actual core posterior
denominator.  No limit of the actual denominator is assumed; boundedness of
its reciprocal is sufficient.
-/

namespace VPSP.RadialTwistFixedWindowNormalizedCenteredLimit

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCoreInjectivity
open VPSP.RadialTwistCoreInteriorMargin
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistLocalCorePosterior
open VPSP.RadialTwistLocalCoreNumerator
open VPSP.RadialTwistLocalPosteriorRescaling
open VPSP.RadialTwistFixedWindowCenteredLimit
open VPSP.RadialTwistCoreAnnulusSchedule
open VPSP.TranslatedDilatedGaussianMass

noncomputable section

/-- The explicit nonlinear radial twist is continuously differentiable. -/
theorem contDiff_one_affineRadialTwist (kappa : ℝ) :
    ContDiff ℝ 1 (affineRadialTwist kappa) := by
  unfold affineRadialTwist affineProfile radialTwist rotate radiusSquared
  fun_prop

/-- Continuity of the actual bundled derivative.  This is obtained from the
`C¹` map and the already proved identification of its Fréchet derivative,
rather than postulated from the displayed matrix formula. -/
theorem continuous_affineRadialTwistDerivative (kappa : ℝ) :
    Continuous (affineRadialTwistDerivative kappa) := by
  have hfderiv := (contDiff_one_affineRadialTwist kappa).continuous_fderiv
    (by norm_num)
  have heq : (fun z => affineRadialTwistDerivative kappa z) =
      (fun z => fderiv ℝ (affineRadialTwist kappa) z) := by
    funext z
    exact (hasFDerivAt_affineRadialTwist kappa z).fderiv.symm
  change Continuous (fun z => affineRadialTwistDerivative kappa z)
  rw [heq]
  exact hfderiv

/-- Every closed source ball carries a nonnegative finite bound for the true
radial-twist derivative. -/
theorem exists_affineRadialTwistDerivative_bound_closedBall
    (kappa : ℝ) (x0 : ℝ × ℝ) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ z ∈ Metric.closedBall x0 R,
        ‖affineRadialTwistDerivative kappa z‖ ≤ M := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall x0 R).exists_bound_of_continuousOn
      (continuous_affineRadialTwistDerivative kappa).continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro z hz
  exact (hC z hz).trans (le_max_left _ _)

/-- Consequently the fixed-window centred defect tends to zero without an
external derivative-bound hypothesis. -/
theorem centeredRescaledLocalCorePosteriorNumerator_tendsto_zero_auto
    {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R)
    (kappa : ℝ) (x0 : ℝ × ℝ) :
    Tendsto
      (fun epsilon : ℝ =>
        rescaledLocalCorePosteriorNumerator kappa c epsilon x0 R -
          rescaledLocalCorePosteriorDenominator kappa c epsilon x0 R •
            terminalBaseDrift kappa c x0)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) := by
  obtain ⟨M, hM, hderiv⟩ :=
    exists_affineRadialTwistDerivative_bound_closedBall kappa x0 R
  exact centeredRescaledLocalCorePosteriorNumerator_tendsto_zero
    hc hR hM kappa x0 hderiv

/-- The reciprocal of the actual core denominator is bounded by the
reciprocal of the certified fixed-radius lower factor. -/
theorem corePosteriorDenominator_toReal_inv_le_fixedLower
    {kappa alpha c t delta r0 B0 : ℝ} {x0 : ℝ × ℝ}
    (hkappa : kappa ≠ 0) (hkappaSmall : 4 * |kappa| ≤ alpha)
    (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hdelta : 0 < delta)
    (hmargin : radiusSquared x0 ≤ coreThreshold kappa alpha - delta)
    (hr0 : 0 < r0)
    (hsafe0 : (1 - t) * r0 ≤ safeScaledRadius x0 delta)
    (hx0B : radiusSquared x0 ≤ B0) :
    (corePosteriorDenominator kappa alpha c t
      (ouContractedInterpolation kappa c t x0)).toReal⁻¹ ≤
      ((localMassLowerConstant B0 r0 *
        localKernelMassScale alpha c t r0).toReal)⁻¹ := by
  let L : ENNReal := localMassLowerConstant B0 r0 *
    localKernelMassScale alpha c t r0
  let D : ENNReal := corePosteriorDenominator kappa alpha c t
    (ouContractedInterpolation kappa c t x0)
  have hLleD : L ≤ D :=
    local_core_denominator_scale_cancelled_lower hkappa hkappaSmall hc hc1
      ht0 ht1 hdelta hmargin hr0.le hsafe0 hx0B
  have hLtop : L ≠ ∞ := by
    unfold L localMassLowerConstant unitScaleGaussianDensityLower
      localKernelMassScale
    repeat' apply ENNReal.mul_ne_top
    all_goals exact ENNReal.ofReal_ne_top
  have hDtop : D ≠ ∞ :=
    (corePosteriorDenominator_lt_top hc ht1
      (ouContractedInterpolation kappa c t x0)).ne
  have hLposENN : 0 < L := by
    unfold L
    exact ENNReal.mul_pos
      (ne_of_gt (localMassLowerConstant_pos hr0))
      (ne_of_gt (localKernelMassScale_pos hc))
  have hLpos : 0 < L.toReal := ENNReal.toReal_pos hLposENN.ne' hLtop
  have hDreal : L.toReal ≤ D.toReal :=
    (ENNReal.toReal_le_toReal hLtop hDtop).2 hLleD
  have hDpos : 0 < D.toReal := hLpos.trans_le hDreal
  exact (inv_le_inv₀ hDpos hLpos).2 hDreal

/-- The genuine fixed-window local centred defect, divided by the actual
core posterior denominator, tends to zero.  The denominator is controlled
on an independent fixed inner box `r0`; it is not replaced by the local
window denominator and no convergence of the actual denominator is assumed. -/
theorem normalized_fixedWindowLocalCenteredDefect_tendsto_zero
    {kappa alpha c delta R r0 B0 : ℝ} {x0 : ℝ × ℝ}
    (hkappa : kappa ≠ 0) (hkappaSmall : 4 * |kappa| ≤ alpha)
    (hc : 0 < c) (hc1 : c ≤ 1)
    (hdelta : 0 < delta)
    (hmargin : radiusSquared x0 ≤ coreThreshold kappa alpha - delta)
    (hR : 0 ≤ R) (hr0 : 0 < r0)
    (hx0B : radiusSquared x0 ≤ B0) :
    Tendsto
      (fun epsilon : ℝ =>
        (corePosteriorDenominator kappa alpha c (1 - epsilon)
          (ouContractedInterpolation kappa c (1 - epsilon) x0)).toReal⁻¹ •
        (localCorePosteriorNumerator kappa c (1 - epsilon) x0 R -
          localCorePosteriorDenominatorReal kappa c epsilon x0 R •
            terminalBaseDrift kappa c x0))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) := by
  let defect : ℝ → ℝ × ℝ := fun epsilon =>
    localCorePosteriorNumerator kappa c (1 - epsilon) x0 R -
      localCorePosteriorDenominatorReal kappa c epsilon x0 R •
        terminalBaseDrift kappa c x0
  let dinv : ℝ → ℝ := fun epsilon =>
    ((localMassLowerConstant B0 r0 *
      localKernelMassScale alpha c (1 - epsilon) r0).toReal)⁻¹
  have hrescaled :=
    centeredRescaledLocalCorePosteriorNumerator_tendsto_zero_auto
      hc hR kappa x0
  have hdefect : Tendsto defect
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) := by
    apply hrescaled.congr'
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    unfold defect
    rw [localCorePosteriorNumerator_eq_rescaled hepsilon]
    rw [localCorePosteriorDenominatorReal_eq_rescaled hepsilon]
  have hdinv : Tendsto dinv
      (nhdsWithin (0 : ℝ) (Ioi 0))
      (𝓝 (((localMassLowerConstant B0 r0).toReal *
        terminalLocalKernelMassScaleReal alpha c r0)⁻¹)) := by
    exact denominatorLowerInverse_twoScale_tendsto
      (α := alpha) (B0 := B0) hc hr0
  have hbound : Tendsto (fun epsilon => dinv epsilon * ‖defect epsilon‖)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) := by
    simpa using hdinv.mul hdefect.norm
  have hsafe0 := eventually_fixedRadius_safe
    (x0 := x0) (r0 := r0) hdelta
  have hone : ∀ᶠ epsilon in nhdsWithin (0 : ℝ) (Ioi 0), epsilon ≤ 1 :=
    (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
      inf_le_left
  have hnorm : Tendsto
      (fun epsilon : ℝ =>
        ‖(corePosteriorDenominator kappa alpha c (1 - epsilon)
          (ouContractedInterpolation kappa c (1 - epsilon) x0)).toReal⁻¹ •
          defect epsilon‖)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) := by
    apply squeeze_zero'
      (g := fun epsilon => dinv epsilon * ‖defect epsilon‖)
    · filter_upwards with epsilon
      exact norm_nonneg _
    · filter_upwards [self_mem_nhdsWithin, hone, hsafe0]
        with epsilon hepsilon hepsilonOne hsafe
      have ht0 : 0 ≤ 1 - epsilon := by linarith
      have ht1 : 1 - epsilon < 1 := sub_lt_self 1 hepsilon
      have hinv := corePosteriorDenominator_toReal_inv_le_fixedLower
        hkappa hkappaSmall hc hc1 ht0 ht1 hdelta hmargin hr0 hsafe hx0B
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
      exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    · exact hbound
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [defect] using hnorm

end

end VPSP.RadialTwistFixedWindowNormalizedCenteredLimit

#print axioms VPSP.RadialTwistFixedWindowNormalizedCenteredLimit.continuous_affineRadialTwistDerivative
#print axioms VPSP.RadialTwistFixedWindowNormalizedCenteredLimit.exists_affineRadialTwistDerivative_bound_closedBall
#print axioms VPSP.RadialTwistFixedWindowNormalizedCenteredLimit.normalized_fixedWindowLocalCenteredDefect_tendsto_zero
