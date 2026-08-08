import Research.NoiseSelectedRectification.RadialTwistMidpointSmallNoisePhaseBudget

/-!
# Small-noise midpoint kernel bridge and local integral transport

The small-phase budget controls the displacement of the positive-refresh
centre in units of the posterior variance.  This file records the next
strictly local consequence: a displaced planar Gaussian is dominated by a
double-variance Gaussian about its zero-refresh centre.  The estimate is
pointwise and lifts monotonically to every source-set `lintegral`.

It deliberately does **not** claim the missing full-cell Tannery majorant.
To obtain one, the double-variance zero-refresh kernel must still be pushed
through the full target-energy band with a positive-noise Jacobian comparison,
and the complementary output gap must be uniform in the phase index.
-/

namespace VPSP.RadialTwistMidpointSmallNoiseCellIntegration

open Set MeasureTheory
open scoped ENNReal
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCoreJacobian
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistMidpointRegularLocalFamily
open VPSP.RadialTwistMidpointRegularPhasePartition
open VPSP.RadialTwistMidpointTargetCompactGap
open VPSP.RadialTwistMidpointSmallNoisePhaseBudget

noncomputable section

/-! ## A reusable two-dimensional Gaussian centre bridge -/

/-- Euclidean-energy form of the elementary inequality
`|u + w|² ≥ |u|² / 2 - |w|²`.  The ambient product norm is not used here. -/
private theorem radiusSquared_add_lower (u w : ℝ × ℝ) :
    radiusSquared u / 2 - radiusSquared w ≤ radiusSquared (u + w) := by
  unfold radiusSquared
  dsimp
  nlinarith [sq_nonneg (u.1 + 2 * w.1), sq_nonneg (u.2 + 2 * w.2)]

private theorem radiusSquared_neg (u : ℝ × ℝ) :
    radiusSquared (-u) = radiusSquared u := by
  unfold radiusSquared
  simp only [Prod.fst_neg, Prod.snd_neg]
  ring

/-- A Gaussian whose centre has standardized squared displacement at most
`B` is bounded by a double-variance Gaussian about the reference centre.
The explicit factor `2 exp B` is dimension-two normalization plus the
completion-of-squares loss. -/
theorem additiveGaussianKernelReal_center_bridge
    {v B : ℝ} (hv : 0 < v)
    (m_actual m_reference target : ℝ × ℝ)
    (hshift : radiusSquared (m_actual - m_reference) / (2 * v) ≤ B) :
    additiveGaussianKernelReal v m_actual target ≤
      2 * Real.exp B *
        additiveGaussianKernelReal (2 * v) m_reference target := by
  have hden : 0 < 2 * v := by positivity
  have hdecomp : target - m_actual =
      (target - m_reference) + (m_reference - m_actual) := by
    abel
  have hlower :
      radiusSquared (target - m_reference) / 2 -
          radiusSquared (m_reference - m_actual) ≤
        radiusSquared (target - m_actual) := by
    rw [hdecomp]
    exact radiusSquared_add_lower _ _
  have hshift' :
      radiusSquared (m_reference - m_actual) / (2 * v) ≤ B := by
    rw [show m_reference - m_actual = -(m_actual - m_reference) by abel,
      radiusSquared_neg]
    exact hshift
  have hdiv :
      (radiusSquared (target - m_reference) / 2 -
          radiusSquared (m_reference - m_actual)) / (2 * v) ≤
        radiusSquared (target - m_actual) / (2 * v) :=
    (div_le_div_iff_of_pos_right hden).2 hlower
  have hexponent :
      -radiusSquared (target - m_actual) / (2 * v) ≤
        B + (-radiusSquared (target - m_reference) / (4 * v)) := by
    have hneg := neg_le_neg hdiv
    calc
      -radiusSquared (target - m_actual) / (2 * v) ≤
          -(radiusSquared (target - m_reference) / 2 -
            radiusSquared (m_reference - m_actual)) / (2 * v) := by
        simpa only [neg_div] using hneg
      _ = -radiusSquared (target - m_reference) / (4 * v) +
          radiusSquared (m_reference - m_actual) / (2 * v) := by
        field_simp [ne_of_gt hv]
        ring
      _ ≤ B + (-radiusSquared (target - m_reference) / (4 * v)) := by
        linarith
  have hexp :
      Real.exp (-radiusSquared (target - m_actual) / (2 * v)) ≤
        Real.exp B * Real.exp (-radiusSquared (target - m_reference) / (4 * v)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hexponent
  unfold additiveGaussianKernelReal
  have hpref : 0 ≤ (2 * Real.pi * v)⁻¹ := by positivity
  calc
    (2 * Real.pi * v)⁻¹ *
        Real.exp (-radiusSquared (target - m_actual) / (2 * v)) ≤
        (2 * Real.pi * v)⁻¹ *
          (Real.exp B * Real.exp (-radiusSquared (target - m_reference) / (4 * v))) :=
      mul_le_mul_of_nonneg_left hexp hpref
    _ = 2 * Real.exp B *
        ((2 * Real.pi * (2 * v))⁻¹ *
          Real.exp (-radiusSquared (target - m_reference) / (2 * (2 * v)))) := by
      field_simp [ne_of_gt hv, Real.pi_ne_zero]
      ring_nf

/-! ## Midpoint small-phase specialization and local integration -/

/-- In the genuinely small phase regime, the actual midpoint source kernel
is pointwise dominated by the zero-refresh centre with doubled posterior
variance.  Unlike a height bound, this retains the target geometry. -/
theorem midpointActualSourceKernel_le_smallNoise_zeroRefreshBridge
    {c : ℝ} (hc : 0 < c) (i : ℕ × Bool)
    (hsmall : c < 1 / ((i.1 : ℝ) + 1))
    {z : ℝ × ℝ} (hz : z ∈ midpointRemotePhaseCell i) :
    midpointActualSourceKernel c z ≤
      2 * Real.exp 3 *
        additiveGaussianKernelReal
          (2 * ouPosteriorVariance c (1 / 2 : ℝ))
          (straightInterpolation Real.pi (1 / 2 : ℝ) z) midpointFixedTarget := by
  unfold midpointActualSourceKernel
  apply additiveGaussianKernelReal_center_bridge
    (ouPosteriorVariance_pos hc (by norm_num))
  exact standardized_midpoint_shift_le_three_on_small_noise_phase_cell
    hc i hsmall hz

/-- The pointwise small-phase bridge lifts to every source set in the
nonnegative `lintegral` normalization.  This is the local integration step
that remains valid before a global change-of-variables argument is supplied. -/
theorem lintegral_midpointActualSourceKernel_le_smallNoise_zeroRefreshBridge
    {c : ℝ} (hc : 0 < c) (i : ℕ × Bool)
    (hsmall : c < 1 / ((i.1 : ℝ) + 1))
    (L : Set (ℝ × ℝ))
    (hLmeas : MeasurableSet L)
    (hL : L ⊆ midpointRemotePhaseCell i) :
    ∫⁻ z in L, ENNReal.ofReal (midpointActualSourceKernel c z)
        ∂standardGaussianMeasure ≤
      ∫⁻ z in L, ENNReal.ofReal
        (2 * Real.exp 3 *
          additiveGaussianKernelReal
            (2 * ouPosteriorVariance c (1 / 2 : ℝ))
            (straightInterpolation Real.pi (1 / 2 : ℝ) z) midpointFixedTarget)
          ∂standardGaussianMeasure := by
  exact setLIntegral_mono' hLmeas fun z hz =>
    ENNReal.ofReal_le_ofReal
      (midpointActualSourceKernel_le_smallNoise_zeroRefreshBridge
        hc i hsmall (hL hz))

/-- The preceding transport estimate specialized to the complete literal
phase cell.  It is an actual integrated cell inequality, but its right-hand
side is intentionally left as the geometrically meaningful zero-refresh
bridge integral rather than replaced by the invalid `c⁻¹` height bound. -/
theorem lintegral_midpointRemotePhaseCell_le_smallNoise_zeroRefreshBridge
    {c : ℝ} (hc : 0 < c) (i : ℕ × Bool)
    (hsmall : c < 1 / ((i.1 : ℝ) + 1)) :
    ∫⁻ z in midpointRemotePhaseCell i,
        ENNReal.ofReal (midpointActualSourceKernel c z)
          ∂standardGaussianMeasure ≤
      ∫⁻ z in midpointRemotePhaseCell i, ENNReal.ofReal
        (2 * Real.exp 3 *
          additiveGaussianKernelReal
            (2 * ouPosteriorVariance c (1 / 2 : ℝ))
            (straightInterpolation Real.pi (1 / 2 : ℝ) z) midpointFixedTarget)
          ∂standardGaussianMeasure := by
  exact lintegral_midpointActualSourceKernel_le_smallNoise_zeroRefreshBridge
    hc i hsmall (midpointRemotePhaseCell i)
    (measurableSet_midpointRemotePhaseCell i) (subset_rfl)

end

end VPSP.RadialTwistMidpointSmallNoiseCellIntegration

#print axioms
  VPSP.RadialTwistMidpointSmallNoiseCellIntegration.additiveGaussianKernelReal_center_bridge
#print axioms
  VPSP.RadialTwistMidpointSmallNoiseCellIntegration.midpointActualSourceKernel_le_smallNoise_zeroRefreshBridge
#print axioms
  VPSP.RadialTwistMidpointSmallNoiseCellIntegration.lintegral_midpointActualSourceKernel_le_smallNoise_zeroRefreshBridge
#print axioms
  VPSP.RadialTwistMidpointSmallNoiseCellIntegration.lintegral_midpointRemotePhaseCell_le_smallNoise_zeroRefreshBridge
