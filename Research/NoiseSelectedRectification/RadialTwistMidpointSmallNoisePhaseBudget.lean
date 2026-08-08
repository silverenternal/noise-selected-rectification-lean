import Research.NoiseSelectedRectification.RadialTwistMidpointRegularPhaseSafeNeighborhood
import Research.NoiseSelectedRectification.RadialTwistPreterminalRefreshLimitAtom
import Research.NoiseSelectedRectification.PosteriorSeparationGate

/-!
# Uniform standardized OU-shift budget in the genuinely small phase regime

The pending M4 estimate cannot discard the positive-refresh kernel height.
It does, however, need an honest local fact about the regime
`c < 1 / (n + 1)`.  On the literal phase cell indexed by `n`, the
OU-contracted centre moves by at most a fixed number of posterior standard
deviations, uniformly in `n` and `c` in that regime.

This is not a Tannery majorant: it controls only the centre displacement.  In
particular it does not hide the still-missing positive-noise change-of-
variables/Jacobian comparison or the complement output-gap estimate.
-/

namespace VPSP.RadialTwistMidpointSmallNoisePhaseBudget

open Set
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCoreJacobian
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPreterminalRefreshLimitAtom
open VPSP.RadialTwistMidpointRegularPhasePartition
open VPSP.RadialTwistMidpointTargetCompactGap
open VPSP.RadialTwistMidpointRegularLocalFamily
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.PosteriorSeparationGate

noncomputable section

/-- Every literal remote half-period cell has an explicit source-energy upper
bound in terms of its phase ordinal. -/
theorem radiusSquared_le_remote_phase_budget
    (i : ℕ × Bool) {z : ℝ × ℝ} (hz : z ∈ midpointRemotePhaseCell i) :
    radiusSquared z ≤ 6 + 2 * (i.1 : ℝ) := by
  have hord : midpointRemotePhaseOrdinal i ≤ 2 * i.1 + 1 := by
    unfold midpointRemotePhaseOrdinal
    split <;> omega
  have hordReal : (midpointRemotePhaseOrdinal i : ℝ) ≤
      2 * (i.1 : ℝ) + 1 := by
    exact_mod_cast hord
  change radiusSquared z ∈
    Ico (4 + (midpointRemotePhaseOrdinal i : ℝ))
      (5 + (midpointRemotePhaseOrdinal i : ℝ)) at hz
  nlinarith [hz.2]

/-- In the small-noise regime associated with a remote phase, the deterministic
OU centre shift is at most three standardized squared units.  The exact
normalization is the posterior variance at the midpoint time; no asymptotic
replacement is made. -/
theorem standardized_midpoint_shift_le_three_on_small_noise_phase_cell
    {c : ℝ} (hc : 0 < c) (i : ℕ × Bool)
    (hsmall : c < 1 / ((i.1 : ℝ) + 1))
    {z : ℝ × ℝ} (hz : z ∈ midpointRemotePhaseCell i) :
    radiusSquared
        (ouContractedInterpolation Real.pi c (1 / 2 : ℝ) z -
          straightInterpolation Real.pi (1 / 2 : ℝ) z) /
        (2 * ouPosteriorVariance c (1 / 2 : ℝ)) ≤ 3 := by
  have hn1 : 0 < (i.1 : ℝ) + 1 := by positivity
  have hc_phase : c * ((i.1 : ℝ) + 1) < 1 :=
    (lt_div_iff₀ hn1).mp hsmall
  have hc1 : c < 1 := by
    have hn0 : 0 ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
    nlinarith
  rw [standardized_contracted_shift_eq hc hc1 (by norm_num : (1 / 2 : ℝ) ≠ 1)
    Real.pi z]
  have hR : radiusSquared z ≤ 6 + 2 * (i.1 : ℝ) :=
    radiusSquared_le_remote_phase_budget i hz
  have hR0 : 0 ≤ radiusSquared z := by
    unfold radiusSquared
    positivity
  have hnum : 0 ≤ c * radiusSquared z := mul_nonneg hc.le hR0
  have hsqrt0 : 0 ≤ Real.sqrt (1 - c) := Real.sqrt_nonneg _
  have hden : 2 ≤ 2 * (1 + Real.sqrt (1 - c)) ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt (1 - c))]
  have hquot :
      c * radiusSquared z /
        (2 * (1 + Real.sqrt (1 - c)) ^ 2) ≤
        c * radiusSquared z / 2 := by
    exact div_le_div_of_nonneg_left hnum (by norm_num) hden
  have hphase_bound : c * radiusSquared z ≤ 6 := by
    have hupper : c * radiusSquared z ≤ c * (6 + 2 * (i.1 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hR hc.le
    have hn0 : 0 ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
    nlinarith
  linarith

private theorem radiusSquared_add_le_two (u v : ℝ × ℝ) :
    radiusSquared (u + v) ≤ 2 * radiusSquared u + 2 * radiusSquared v := by
  unfold radiusSquared
  dsimp
  nlinarith [sq_nonneg (u.1 - v.1), sq_nonneg (u.2 - v.2)]

private theorem radiusSquared_neg (u : ℝ × ℝ) :
    radiusSquared (-u) = radiusSquared u := by
  unfold radiusSquared
  simp only [Prod.fst_neg, Prod.snd_neg]
  ring

/-- A zero-noise local proximity bound transfers to an actual positive-noise
midpoint kernel bound in the genuinely small phase regime.  The loss `2 R+6`
is explicit: `2R` is the elementary squared-triangle cost and `6` is the
proved standardized centre-shift budget.  This is a pointwise kernel bridge,
not yet an integrated cell estimate or a summable majorant. -/
theorem midpoint_positive_kernel_lower_from_zero_noise_proximity
    {c R : ℝ} (hc : 0 < c) (i : ℕ × Bool)
    (hsmall : c < 1 / ((i.1 : ℝ) + 1))
    {z : ℝ × ℝ} (hz : z ∈ midpointRemotePhaseCell i)
    (hzero :
      radiusSquared
          (straightInterpolation Real.pi (1 / 2 : ℝ) z - midpointFixedTarget) ≤
        2 * ouPosteriorVariance c (1 / 2 : ℝ) * R) :
    nearbyKernelLowerBound c (1 / 2 : ℝ)
        (2 * ouPosteriorVariance c (1 / 2 : ℝ) * (2 * R + 6)) ≤
      posteriorAdditiveKernel c (1 / 2 : ℝ)
        (ouContractedInterpolation Real.pi c (1 / 2 : ℝ) z) midpointFixedTarget := by
  let v := ouPosteriorVariance c (1 / 2 : ℝ)
  have hv : 0 < v := by
    dsimp [v]
    exact ouPosteriorVariance_pos hc (by norm_num)
  have hshift :=
    standardized_midpoint_shift_le_three_on_small_noise_phase_cell
      hc i hsmall hz
  have hshift' :
      radiusSquared
          (ouContractedInterpolation Real.pi c (1 / 2 : ℝ) z -
            straightInterpolation Real.pi (1 / 2 : ℝ) z) ≤ 6 * v := by
    have hmul := (div_le_iff₀ (by positivity : 0 < 2 * v)).mp hshift
    dsimp [v] at hmul ⊢
    nlinarith
  apply nearbyKernelLowerBound_le_posteriorAdditiveKernel hc (by norm_num)
  have hdecomp :
      ouContractedInterpolation Real.pi c (1 / 2 : ℝ) z - midpointFixedTarget =
        (straightInterpolation Real.pi (1 / 2 : ℝ) z - midpointFixedTarget) +
          (ouContractedInterpolation Real.pi c (1 / 2 : ℝ) z -
            straightInterpolation Real.pi (1 / 2 : ℝ) z) := by
    abel
  have hforward :
      radiusSquared
          (ouContractedInterpolation Real.pi c (1 / 2 : ℝ) z - midpointFixedTarget) ≤
        2 * v * (2 * R + 6) := by
    rw [hdecomp]
    calc
      radiusSquared
          ((straightInterpolation Real.pi (1 / 2 : ℝ) z - midpointFixedTarget) +
            (ouContractedInterpolation Real.pi c (1 / 2 : ℝ) z -
              straightInterpolation Real.pi (1 / 2 : ℝ) z)) ≤
          2 * radiusSquared
              (straightInterpolation Real.pi (1 / 2 : ℝ) z - midpointFixedTarget) +
            2 * radiusSquared
              (ouContractedInterpolation Real.pi c (1 / 2 : ℝ) z -
                straightInterpolation Real.pi (1 / 2 : ℝ) z) :=
        radiusSquared_add_le_two _ _
      _ ≤ 2 * v * (2 * R + 6) := by
        dsimp [v] at hzero hshift' ⊢
        nlinarith
  have hreverse :
      radiusSquared
          (midpointFixedTarget - ouContractedInterpolation Real.pi c (1 / 2 : ℝ) z) =
        radiusSquared
          (ouContractedInterpolation Real.pi c (1 / 2 : ℝ) z - midpointFixedTarget) := by
    rw [show midpointFixedTarget - ouContractedInterpolation Real.pi c (1 / 2 : ℝ) z =
      -(ouContractedInterpolation Real.pi c (1 / 2 : ℝ) z - midpointFixedTarget) by abel,
      radiusSquared_neg]
  dsimp [v] at hforward
  rw [hreverse]
  exact hforward

/-- Exact real-valued source-kernel view of the ENNReal posterior kernel at
the midpoint target.  This is the bridge needed before the preceding kernel
bound may be inserted into a source integral. -/
theorem midpointActualSourceKernel_eq_posteriorAdditiveKernel_toReal
    {c : ℝ} (hc : 0 < c) (z : ℝ × ℝ) :
    midpointActualSourceKernel c z =
      (posteriorAdditiveKernel c (1 / 2 : ℝ)
        (ouContractedInterpolation Real.pi c (1 / 2 : ℝ) z) midpointFixedTarget).toReal := by
  unfold midpointActualSourceKernel posteriorAdditiveKernel additiveGaussianKernel
  have hv : 0 < ouPosteriorVariance c (1 / 2 : ℝ) :=
    ouPosteriorVariance_pos (c := c) (t := (1 / 2 : ℝ)) hc (by norm_num)
  rw [ENNReal.toReal_ofReal
    (additiveGaussianKernelReal_nonneg hv
      (ouContractedInterpolation Real.pi c (1 / 2 : ℝ) z) midpointFixedTarget)]
  simp [midpointFixedTarget]

/-- The small-regime kernel bridge in the real normalization used by the
actual midpoint source integrals.  It is intentionally still pointwise: an
integration region and a branch-summable bound are separate M4 obligations. -/
theorem midpointActualSourceKernel_lower_from_zero_noise_proximity
    {c R : ℝ} (hc : 0 < c) (i : ℕ × Bool)
    (hsmall : c < 1 / ((i.1 : ℝ) + 1))
    {z : ℝ × ℝ} (hz : z ∈ midpointRemotePhaseCell i)
    (hzero :
      radiusSquared
          (straightInterpolation Real.pi (1 / 2 : ℝ) z - midpointFixedTarget) ≤
        2 * ouPosteriorVariance c (1 / 2 : ℝ) * R) :
    (nearbyKernelLowerBound c (1 / 2 : ℝ)
      (2 * ouPosteriorVariance c (1 / 2 : ℝ) * (2 * R + 6))).toReal ≤
      midpointActualSourceKernel c z := by
  rw [midpointActualSourceKernel_eq_posteriorAdditiveKernel_toReal hc]
  apply ENNReal.toReal_mono
  · exact posteriorAdditiveKernel_ne_top _ _ _ _
  · exact midpoint_positive_kernel_lower_from_zero_noise_proximity
      hc i hsmall hz hzero

end

end VPSP.RadialTwistMidpointSmallNoisePhaseBudget

#print axioms VPSP.RadialTwistMidpointSmallNoisePhaseBudget.radiusSquared_le_remote_phase_budget
#print axioms
  VPSP.RadialTwistMidpointSmallNoisePhaseBudget.standardized_midpoint_shift_le_three_on_small_noise_phase_cell
#print axioms
  VPSP.RadialTwistMidpointSmallNoisePhaseBudget.midpoint_positive_kernel_lower_from_zero_noise_proximity
#print axioms
  VPSP.RadialTwistMidpointSmallNoisePhaseBudget.midpointActualSourceKernel_lower_from_zero_noise_proximity
