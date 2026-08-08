import Research.NoiseSelectedRectification.RadialTwistCoreAnnulusNumerator
import Research.NoiseSelectedRectification.TerminalTwoScaleSchedule
import Research.NoiseSelectedRectification.VariableGaussianAnnulusSchedule

/-!
# Terminal schedule for the radial core annulus

This module composes the explicit radius `R(epsilon)=epsilon^(-1/2)` with the
fixed-parameter core-annulus estimate.  It proves the physical chart is
eventually safe and controls the varying Gaussian exponent by one fixed
positive exponent.  The final theorem closes the normalized core-annulus
remainder at the contracted centre; it does not promote the result to a moving
rectification characteristic.
-/

namespace VPSP.RadialTwistCoreAnnulusSchedule

open Set Filter Topology
open VPSP.GaussianRadialTwist
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedInjectivity
open VPSP.RadialTwistCorePosteriorGate
open VPSP.RadialTwistCoreInteriorMargin
open VPSP.TranslatedDilatedGaussianMass
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistLocalCorePosterior
open VPSP.RadialTwistLocalCoreNumerator
open VPSP.GaussianFirstMomentAnnulus
open VPSP.RadialTwistCoreAnnulusNumerator
open VPSP.TerminalTwoScaleSchedule
open VPSP.VariableGaussianAnnulusSchedule

noncomputable section

/-- A positive fixed exponent below the terminal contracted-core exponent. -/
def terminalCoreAnnulusExponentLower (α c : ℝ) : ℝ :=
  (1 - 18 * α) ^ 2 / (16 * c)

/-- The two-scale chart is eventually contained in every strict core-interior
safety radius. -/
theorem eventually_terminalTwoScaleRadius_safe
    {x0 : ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      (1 - (1 - ε)) * terminalTwoScaleRadius ε ≤
        safeScaledRadius x0 δ := by
  have h := eventually_gap_mul_radius_lt
    (safeScaledRadius_pos (x0 := x0) hδ)
  filter_upwards [h] with ε hε
  simpa using hε.le

/-- A fixed inner denominator box is eventually safe as a consequence of the
larger two-scale chart being safe. -/
theorem eventually_fixedRadius_safe
    {x0 : ℝ × ℝ} {δ r0 : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      (1 - (1 - ε)) * r0 ≤ safeScaledRadius x0 δ := by
  have hsafe := eventually_terminalTwoScaleRadius_safe (x0 := x0) hδ
  have hlarge := terminalTwoScaleRadius_tendsto_atTop.eventually
    (eventually_ge_atTop r0)
  filter_upwards [self_mem_nhdsWithin, hsafe, hlarge] with ε hε hs hR
  have hε0 : 0 ≤ ε := hε.le
  calc
    (1 - (1 - ε)) * r0 = ε * r0 := by ring
    _ ≤ ε * terminalTwoScaleRadius ε :=
      mul_le_mul_of_nonneg_left hR hε0
    _ = (1 - (1 - ε)) * terminalTwoScaleRadius ε := by ring
    _ ≤ safeScaledRadius x0 δ := hs

/-- Near the endpoint, the varying contracted-core exponent is uniformly
bounded below by a fixed positive exponent. -/
theorem terminalCoreAnnulusExponentLower_le
    {α c ε : ℝ} (hc : 0 < c) (hα : 18 * α < 1)
    (hε0 : 0 ≤ ε) (hεhalf : ε ≤ 1 / 2) :
    terminalCoreAnnulusExponentLower α c ≤
      coreAnnulusExponent α c (1 - ε) := by
  have hs : 0 ≤ ouRetainedScale c := by
    unfold ouRetainedScale
    positivity
  have hd : 0 < 1 - 18 * α := by linarith
  have hL : (1 - 18 * α) / 2 ≤
      coreContractedLowerFactor α c (1 - ε) := by
    unfold coreContractedLowerFactor
    nlinarith
  have hL0 : 0 ≤ coreContractedLowerFactor α c (1 - ε) :=
    (div_pos hd (by norm_num)).le.trans hL
  have hsq : ((1 - 18 * α) / 2) ^ 2 ≤
      coreContractedLowerFactor α c (1 - ε) ^ 2 := by
    nlinarith
  unfold terminalCoreAnnulusExponentLower coreAnnulusExponent
  have hc4 : 0 < 4 * c := mul_pos (by norm_num) hc
  have hid : (1 - 18 * α) ^ 2 / (16 * c) =
      ((1 - 18 * α) / 2) ^ 2 / (4 * c) := by
    field_simp [ne_of_gt hc]
    ring
  rw [hid]
  exact (div_le_div_iff_of_pos_right hc4).2 hsq

theorem terminalCoreAnnulusExponentLower_pos
    {α c : ℝ} (hc : 0 < c) (hα : 18 * α < 1) :
    0 < terminalCoreAnnulusExponentLower α c := by
  unfold terminalCoreAnnulusExponentLower
  positivity

/-- The actual varying-exponent annulus tail vanishes along the two-scale
schedule. -/
theorem coreAnnulusTail_twoScale_tendsto_zero
    {κ α c : ℝ} {x0 : ℝ × ℝ}
    (hc : 0 < c) (hα0 : 0 ≤ α) (hα : 18 * α < 1) :
    Tendsto
      (fun ε : ℝ =>
        planarGaussianFirstMomentTail
          (coreAnnulusExponent α c (1 - ε))
          (coreAnnulusSlope α) (coreAnnulusOffset κ c x0)
          (terminalTwoScaleRadius ε))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) := by
  let a0 := terminalCoreAnnulusExponentLower α c
  let A := coreAnnulusSlope α
  let B := coreAnnulusOffset κ c x0
  have ha0 : 0 < a0 := terminalCoreAnnulusExponentLower_pos hc hα
  have hA : 0 ≤ A := by
    unfold A coreAnnulusSlope
    linarith
  have hB : 0 ≤ B := by
    unfold B coreAnnulusOffset
    exact norm_nonneg _
  have hεhalf : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ε ≤ 1 / 2 :=
    (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num)).filter_mono
      inf_le_left
  apply variableExponentTail_twoScale_tendsto_zero ha0 hA hB
  filter_upwards [self_mem_nhdsWithin, hεhalf] with ε hε hεhalf
  exact terminalCoreAnnulusExponentLower_le hc hα hε.le hεhalf

theorem localKernelMassScale_toReal
    {α c t r0 : ℝ} (hc : 0 < c) :
    (localKernelMassScale α c t r0).toReal =
      localKernelMassScaleReal α c t r0 := by
  unfold localKernelMassScale localKernelMassScaleReal
  rw [ENNReal.toReal_ofReal]
  exact mul_nonneg
    (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hc)).le
    (Real.exp_pos _).le

/-- The independent fixed-radius denominator factor has a finite positive
inverse limit along the terminal schedule. -/
theorem denominatorLowerInverse_twoScale_tendsto
    {α c B0 r0 : ℝ} (hc : 0 < c) (hr0 : 0 < r0) :
    Tendsto
      (fun ε : ℝ =>
        ((localMassLowerConstant B0 r0 *
          localKernelMassScale α c (1 - ε) r0).toReal)⁻¹)
      (nhdsWithin (0 : ℝ) (Ioi 0))
      (𝓝 (((localMassLowerConstant B0 r0).toReal *
        terminalLocalKernelMassScaleReal α c r0)⁻¹)) := by
  have ht : Tendsto (fun ε : ℝ => 1 - ε)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 1) := by
    have hfull : Tendsto (fun ε : ℝ => 1 - ε) (𝓝 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub tendsto_id :
        Tendsto (fun ε : ℝ => 1 - ε) (𝓝 0) (𝓝 (1 - 0)))
    exact hfull.mono_left inf_le_left
  have hk := (localKernelMassScaleReal_tendsto_terminal
    (α := α) (c := c) (R := r0) (ne_of_gt hc)).comp ht
  have hm : Tendsto
      (fun ε : ℝ => (localMassLowerConstant B0 r0).toReal *
        localKernelMassScaleReal α c (1 - ε) r0)
      (nhdsWithin (0 : ℝ) (Ioi 0))
      (𝓝 ((localMassLowerConstant B0 r0).toReal *
        terminalLocalKernelMassScaleReal α c r0)) :=
    tendsto_const_nhds.mul hk
  have hmass : 0 < (localMassLowerConstant B0 r0).toReal := by
    apply ENNReal.toReal_pos
    · exact (localMassLowerConstant_pos (B0 := B0) hr0).ne'
    · unfold localMassLowerConstant unitScaleGaussianDensityLower
      repeat' apply ENNReal.mul_ne_top
      all_goals exact ENNReal.ofReal_ne_top
  have hterminal : 0 <
      (localMassLowerConstant B0 r0).toReal *
        terminalLocalKernelMassScaleReal α c r0 :=
    mul_pos hmass (terminalLocalKernelMassScaleReal_pos hc)
  have hinv := hm.inv₀ hterminal.ne'
  simpa only [ENNReal.toReal_mul, localKernelMassScale_toReal hc] using hinv

/-- The actual nonlocal-core contribution, divided by the actual core
posterior denominator, vanishes along the explicit two-scale schedule at the
contracted centre.  This is a fixed-centre theorem, not an advected
characteristic theorem. -/
theorem normalized_nonlocalCoreRemainder_twoScale_tendsto_zero
    {κ α c δ r0 B0 : ℝ} {x0 : ℝ × ℝ}
    (hκ : κ ≠ 0) (hκsmall : 4 * |κ| ≤ α)
    (hc : 0 < c) (hc1 : c ≤ 1) (hα : 18 * α < 1)
    (hδ : 0 < δ)
    (hmargin : radiusSquared x0 ≤ coreThreshold κ α - δ)
    (hr0 : 0 < r0) (hx0B : radiusSquared x0 ≤ B0) :
    Tendsto
      (fun ε : ℝ =>
        (corePosteriorDenominator κ α c (1 - ε)
          (ouContractedInterpolation κ c (1 - ε) x0)).toReal⁻¹ •
          nonlocalCoreNumeratorRemainder κ α c (1 - ε) x0
            (terminalTwoScaleRadius ε))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) := by
  let K : ℝ := (2 * Real.pi)⁻¹ * (2 * Real.pi * c)⁻¹
  let tail : ℝ → ℝ := fun ε =>
    planarGaussianFirstMomentTail
      (coreAnnulusExponent α c (1 - ε))
      (coreAnnulusSlope α) (coreAnnulusOffset κ c x0)
      (terminalTwoScaleRadius ε)
  let dinv : ℝ → ℝ := fun ε =>
    ((localMassLowerConstant B0 r0 *
      localKernelMassScale α c (1 - ε) r0).toReal)⁻¹
  have hα0 : 0 ≤ α :=
    (mul_nonneg (by norm_num) (abs_nonneg κ)).trans hκsmall
  have htail : Tendsto tail
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) := by
    exact coreAnnulusTail_twoScale_tendsto_zero hc hα0 hα
  have hdinv : Tendsto dinv
      (nhdsWithin (0 : ℝ) (Ioi 0))
      (𝓝 (((localMassLowerConstant B0 r0).toReal *
        terminalLocalKernelMassScaleReal α c r0)⁻¹)) := by
    exact denominatorLowerInverse_twoScale_tendsto hc hr0
  have hbound_tendsto : Tendsto (fun ε => dinv ε * (K * tail ε))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) := by
    simpa using hdinv.mul (tendsto_const_nhds.mul htail)
  have hsafeR := eventually_terminalTwoScaleRadius_safe (x0 := x0) hδ
  have hsafe0 := eventually_fixedRadius_safe (x0 := x0) (r0 := r0) hδ
  have hεhalf : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ε ≤ 1 / 2 :=
    (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num)).filter_mono
      inf_le_left
  have hnorm : Tendsto
      (fun ε : ℝ =>
        ‖(corePosteriorDenominator κ α c (1 - ε)
          (ouContractedInterpolation κ c (1 - ε) x0)).toReal⁻¹ •
          nonlocalCoreNumeratorRemainder κ α c (1 - ε) x0
            (terminalTwoScaleRadius ε)‖)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) := by
    apply squeeze_zero'
    · filter_upwards with ε
      exact norm_nonneg _
    · filter_upwards [self_mem_nhdsWithin, hεhalf, hsafeR, hsafe0]
        with ε hε hhalf hsR hs0
      have ht0 : 0 ≤ 1 - ε := by linarith
      have ht1 : 1 - ε < 1 := sub_lt_self 1 hε
      have hR0 : 0 ≤ terminalTwoScaleRadius ε :=
        (terminalTwoScaleRadius_pos hε).le
      have hs : 0 ≤ ouRetainedScale c := by
        unfold ouRetainedScale
        positivity
      have hlower : 0 < coreContractedLowerFactor α c (1 - ε) := by
        unfold coreContractedLowerFactor
        nlinarith
      simpa [dinv, K, tail] using
        norm_normalized_nonlocalCoreRemainder_le_firstMomentTail
          hκ hκsmall hc hc1 ht0 ht1 hlower hδ hmargin hr0 hs0 hR0 hsR hx0B
    · simpa [dinv, K, tail, ENNReal.toReal_mul] using hbound_tendsto
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using hnorm

end

end VPSP.RadialTwistCoreAnnulusSchedule

#print axioms VPSP.RadialTwistCoreAnnulusSchedule.eventually_terminalTwoScaleRadius_safe
#print axioms VPSP.RadialTwistCoreAnnulusSchedule.terminalCoreAnnulusExponentLower_le
#print axioms VPSP.RadialTwistCoreAnnulusSchedule.coreAnnulusTail_twoScale_tendsto_zero
#print axioms VPSP.RadialTwistCoreAnnulusSchedule.denominatorLowerInverse_twoScale_tendsto
#print axioms VPSP.RadialTwistCoreAnnulusSchedule.normalized_nonlocalCoreRemainder_twoScale_tendsto_zero
