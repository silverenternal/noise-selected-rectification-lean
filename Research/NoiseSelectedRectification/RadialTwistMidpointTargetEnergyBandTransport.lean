import Research.NoiseSelectedRectification.RadialTwistMidpointSmallNoiseCellIntegration
import Research.NoiseSelectedRectification.RadialTwistFixedWindowNormalizedCenteredLimit
import Research.NoiseSelectedRectification.PlanarAdditiveGaussianKernelNormalization

/-!
# Target-band transport bound for the zero-refresh midpoint kernel

The small-noise centre bridge reduces the positive-refresh likelihood on a
literal phase cell to a doubled-variance kernel at the zero-refresh midpoint
map.  On the fixed output-energy band, this file supplies the missing *local*
area-transport estimate.  The map is injective there and its absolute
Jacobian is strictly larger than two, so no phase-dependent chart radius or
height estimate is used.

The first transport theorem is a volume-space estimate.  The final theorems
then make the source-Gaussian comparison explicit through the phase envelope
and the separately formalized planar Gaussian-kernel normalization; no hidden
density comparison is used.
-/

namespace VPSP.RadialTwistMidpointTargetEnergyBandTransport

open Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCoreJacobian
open VPSP.RadialTwistCoreOverlap
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistMidpointTargetCompactGap
open VPSP.RadialTwistMidpointInfiniteRadialFibers
open VPSP.RadialTwistMidpointRegularLocalFamily
open VPSP.RadialTwistMidpointRegularPhasePartition
open VPSP.RadialTwistMidpointRegularPhaseSafeNeighborhood
open VPSP.RadialTwistMidpointSmallNoiseCellIntegration
open VPSP.RadialTwistFixedWindowNormalizedCenteredLimit
open VPSP.PlanarAdditiveGaussianKernelNormalization

noncomputable section

def midpointTargetBandKernel (v : ℝ) (z : ℝ × ℝ) : ℝ :=
  additiveGaussianKernelReal v
    (straightInterpolation Real.pi (1 / 2 : ℝ) z) midpointFixedTarget

def midpointTargetBandJacobianKernel (v : ℝ) (z : ℝ × ℝ) : ℝ :=
  |(straightInterpolationDerivative Real.pi (1 / 2 : ℝ) z).det| •
    midpointTargetBandKernel v z

private theorem additiveGaussianKernelReal_symm
    (v : ℝ) (m target : ℝ × ℝ) :
    additiveGaussianKernelReal v m target =
      additiveGaussianKernelReal v target m := by
  unfold additiveGaussianKernelReal
  rw [show m - target = -(target - m) by abel]
  unfold radiusSquared
  simp only [Prod.fst_neg, Prod.snd_neg]
  ring_nf

private theorem continuous_midpointTargetBandKernel (v : ℝ) :
    Continuous (midpointTargetBandKernel v) := by
  have hkernel : Continuous (fun y : ℝ × ℝ =>
      additiveGaussianKernelReal v y midpointFixedTarget) := by
    unfold additiveGaussianKernelReal radiusSquared midpointFixedTarget
    fun_prop
  exact hkernel.comp (continuous_straightInterpolation Real.pi (1 / 2 : ℝ))

private theorem continuous_midpointTargetBandJacobian :
    Continuous (fun z : ℝ × ℝ =>
      |(straightInterpolationDerivative Real.pi (1 / 2 : ℝ) z).det|) := by
  have heq :
      (fun z : ℝ × ℝ =>
        |(straightInterpolationDerivative Real.pi (1 / 2 : ℝ) z).det|) =
      (fun z : ℝ × ℝ =>
        |1 + (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) *
          (affineJacobianTrace Real.pi z - 2)|) := by
    funext z
    rw [straightInterpolationDerivative_det]
  rw [heq]
  unfold affineJacobianTrace affineProfile radiusSquared
  fun_prop

private theorem continuous_midpointTargetBandJacobianKernel (v : ℝ) :
    Continuous (midpointTargetBandJacobianKernel v) := by
  unfold midpointTargetBandJacobianKernel
  exact continuous_midpointTargetBandJacobian.smul
    (continuous_midpointTargetBandKernel v)

private theorem midpointPhaseCellTargetEnergyBand_subset_closed
    (i : ℕ × Bool) :
    midpointPhaseCellTargetEnergyBand i ⊆ midpointRemoteClosedPhaseCell i := by
  intro z hz
  exact midpointRemotePhaseCell_subset_closed i hz.1

private theorem volume_midpointPhaseCellTargetEnergyBand_ne_top
    (i : ℕ × Bool) :
    (volume : Measure (ℝ × ℝ)) (midpointPhaseCellTargetEnergyBand i) ≠ ⊤ := by
  have hclosed :
      (volume : Measure (ℝ × ℝ)) (midpointRemoteClosedPhaseCell i) ≠ ⊤ :=
    (isCompact_midpointRemoteClosedPhaseCell i).measure_ne_top
  apply ne_top_of_le_ne_top hclosed
  exact measure_mono (midpointPhaseCellTargetEnergyBand_subset_closed i)

private theorem integrableOn_midpointTargetBandKernel
    (v : ℝ) (i : ℕ × Bool) :
    IntegrableOn (midpointTargetBandKernel v)
      (midpointPhaseCellTargetEnergyBand i) volume := by
  exact ContinuousOn.integrableOn_of_subset_isCompact
    (continuous_midpointTargetBandKernel v).continuousOn
    (isCompact_midpointRemoteClosedPhaseCell i)
    (measurableSet_midpointPhaseCellTargetEnergyBand i)
    (midpointPhaseCellTargetEnergyBand_subset_closed i)
    (volume_midpointPhaseCellTargetEnergyBand_ne_top i)

private theorem integrableOn_midpointTargetBandJacobianKernel
    (v : ℝ) (i : ℕ × Bool) :
    IntegrableOn (midpointTargetBandJacobianKernel v)
      (midpointPhaseCellTargetEnergyBand i) volume := by
  exact ContinuousOn.integrableOn_of_subset_isCompact
    (continuous_midpointTargetBandJacobianKernel v).continuousOn
    (isCompact_midpointRemoteClosedPhaseCell i)
    (measurableSet_midpointPhaseCellTargetEnergyBand i)
    (midpointPhaseCellTargetEnergyBand_subset_closed i)
    (volume_midpointPhaseCellTargetEnergyBand_ne_top i)

/-- On one literal phase cell, the target-energy-band source integral of a
zero-refresh Gaussian kernel is at most one half of its image integral.  The
factor is the uniform Jacobian lower bound `|det DF| > 2`; it is independent
of the phase index and of the kernel variance. -/
theorem integral_midpointTargetBandKernel_le_half_image
    {v : ℝ} (hv : 0 < v) (i : ℕ × Bool) :
    ∫ z in midpointPhaseCellTargetEnergyBand i,
      midpointTargetBandKernel v z ∂volume ≤
      (1 / 2 : ℝ) *
        ∫ y in straightInterpolation Real.pi (1 / 2 : ℝ) ''
          midpointPhaseCellTargetEnergyBand i,
          additiveGaussianKernelReal v y midpointFixedTarget ∂volume := by
  let S := midpointPhaseCellTargetEnergyBand i
  let F := straightInterpolation Real.pi (1 / 2 : ℝ)
  let g := fun y : ℝ × ℝ => additiveGaussianKernelReal v y midpointFixedTarget
  let f := midpointTargetBandKernel v
  let q := midpointTargetBandJacobianKernel v
  have hf : IntegrableOn f S volume := integrableOn_midpointTargetBandKernel v i
  have hq : IntegrableOn q S volume :=
    integrableOn_midpointTargetBandJacobianKernel v i
  have hhalfq : IntegrableOn (fun z => (1 / 2 : ℝ) * q z) S volume :=
    hq.const_mul (1 / 2 : ℝ)
  have hpoint : ∀ z ∈ S, f z ≤ (1 / 2 : ℝ) * q z := by
    intro z hz
    have hdet : 2 < |(straightInterpolationDerivative Real.pi (1 / 2 : ℝ) z).det| :=
      two_lt_abs_midpoint_jacobian_of_energy_band
        (by
          have hcell := hz.1
          change radiusSquared z ∈
            Ico (4 + (midpointRemotePhaseOrdinal i : ℝ))
              (5 + (midpointRemotePhaseOrdinal i : ℝ)) at hcell
          have hord : 0 ≤ (midpointRemotePhaseOrdinal i : ℝ) := by positivity
          linarith [hcell.1])
        hz.2.1 hz.2.2
    have hkernel : 0 ≤ f z := by
      dsimp [f, midpointTargetBandKernel]
      unfold additiveGaussianKernelReal
      positivity
    change f z ≤ (1 / 2 : ℝ) *
      (|(straightInterpolationDerivative Real.pi (1 / 2 : ℝ) z).det| * f z)
    nlinarith
  have hmono :
      ∫ z in S, f z ∂volume ≤ ∫ z in S, (1 / 2 : ℝ) * q z ∂volume :=
    setIntegral_mono_on hf hhalfq
      (measurableSet_midpointPhaseCellTargetEnergyBand i) hpoint
  have himage := integral_image_midpointPhaseCellTargetEnergyBand i g
  change ∫ z in S, f z ∂volume ≤ (1 / 2 : ℝ) * ∫ y in F '' S, g y ∂volume
  calc
    ∫ z in S, f z ∂volume ≤ ∫ z in S, (1 / 2 : ℝ) * q z ∂volume := hmono
    _ = (1 / 2 : ℝ) * ∫ z in S, q z ∂volume := by
      rw [integral_const_mul]
    _ = (1 / 2 : ℝ) * ∫ y in F '' S, g y ∂volume := by
      congr 1
      rw [himage]
      change ∫ z in midpointPhaseCellTargetEnergyBand i,
          |(straightInterpolationDerivative Real.pi (1 / 2 : ℝ) z).det| •
            additiveGaussianKernelReal v
              (straightInterpolation Real.pi (1 / 2 : ℝ) z) midpointFixedTarget
            ∂volume =
        ∫ z in midpointPhaseCellTargetEnergyBand i,
          |(straightInterpolationDerivative Real.pi (1 / 2 : ℝ) z).det| •
            additiveGaussianKernelReal v
              (straightInterpolation Real.pi (1 / 2 : ℝ) z) midpointFixedTarget
            ∂volume
      rfl

/-- Doubled-variance specialization used by the small-positive-noise centre
bridge.  This is the exact zero-refresh target-band term that remains after
the bridge; no `c⁻¹` kernel-height bound has been substituted. -/
theorem integral_doubledVariance_zeroRefreshKernel_targetBand_le_half_image
    {c : ℝ} (hc : 0 < c) (i : ℕ × Bool) :
    ∫ z in midpointPhaseCellTargetEnergyBand i,
      additiveGaussianKernelReal
        (2 * ouPosteriorVariance c (1 / 2 : ℝ))
        (straightInterpolation Real.pi (1 / 2 : ℝ) z) midpointFixedTarget
        ∂volume ≤
      (1 / 2 : ℝ) *
        ∫ y in straightInterpolation Real.pi (1 / 2 : ℝ) ''
          midpointPhaseCellTargetEnergyBand i,
          additiveGaussianKernelReal
            (2 * ouPosteriorVariance c (1 / 2 : ℝ)) y midpointFixedTarget
            ∂volume := by
  have hv : 0 < 2 * ouPosteriorVariance c (1 / 2 : ℝ) := by
    exact mul_pos (by norm_num) (ouPosteriorVariance_pos hc (by norm_num))
  simpa [midpointTargetBandKernel] using
    integral_midpointTargetBandKernel_le_half_image hv i

private def midpointSourceGaussianDensityReal (z : ℝ × ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.exp (-(radiusSquared z) / 2)

private theorem standardGaussianDensity_toReal_eq_midpointSourceGaussianDensityReal
    (z : ℝ × ℝ) :
    (standardGaussianDensity z).toReal = midpointSourceGaussianDensityReal z := by
  unfold standardGaussianDensity midpointSourceGaussianDensityReal
  rw [ENNReal.toReal_ofReal]
  positivity

private theorem continuous_midpointSourceGaussianDensityReal :
    Continuous midpointSourceGaussianDensityReal := by
  unfold midpointSourceGaussianDensityReal radiusSquared
  fun_prop

private theorem midpointSourceGaussianDensityReal_le_phaseEnvelope
    (i : ℕ × Bool) {z : ℝ × ℝ} (hz : z ∈ midpointRemotePhaseCell i) :
    midpointSourceGaussianDensityReal z ≤
      (2 * Real.pi)⁻¹ *
        Real.exp (-(4 + (midpointRemotePhaseOrdinal i : ℝ)) / 2) := by
  unfold midpointSourceGaussianDensityReal
  apply mul_le_mul_of_nonneg_left
  · apply Real.exp_le_exp.mpr
    have hR : 4 + (midpointRemotePhaseOrdinal i : ℝ) ≤ radiusSquared z := hz.1
    nlinarith
  · positivity

private def midpointTargetBandGaussianWeightedKernel (v : ℝ) (z : ℝ × ℝ) : ℝ :=
  midpointSourceGaussianDensityReal z * midpointTargetBandKernel v z

private theorem integrableOn_midpointTargetBandGaussianWeightedKernel
    (v : ℝ) (i : ℕ × Bool) :
    IntegrableOn (midpointTargetBandGaussianWeightedKernel v)
      (midpointPhaseCellTargetEnergyBand i) volume := by
  have hcont : Continuous (midpointTargetBandGaussianWeightedKernel v) :=
    continuous_midpointSourceGaussianDensityReal.mul
      (continuous_midpointTargetBandKernel v)
  exact ContinuousOn.integrableOn_of_subset_isCompact hcont.continuousOn
    (isCompact_midpointRemoteClosedPhaseCell i)
    (measurableSet_midpointPhaseCellTargetEnergyBand i)
    (midpointPhaseCellTargetEnergyBand_subset_closed i)
    (volume_midpointPhaseCellTargetEnergyBand_ne_top i)

/-- The source-Gaussian version of the target-band transport bound.  The
explicit phase envelope is obtained from the actual source density, while the
factor `1/2` is the target-band Jacobian transport bound.  It still leaves the
image-kernel integral visible, so no unproved global Gaussian normalization or
positive-noise change of variables is hidden in the statement. -/
theorem integral_doubledVariance_zeroRefreshKernel_targetBand_gaussian_le_envelope_image
    {c : ℝ} (hc : 0 < c) (i : ℕ × Bool) :
    ∫ z in midpointPhaseCellTargetEnergyBand i,
      additiveGaussianKernelReal
        (2 * ouPosteriorVariance c (1 / 2 : ℝ))
        (straightInterpolation Real.pi (1 / 2 : ℝ) z) midpointFixedTarget
        ∂standardGaussianMeasure ≤
      ((2 * Real.pi)⁻¹ *
        Real.exp (-(4 + (midpointRemotePhaseOrdinal i : ℝ)) / 2)) *
        ((1 / 2 : ℝ) *
          ∫ y in straightInterpolation Real.pi (1 / 2 : ℝ) ''
            midpointPhaseCellTargetEnergyBand i,
            additiveGaussianKernelReal
              (2 * ouPosteriorVariance c (1 / 2 : ℝ)) y midpointFixedTarget
              ∂volume) := by
  let v := 2 * ouPosteriorVariance c (1 / 2 : ℝ)
  let S := midpointPhaseCellTargetEnergyBand i
  let f := midpointTargetBandKernel v
  let fw := midpointTargetBandGaussianWeightedKernel v
  let D := (2 * Real.pi)⁻¹ *
    Real.exp (-(4 + (midpointRemotePhaseOrdinal i : ℝ)) / 2)
  have hv : 0 < v := by
    dsimp [v]
    exact mul_pos (by norm_num) (ouPosteriorVariance_pos hc (by norm_num))
  have hf : IntegrableOn f S volume := integrableOn_midpointTargetBandKernel v i
  have hfw : IntegrableOn fw S volume :=
    integrableOn_midpointTargetBandGaussianWeightedKernel v i
  have hDf : IntegrableOn (fun z => D * f z) S volume := hf.const_mul D
  have hmeasure :
      ∫ z in S, f z ∂standardGaussianMeasure =
        ∫ z in S, (standardGaussianDensity z).toReal • f z ∂volume := by
    rw [show standardGaussianMeasure = volume.withDensity standardGaussianDensity by rfl]
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
      standardGaussianDensity_measurable
      (Filter.Eventually.of_forall fun z => by
        unfold standardGaussianDensity
        exact ENNReal.ofReal_lt_top)
      f (measurableSet_midpointPhaseCellTargetEnergyBand i)]
  have hweight_eq :
      ∫ z in S, (standardGaussianDensity z).toReal • f z ∂volume =
        ∫ z in S, fw z ∂volume := by
    apply integral_congr_ae
    filter_upwards with z
    rw [standardGaussianDensity_toReal_eq_midpointSourceGaussianDensityReal]
    simp only [smul_eq_mul]
    rfl
  have hpoint : ∀ z ∈ S, fw z ≤ D * f z := by
    intro z hz
    have hdens : midpointSourceGaussianDensityReal z ≤ D := by
      dsimp [D]
      exact midpointSourceGaussianDensityReal_le_phaseEnvelope i hz.1
    have hkernel : 0 ≤ f z := by
      dsimp [f, midpointTargetBandKernel]
      unfold additiveGaussianKernelReal
      positivity
    dsimp [fw, midpointTargetBandGaussianWeightedKernel]
    exact mul_le_mul_of_nonneg_right hdens hkernel
  have hdensity_mono :
      ∫ z in S, fw z ∂volume ≤ ∫ z in S, D * f z ∂volume :=
    setIntegral_mono_on hfw hDf
      (measurableSet_midpointPhaseCellTargetEnergyBand i) hpoint
  have htransport := integral_midpointTargetBandKernel_le_half_image hv i
  change ∫ z in S, f z ∂standardGaussianMeasure ≤
    D * ((1 / 2 : ℝ) *
      ∫ y in straightInterpolation Real.pi (1 / 2 : ℝ) '' S,
        additiveGaussianKernelReal v y midpointFixedTarget ∂volume)
  calc
    ∫ z in S, f z ∂standardGaussianMeasure =
        ∫ z in S, fw z ∂volume := hmeasure.trans hweight_eq
    _ ≤ ∫ z in S, D * f z ∂volume := hdensity_mono
    _ = D * ∫ z in S, f z ∂volume := by rw [integral_const_mul]
    _ ≤ D * ((1 / 2 : ℝ) *
        ∫ y in straightInterpolation Real.pi (1 / 2 : ℝ) '' S,
          additiveGaussianKernelReal v y midpointFixedTarget ∂volume) := by
      exact mul_le_mul_of_nonneg_left htransport (by dsimp [D]; positivity)

/-- Global planar normalization closes the remaining image factor in the
target-band transport estimate.  The phase decay comes only from the actual
source Gaussian density, and the factor one half remains the certified
Jacobian gain. -/
theorem integral_doubledVariance_zeroRefreshKernel_targetBand_gaussian_le_phaseMajorant
    {c : ℝ} (hc : 0 < c) (i : ℕ × Bool) :
    ∫ z in midpointPhaseCellTargetEnergyBand i,
      additiveGaussianKernelReal
        (2 * ouPosteriorVariance c (1 / 2 : ℝ))
        (straightInterpolation Real.pi (1 / 2 : ℝ) z) midpointFixedTarget
        ∂standardGaussianMeasure ≤
      ((2 * Real.pi)⁻¹ *
        Real.exp (-(4 + (midpointRemotePhaseOrdinal i : ℝ)) / 2)) * (1 / 2 : ℝ) := by
  let v := 2 * ouPosteriorVariance c (1 / 2 : ℝ)
  let S := midpointPhaseCellTargetEnergyBand i
  let D := (2 * Real.pi)⁻¹ *
    Real.exp (-(4 + (midpointRemotePhaseOrdinal i : ℝ)) / 2)
  have hv : 0 < v := by
    dsimp [v]
    exact mul_pos (by norm_num) (ouPosteriorVariance_pos hc (by norm_num))
  have htransport :=
    integral_doubledVariance_zeroRefreshKernel_targetBand_gaussian_le_envelope_image hc i
  have himage :
      ∫ y in straightInterpolation Real.pi (1 / 2 : ℝ) '' S,
        additiveGaussianKernelReal v y midpointFixedTarget ∂volume ≤ 1 :=
    by
      simpa only [additiveGaussianKernelReal_symm] using
        (setIntegral_additiveGaussianKernelReal_le_one hv midpointFixedTarget
          (straightInterpolation Real.pi (1 / 2 : ℝ) '' S))
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  change ∫ z in S, midpointTargetBandKernel v z ∂standardGaussianMeasure ≤
    D * (1 / 2 : ℝ)
  calc
    ∫ z in S, midpointTargetBandKernel v z ∂standardGaussianMeasure ≤
        D * ((1 / 2 : ℝ) *
          ∫ y in straightInterpolation Real.pi (1 / 2 : ℝ) '' S,
            additiveGaussianKernelReal v y midpointFixedTarget ∂volume) := by
      simpa [S, v, D, midpointTargetBandKernel] using htransport
    _ ≤ D * ((1 / 2 : ℝ) * 1) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left himage (by norm_num)) hD
    _ = D * (1 / 2 : ℝ) := by ring

private theorem integrable_doubledVariance_midpointTargetBandKernel_standardGaussian
    {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : ℝ × ℝ =>
      additiveGaussianKernelReal
        (2 * ouPosteriorVariance c (1 / 2 : ℝ))
        (straightInterpolation Real.pi (1 / 2 : ℝ) z) midpointFixedTarget)
      standardGaussianMeasure := by
  let v := 2 * ouPosteriorVariance c (1 / 2 : ℝ)
  let C := (2 * Real.pi * v)⁻¹
  have hv : 0 < v := by
    dsimp [v]
    exact mul_pos (by norm_num) (ouPosteriorVariance_pos hc (by norm_num))
  have hmeas : AEStronglyMeasurable (midpointTargetBandKernel v)
      standardGaussianMeasure :=
    (continuous_midpointTargetBandKernel v).aestronglyMeasurable
  have hbound : ∀ z : ℝ × ℝ, ‖midpointTargetBandKernel v z‖ ≤ C := by
    intro z
    have hnonneg : 0 ≤ midpointTargetBandKernel v z := by
      unfold midpointTargetBandKernel
      unfold additiveGaussianKernelReal
      exact mul_nonneg (inv_pos.mpr (by positivity)).le (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    dsimp [C]
    unfold midpointTargetBandKernel additiveGaussianKernelReal
    have hrad : 0 ≤ radiusSquared
        (midpointFixedTarget - straightInterpolation Real.pi (1 / 2 : ℝ) z) := by
      unfold radiusSquared
      positivity
    have hden : 0 < 2 * v := by positivity
    calc
      (2 * Real.pi * v)⁻¹ *
          Real.exp (-radiusSquared
            (midpointFixedTarget - straightInterpolation Real.pi (1 / 2 : ℝ) z) /
              (2 * v)) ≤ (2 * Real.pi * v)⁻¹ * 1 := by
        apply mul_le_mul_of_nonneg_left
        · rw [Real.exp_le_one_iff]
          simpa only [neg_div] using neg_nonpos.mpr (div_nonneg hrad hden.le)
        · exact (inv_pos.mpr (by positivity)).le
      _ = (2 * Real.pi * v)⁻¹ := by ring
  exact (integrable_const C).mono' hmeas
    (ae_of_all _ fun z => hbound z)

/-- The proven small-phase Gaussian centre bridge and the normalized
target-band transport yield an actual positive-noise source-integral
majorant.  Its phase profile is independent of `c`; no kernel-height shortcut
is used. -/
theorem midpointActualSourceKernel_targetBand_le_smallNoise_phaseMajorant
    {c : ℝ} (hc : 0 < c) (i : ℕ × Bool)
    (hsmall : c < 1 / ((i.1 : ℝ) + 1)) :
    ∫ z in midpointPhaseCellTargetEnergyBand i,
      midpointActualSourceKernel c z ∂standardGaussianMeasure ≤
      Real.exp 3 * ((2 * Real.pi)⁻¹ *
        Real.exp (-(4 + (midpointRemotePhaseOrdinal i : ℝ)) / 2)) := by
  let v := 2 * ouPosteriorVariance c (1 / 2 : ℝ)
  let S := midpointPhaseCellTargetEnergyBand i
  let D := (2 * Real.pi)⁻¹ *
    Real.exp (-(4 + (midpointRemotePhaseOrdinal i : ℝ)) / 2)
  have hactual := integrable_midpointActualSourceKernel hc
  have hzero := integrable_doubledVariance_midpointTargetBandKernel_standardGaussian hc
  have hright : Integrable (fun z : ℝ × ℝ =>
      2 * Real.exp 3 * midpointTargetBandKernel v z) standardGaussianMeasure :=
    hzero.const_mul _
  have hmono :
      ∫ z in S, midpointActualSourceKernel c z ∂standardGaussianMeasure ≤
        ∫ z in S, 2 * Real.exp 3 * midpointTargetBandKernel v z
          ∂standardGaussianMeasure := by
    apply setIntegral_mono_on hactual.integrableOn hright.integrableOn
      (measurableSet_midpointPhaseCellTargetEnergyBand i)
    intro z hz
    exact midpointActualSourceKernel_le_smallNoise_zeroRefreshBridge
      hc i hsmall hz.1
  have hband :=
    integral_doubledVariance_zeroRefreshKernel_targetBand_gaussian_le_phaseMajorant hc i
  have hband' :
      ∫ z in S, midpointTargetBandKernel v z ∂standardGaussianMeasure ≤
        D * (1 / 2 : ℝ) := by
    simpa [S, v, D, midpointTargetBandKernel] using hband
  have hfactor : 0 ≤ 2 * Real.exp 3 := by positivity
  change ∫ z in S, midpointActualSourceKernel c z ∂standardGaussianMeasure ≤
    Real.exp 3 * D
  calc
    ∫ z in S, midpointActualSourceKernel c z ∂standardGaussianMeasure ≤
        ∫ z in S, 2 * Real.exp 3 * midpointTargetBandKernel v z
          ∂standardGaussianMeasure := hmono
    _ = (2 * Real.exp 3) *
        ∫ z in S, midpointTargetBandKernel v z ∂standardGaussianMeasure := by
      rw [integral_const_mul]
    _ ≤ (2 * Real.exp 3) * (D * (1 / 2 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hband' hfactor
    _ = Real.exp 3 * D := by ring

/-- The target-band phase profile is dominated by the existing remote-branch
Gaussian weight.  This uses only the literal ordinal inequality
`2 n ≤ ordinal(i)` and the harmless planar normalization factor. -/
theorem midpointTargetBand_phaseEnvelope_le_branchWeightMajorant
    (i : ℕ × Bool) :
    (2 * Real.pi)⁻¹ *
        Real.exp (-(4 + (midpointRemotePhaseOrdinal i : ℝ)) / 2) ≤
      midpointRemoteBranchWeightMajorant i := by
  have hord : (2 * i.1 : ℕ) ≤ midpointRemotePhaseOrdinal i := by
    unfold midpointRemotePhaseOrdinal
    split <;> omega
  have hordReal : 2 * (i.1 : ℝ) ≤ (midpointRemotePhaseOrdinal i : ℝ) := by
    exact_mod_cast hord
  have hkernel :
      Real.exp (-(4 + (midpointRemotePhaseOrdinal i : ℝ)) / 2) ≤
        Real.exp (-2) * Real.exp (-1) ^ i.1 := by
    calc
      Real.exp (-(4 + (midpointRemotePhaseOrdinal i : ℝ)) / 2) ≤
          Real.exp (-(4 + 2 * (i.1 : ℝ)) / 2) := by
        rw [Real.exp_le_exp]
        linarith
      _ = Real.exp (-2) * Real.exp (-1) ^ i.1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
  have hden : 0 < 2 * Real.pi := by positivity
  have hfactor : (2 * Real.pi)⁻¹ ≤ 1 := by
    apply (inv_le_one₀ hden).2
    linarith [Real.pi_gt_three]
  have hweight0 : 0 ≤ midpointRemoteBranchWeightMajorant i := by
    unfold midpointRemoteBranchWeightMajorant
    positivity
  calc
    (2 * Real.pi)⁻¹ *
        Real.exp (-(4 + (midpointRemotePhaseOrdinal i : ℝ)) / 2) ≤
        1 * (Real.exp (-2) * Real.exp (-1) ^ i.1) :=
      mul_le_mul hfactor hkernel (Real.exp_nonneg _) (by norm_num)
    _ = midpointRemoteBranchWeightMajorant i := by
      unfold midpointRemoteBranchWeightMajorant
      ring

theorem midpointActualSourceKernel_targetBand_le_smallNoise_weightMajorant
    {c : ℝ} (hc : 0 < c) (i : ℕ × Bool)
    (hsmall : c < 1 / ((i.1 : ℝ) + 1)) :
    ∫ z in midpointPhaseCellTargetEnergyBand i,
      midpointActualSourceKernel c z ∂standardGaussianMeasure ≤
      Real.exp 3 * midpointRemoteBranchWeightMajorant i := by
  have hphase := midpointActualSourceKernel_targetBand_le_smallNoise_phaseMajorant
    hc i hsmall
  have hweight := midpointTargetBand_phaseEnvelope_le_branchWeightMajorant i
  exact hphase.trans (mul_le_mul_of_nonneg_left hweight (Real.exp_pos _).le)

end

end VPSP.RadialTwistMidpointTargetEnergyBandTransport

#print axioms
  VPSP.RadialTwistMidpointTargetEnergyBandTransport.integral_midpointTargetBandKernel_le_half_image
#print axioms
  VPSP.RadialTwistMidpointTargetEnergyBandTransport.integral_doubledVariance_zeroRefreshKernel_targetBand_le_half_image
#print axioms
  VPSP.RadialTwistMidpointTargetEnergyBandTransport.integral_doubledVariance_zeroRefreshKernel_targetBand_gaussian_le_envelope_image
#print axioms
  VPSP.RadialTwistMidpointTargetEnergyBandTransport.midpointActualSourceKernel_targetBand_le_smallNoise_weightMajorant
