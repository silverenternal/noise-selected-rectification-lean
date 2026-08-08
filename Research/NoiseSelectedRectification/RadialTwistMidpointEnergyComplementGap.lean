import Research.NoiseSelectedRectification.RadialTwistMidpointSmallNoiseCellIntegration

/-!
# Uniform zero-refresh midpoint target gap outside the energy band

The small-phase Gaussian bridge leaves a doubled-variance zero-refresh kernel.
To control its complement, one needs a gap that is independent of the remote
phase index.  This module proves that the zero-refresh midpoint output cannot
approach the target `(1,0)` while its squared output energy lies outside the
fixed band `[1/2, 3/2]`.

This is a geometric complement lemma only.  It does not estimate the resulting
Gaussian integral or assert a countable Tannery majorant.
-/

namespace VPSP.RadialTwistMidpointEnergyComplementGap

open Set
open MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCoreJacobian
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistMidpointTargetCompactGap
open VPSP.RadialTwistCoreOverlap
open VPSP.RadialTwistMidpointInfiniteRadialFibers
open VPSP.RadialTwistMidpointRegularLocalFamily
open VPSP.RadialTwistMidpointRegularPhasePartition
open VPSP.RadialTwistMidpointRegularPhaseSafeNeighborhood
open VPSP.RadialTwistMidpointSmallNoiseCellIntegration

noncomputable section

/-- The zero-refresh midpoint map has a phase-independent target gap outside
the output-energy band used by the regular-cell area formula.  The deliberately
conservative constant `1/64` avoids any unproved square-root optimization. -/
theorem midpoint_target_gap_of_energy_outside_band
    (z : ℝ × ℝ)
    (hout : midpointRadialEnergy (radiusSquared z) ∉ Icc (1 / 2 : ℝ) (3 / 2 : ℝ)) :
    1 / 64 ≤
      radiusSquared
        (straightInterpolation Real.pi (1 / 2 : ℝ) z - midpointFixedTarget) := by
  let w : ℝ × ℝ := straightInterpolation Real.pi (1 / 2 : ℝ) z
  have henergy : radiusSquared w = midpointRadialEnergy (radiusSquared z) := by
    dsimp [w]
    rw [straightInterpolation_half_eq_midpointInterpolation,
      radiusSquared_midpointInterpolation_pi]
  have hE0 : 0 ≤ midpointRadialEnergy (radiusSquared z) := by
    unfold midpointRadialEnergy
    exact mul_nonneg (by unfold radiusSquared; positivity) (sq_nonneg _)
  by_contra hgap
  have hgap' : radiusSquared (w - midpointFixedTarget) < 1 / 64 :=
    by simpa [w] using lt_of_not_ge hgap
  have hxlow : 7 / 8 < w.1 := by
    unfold radiusSquared midpointFixedTarget at hgap'
    dsimp at hgap'
    nlinarith [sq_nonneg w.2, sq_nonneg (w.1 - 1)]
  have hxhigh : w.1 < 9 / 8 := by
    unfold radiusSquared midpointFixedTarget at hgap'
    dsimp at hgap'
    nlinarith [sq_nonneg w.2, sq_nonneg (w.1 - 1)]
  have hySq : w.2 ^ 2 < 1 / 64 := by
    unfold radiusSquared midpointFixedTarget at hgap'
    dsimp at hgap'
    nlinarith [sq_nonneg (w.1 - 1)]
  by_cases hlow : midpointRadialEnergy (radiusSquared z) < 1 / 2
  · have hxSq : 49 / 64 < w.1 ^ 2 := by
      nlinarith [sq_nonneg (w.1 - 7 / 8)]
    unfold radiusSquared at henergy
    have hEw : w.1 ^ 2 + w.2 ^ 2 < 1 / 2 := by
      rw [henergy]
      exact hlow
    nlinarith [sq_nonneg w.2]
  · have hhigh : 3 / 2 < midpointRadialEnergy (radiusSquared z) := by
      have hlow' : 1 / 2 ≤ midpointRadialEnergy (radiusSquared z) := le_of_not_gt hlow
      by_contra hnot
      exact hout ⟨hlow', le_of_not_gt hnot⟩
    have hxSq : w.1 ^ 2 < 81 / 64 := by
      nlinarith [sq_nonneg (w.1 - 9 / 8), sq_nonneg w.1]
    unfold radiusSquared at henergy
    have hEw : 3 / 2 < w.1 ^ 2 + w.2 ^ 2 := by
      rw [henergy]
      exact hhigh
    nlinarith

private theorem radiusSquared_neg (u : ℝ × ℝ) :
    radiusSquared (-u) = radiusSquared u := by
  unfold radiusSquared
  simp only [Prod.fst_neg, Prod.snd_neg]
  ring

/-- Gaussian monotonicity in a squared-distance lower bound, kept in real
normalization so it composes directly with the source-kernel bridge. -/
private theorem additiveGaussianKernelReal_le_of_separation
    {v delta : ℝ} (hv : 0 < v) {m target : ℝ × ℝ}
    (hsep : delta ≤ radiusSquared (target - m)) :
    additiveGaussianKernelReal v m target ≤
      (2 * Real.pi * v)⁻¹ * Real.exp (-delta / (2 * v)) := by
  unfold additiveGaussianKernelReal
  apply mul_le_mul_of_nonneg_left
  · rw [Real.exp_le_exp]
    exact (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * v)).2
      (neg_le_neg hsep)
  · exact (inv_pos.mpr (by positivity : 0 < 2 * Real.pi * v)).le

/-- Exact positive-noise upper profile on the complement of the fixed
zero-refresh target-energy band.  The `2 exp(3)` factor is the proven
small-phase centre bridge; the remaining Gaussian is the doubled-variance
zero-refresh kernel at a phase-independent separation `1/64`. -/
theorem midpointActualSourceKernel_le_smallNoise_complement_profile
    {c : ℝ} (hc : 0 < c) (i : ℕ × Bool)
    (hsmall : c < 1 / ((i.1 : ℝ) + 1))
    {z : ℝ × ℝ} (hz : z ∈ midpointRemotePhaseCell i)
    (hout : midpointRadialEnergy (radiusSquared z) ∉ Icc (1 / 2 : ℝ) (3 / 2 : ℝ)) :
    midpointActualSourceKernel c z ≤
      2 * Real.exp 3 *
        ((2 * Real.pi * (2 * ouPosteriorVariance c (1 / 2 : ℝ)))⁻¹ *
          Real.exp (-(1 / 64 : ℝ) /
            (2 * (2 * ouPosteriorVariance c (1 / 2 : ℝ))))) := by
  have hbridge := midpointActualSourceKernel_le_smallNoise_zeroRefreshBridge
    hc i hsmall hz
  have hv : 0 < 2 * ouPosteriorVariance c (1 / 2 : ℝ) := by
    exact mul_pos (by norm_num) (ouPosteriorVariance_pos hc (by norm_num))
  have hgap := midpoint_target_gap_of_energy_outside_band z hout
  have hgap' :
      (1 / 64 : ℝ) ≤
        radiusSquared
          (midpointFixedTarget - straightInterpolation Real.pi (1 / 2 : ℝ) z) := by
    rw [show midpointFixedTarget - straightInterpolation Real.pi (1 / 2 : ℝ) z =
      -(straightInterpolation Real.pi (1 / 2 : ℝ) z - midpointFixedTarget) by abel,
      radiusSquared_neg]
    exact hgap
  have hseparation := additiveGaussianKernelReal_le_of_separation hv hgap'
  exact hbridge.trans (mul_le_mul_of_nonneg_left hseparation (by positivity))

/-- The literal phase-cell complement of the output-energy band.  This is a
source-side set, so all subsequent estimates remain compatible with the
standard-Gaussian source integral. -/
def midpointPhaseCellTargetEnergyComplement (i : ℕ × Bool) : Set (ℝ × ℝ) :=
  midpointRemotePhaseCell i \ midpointPhaseCellTargetEnergyBand i

theorem measurableSet_midpointPhaseCellTargetEnergyComplement (i : ℕ × Bool) :
    MeasurableSet (midpointPhaseCellTargetEnergyComplement i) := by
  exact (measurableSet_midpointRemotePhaseCell i).diff
    (measurableSet_midpointPhaseCellTargetEnergyBand i)

theorem midpointPhaseCellTargetEnergyComplement_subset_remotePhaseCell
    (i : ℕ × Bool) :
    midpointPhaseCellTargetEnergyComplement i ⊆ midpointRemotePhaseCell i := by
  intro z hz
  exact hz.1

theorem midpointPhaseCellTargetEnergyComplement_energy_outside_band
    {i : ℕ × Bool} {z : ℝ × ℝ}
    (hz : z ∈ midpointPhaseCellTargetEnergyComplement i) :
    midpointRadialEnergy (radiusSquared z) ∉ Icc (1 / 2 : ℝ) (3 / 2 : ℝ) := by
  intro hband
  exact hz.2 ⟨hz.1, hband⟩

/-- The actual small-noise source integral on the energy complement is bounded
by its explicit kernel profile times the exact source-set Gaussian mass.  No
Jacobian or target-side density is used on this complement. -/
theorem midpointPhaseCellTargetEnergyComplement_sourceIntegral_le_profile_mass
    {c : ℝ} (hc : 0 < c) (i : ℕ × Bool)
    (hsmall : c < 1 / ((i.1 : ℝ) + 1)) :
    ∫ z in midpointPhaseCellTargetEnergyComplement i,
        midpointActualSourceKernel c z ∂standardGaussianMeasure ≤
      (2 * Real.exp 3 *
        ((2 * Real.pi * (2 * ouPosteriorVariance c (1 / 2 : ℝ)))⁻¹ *
          Real.exp (-(1 / 64 : ℝ) /
            (2 * (2 * ouPosteriorVariance c (1 / 2 : ℝ)))))) *
        (standardGaussianMeasure
          (midpointPhaseCellTargetEnergyComplement i)).toReal := by
  let P : ℝ :=
    2 * Real.exp 3 *
      ((2 * Real.pi * (2 * ouPosteriorVariance c (1 / 2 : ℝ)))⁻¹ *
        Real.exp (-(1 / 64 : ℝ) /
          (2 * (2 * ouPosteriorVariance c (1 / 2 : ℝ)))))
  have hInt := integrable_midpointActualSourceKernel hc
  have hmeas := measurableSet_midpointPhaseCellTargetEnergyComplement i
  have hconst : IntegrableOn (fun _ : ℝ × ℝ => P)
      (midpointPhaseCellTargetEnergyComplement i) standardGaussianMeasure :=
    integrableOn_const
  calc
    (∫ z in midpointPhaseCellTargetEnergyComplement i,
        midpointActualSourceKernel c z ∂standardGaussianMeasure) ≤
        ∫ _z in midpointPhaseCellTargetEnergyComplement i, P
          ∂standardGaussianMeasure := by
      apply setIntegral_mono_on hInt.integrableOn hconst hmeas
      intro z hz
      dsimp [P]
      exact midpointActualSourceKernel_le_smallNoise_complement_profile
        hc i hsmall
        (midpointPhaseCellTargetEnergyComplement_subset_remotePhaseCell i hz)
        (midpointPhaseCellTargetEnergyComplement_energy_outside_band hz)
    _ = P * (standardGaussianMeasure
        (midpointPhaseCellTargetEnergyComplement i)).toReal := by
      rw [setIntegral_const]
      simp [Measure.real, mul_comm]
    _ = _ := by rfl

/-- The complement inherits the existing exact remote-cell Gaussian tail
majorant; this step introduces no loss beyond set inclusion. -/
theorem midpointPhaseCellTargetEnergyComplement_gaussianMass_le_weightMajorant
    (i : ℕ × Bool) :
    (standardGaussianMeasure
      (midpointPhaseCellTargetEnergyComplement i)).toReal ≤
      midpointRemoteBranchWeightMajorant i := by
  have hsubset := midpointPhaseCellTargetEnergyComplement_subset_remotePhaseCell i
  have hphase_le :
      standardGaussianMeasure (midpointRemotePhaseCell i) ≤
        standardGaussianMeasure Set.univ :=
    measure_mono (subset_univ _)
  have hphase_fin : standardGaussianMeasure (midpointRemotePhaseCell i) ≠ ⊤ := by
    exact ne_top_of_le_ne_top (by simp) hphase_le
  calc
    (standardGaussianMeasure
      (midpointPhaseCellTargetEnergyComplement i)).toReal ≤
        (standardGaussianMeasure (midpointRemotePhaseCell i)).toReal :=
      ENNReal.toReal_mono hphase_fin (measure_mono hsubset)
    _ ≤ midpointRemoteBranchWeightMajorant i :=
      midpointRemotePhaseCellGaussianMass_le_weightMajorant i

/-- Source-cell form of the complement bound with the existing geometric
Gaussian tail majorant.  The only remaining small-phase work is the
target-energy band integral and an explicit summability reduction of this
displayed profile. -/
theorem midpointPhaseCellTargetEnergyComplement_sourceIntegral_le_profile_majorant
    {c : ℝ} (hc : 0 < c) (i : ℕ × Bool)
    (hsmall : c < 1 / ((i.1 : ℝ) + 1)) :
    ∫ z in midpointPhaseCellTargetEnergyComplement i,
        midpointActualSourceKernel c z ∂standardGaussianMeasure ≤
      (2 * Real.exp 3 *
        ((2 * Real.pi * (2 * ouPosteriorVariance c (1 / 2 : ℝ)))⁻¹ *
          Real.exp (-(1 / 64 : ℝ) /
            (2 * (2 * ouPosteriorVariance c (1 / 2 : ℝ)))))) *
        midpointRemoteBranchWeightMajorant i := by
  have hmass := midpointPhaseCellTargetEnergyComplement_gaussianMass_le_weightMajorant i
  have hprofile_nonneg : 0 ≤
      2 * Real.exp 3 *
        ((2 * Real.pi * (2 * ouPosteriorVariance c (1 / 2 : ℝ)))⁻¹ *
          Real.exp (-(1 / 64 : ℝ) /
            (2 * (2 * ouPosteriorVariance c (1 / 2 : ℝ))))) := by
    have hv : 0 < 2 * ouPosteriorVariance c (1 / 2 : ℝ) := by
      exact mul_pos (by norm_num) (ouPosteriorVariance_pos hc (by norm_num))
    have hden : 0 < 2 * Real.pi * (2 * ouPosteriorVariance c (1 / 2 : ℝ)) := by
      positivity
    exact mul_nonneg
      (mul_nonneg (by norm_num) (Real.exp_pos _).le)
      (mul_nonneg (inv_pos.mpr hden).le (Real.exp_pos _).le)
  exact (midpointPhaseCellTargetEnergyComplement_sourceIntegral_le_profile_mass
    hc i hsmall).trans (mul_le_mul_of_nonneg_left hmass hprofile_nonneg)

/-- The doubled-variance complement profile is uniformly bounded in the
positive refresh.  This is legitimate only because the fixed output gap
contributes `exp(-1/(64 c))`, which cancels the `c⁻¹` Gaussian height. -/
private theorem smallNoise_complement_profile_le_uniform_constant
    {c : ℝ} (hc : 0 < c) :
    2 * Real.exp 3 *
        ((2 * Real.pi * (2 * ouPosteriorVariance c (1 / 2 : ℝ)))⁻¹ *
          Real.exp (-(1 / 64 : ℝ) /
            (2 * (2 * ouPosteriorVariance c (1 / 2 : ℝ))))) ≤
      128 * Real.exp 3 := by
  have hvar : 2 * ouPosteriorVariance c (1 / 2 : ℝ) = c / 2 := by
    unfold ouPosteriorVariance
    ring
  have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hpic : 0 < Real.pi * c := mul_pos Real.pi_pos hc
  have hinv : (Real.pi * c)⁻¹ ≤ c⁻¹ := by
    exact (inv_le_inv₀ hpic hc).2 (by nlinarith [mul_le_mul_of_nonneg_right hpi hc.le])
  let y : ℝ := 1 / (64 * c)
  have hy : 0 < y := by
    dsimp [y]
    positivity
  have harg : -(1 / 64 : ℝ) / (2 * (c / 2)) = -y := by
    calc
      -(1 / 64 : ℝ) / (2 * (c / 2)) = -(1 / 64 : ℝ) / c := by ring
      _ = -y := by
        dsimp [y]
        field_simp [ne_of_gt hc]
  have hcinv : c⁻¹ = 64 * y := by
    dsimp [y]
    field_simp [ne_of_gt hc]
  have hyexp : y * Real.exp (-y) ≤ 1 := by
    exact (Real.mul_exp_neg_le_exp_neg_one y).trans
      ((Real.exp_le_one_iff).2 (by norm_num))
  have hfactor :
      (2 * Real.pi * (2 * ouPosteriorVariance c (1 / 2 : ℝ)))⁻¹ *
          Real.exp (-(1 / 64 : ℝ) /
            (2 * (2 * ouPosteriorVariance c (1 / 2 : ℝ)))) ≤ 64 := by
    rw [hvar]
    have hden : 2 * Real.pi * (c / 2) = Real.pi * c := by ring
    rw [hden, harg]
    calc
      (Real.pi * c)⁻¹ * Real.exp (-y) ≤ c⁻¹ * Real.exp (-y) :=
        mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
      _ = 64 * (y * Real.exp (-y)) := by rw [hcinv]; ring
      _ ≤ 64 * 1 := mul_le_mul_of_nonneg_left hyexp (by norm_num)
      _ = 64 := by ring
  have houter : 0 ≤ 2 * Real.exp 3 := by positivity
  calc
    2 * Real.exp 3 *
        ((2 * Real.pi * (2 * ouPosteriorVariance c (1 / 2 : ℝ)))⁻¹ *
          Real.exp (-(1 / 64 : ℝ) /
            (2 * (2 * ouPosteriorVariance c (1 / 2 : ℝ))))) ≤
        (2 * Real.exp 3) * 64 :=
      mul_le_mul_of_nonneg_left hfactor houter
    _ = 128 * Real.exp 3 := by ring

/-- A genuine refresh-independent small-phase majorant for the output-energy
complement.  Its summability comes entirely from the already-certified
Gaussian remote-phase weights, while the height is cancelled by the proved
fixed target separation. -/
theorem midpointPhaseCellTargetEnergyComplement_sourceIntegral_le_uniformMajorant
    {c : ℝ} (hc : 0 < c) (i : ℕ × Bool)
    (hsmall : c < 1 / ((i.1 : ℝ) + 1)) :
    ∫ z in midpointPhaseCellTargetEnergyComplement i,
        midpointActualSourceKernel c z ∂standardGaussianMeasure ≤
      (128 * Real.exp 3) * midpointRemoteBranchWeightMajorant i := by
  have hprofile := smallNoise_complement_profile_le_uniform_constant hc
  have hweight : 0 ≤ midpointRemoteBranchWeightMajorant i := by
    unfold midpointRemoteBranchWeightMajorant
    positivity
  exact (midpointPhaseCellTargetEnergyComplement_sourceIntegral_le_profile_majorant
    hc i hsmall).trans (mul_le_mul_of_nonneg_right hprofile hweight)

theorem summable_midpointPhaseCellTargetEnergyComplement_uniformMajorant :
    Summable (fun i : ℕ × Bool =>
      (128 * Real.exp 3) * midpointRemoteBranchWeightMajorant i) := by
  exact summable_midpointRemoteBranchWeightMajorant.mul_left _

end

end VPSP.RadialTwistMidpointEnergyComplementGap

#print axioms
  VPSP.RadialTwistMidpointEnergyComplementGap.midpoint_target_gap_of_energy_outside_band
#print axioms
  VPSP.RadialTwistMidpointEnergyComplementGap.midpointActualSourceKernel_le_smallNoise_complement_profile
