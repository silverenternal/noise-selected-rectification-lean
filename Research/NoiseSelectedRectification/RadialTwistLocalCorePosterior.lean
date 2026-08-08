import Research.NoiseSelectedRectification.TranslatedDilatedGaussianMass
import Research.NoiseSelectedRectification.RadialTwistCoreInteriorMargin
import Research.NoiseSelectedRectification.PosteriorSeparationGate

/-!
# Local core mass and posterior denominator

This module composes three independently checked atoms:

1. a translated box has standard-Gaussian mass comparable to `(1-t)^2`;
2. an explicit interior-margin budget keeps that whole box in the radial core;
3. the OU-contracted centre is Lipschitz on the core, so the posterior kernel
   has a pointwise lower bound on the box.

The resulting theorem is an actual lower bound for the concrete core
posterior denominator.  It does not yet compare that denominator with the
entire outside branch or identify an endpoint velocity limit.
-/

namespace VPSP.RadialTwistLocalCorePosterior

open Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianRadialTwistProbability
open VPSP.RadialTwistCoreInjectivity
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedInjectivity
open VPSP.RadialTwistOUCoreBoundaryLayer
open VPSP.RadialTwistCoreInteriorMargin
open VPSP.TranslatedDilatedGaussianMass
open VPSP.PosteriorSeparationGate
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.OUPosteriorBoundaryLayer
open VPSP.PlanarEnergyNormBridge

noncomputable section

theorem norm_le_of_mem_xiBox {ξ : ℝ × ℝ} {R : ℝ}
    (hξ : ξ ∈ xiBox R) : ‖ξ‖ ≤ R := by
  rcases hξ with ⟨h1, h2⟩
  have h1abs : |ξ.1| ≤ R := abs_le.mpr h1
  have h2abs : |ξ.2| ≤ R := abs_le.mpr h2
  simpa [Prod.norm_def, Real.norm_eq_abs, max_le_iff] using ⟨h1abs, h2abs⟩

/-- The translated product box is a genuine subset of the radial core under
the same explicit safe-radius budget used by the geometric chart. -/
theorem localBox_subset_radialCore_of_interior_margin
    {κ α δ t R : ℝ} {x0 : ℝ × ℝ}
    (hδ : 0 < δ)
    (hmargin : radiusSquared x0 ≤ coreThreshold κ α - δ)
    (ht : t < 1) (hR : 0 ≤ R)
    (hsafe : (1 - t) * R ≤ safeScaledRadius x0 δ) :
    localBox x0 (1 - t) R ⊆ radialCore κ α := by
  intro y hy
  let ξ : ℝ × ℝ := ((y.1 - x0.1) / (1 - t),
    (y.2 - x0.2) / (1 - t))
  have hε : 0 < 1 - t := sub_pos.mpr ht
  have hrepr : y = x0 + (1 - t) • ξ := by
    ext <;> simp [ξ, smul_eq_mul] <;> field_simp [ne_of_gt hε] <;> ring
  have hξbox : ξ ∈ xiBox R := by
    rw [← add_smul_mem_localBox_iff hε, ← hrepr]
    exact hy
  have hξnorm := norm_le_of_mem_xiBox hξbox
  rw [hrepr]
  exact coreBoundaryLayerPoint_mem_radialCore_of_safeRadius
    hδ hmargin ht.le hR hξnorm hsafe

/-- Maximum centre-expansion factor on the local core chart. -/
def localCenterUpperFactor (α c t : ℝ) : ℝ :=
  (1 - t) * ouRetainedScale c + t * (1 + 18 * α)

/-- Corresponding squared-distance budget in the Euclidean kernel geometry.
The factor two is the honest bridge from Mathlib's product max norm. -/
def localKernelSeparationUpper (α c t R : ℝ) : ℝ :=
  2 * (localCenterUpperFactor α c t * (1 - t) * R) ^ 2

/-- The nonsingular scalar left after cancelling the two-dimensional local
mass against the Gaussian kernel height. -/
def localKernelMassScale (α c t R : ℝ) : ENNReal :=
  ENNReal.ofReal ((2 * Real.pi * c)⁻¹ *
    Real.exp (-(localCenterUpperFactor α c t ^ 2 * R ^ 2 / c)))

def localKernelMassScaleReal (α c t R : ℝ) : ℝ :=
  (2 * Real.pi * c)⁻¹ *
    Real.exp (-(localCenterUpperFactor α c t ^ 2 * R ^ 2 / c))

def terminalLocalKernelMassScaleReal (α c R : ℝ) : ℝ :=
  (2 * Real.pi * c)⁻¹ *
    Real.exp (-((1 + 18 * α) ^ 2 * R ^ 2 / c))

@[simp] theorem localCenterUpperFactor_one (α c : ℝ) :
    localCenterUpperFactor α c 1 = 1 + 18 * α := by
  simp [localCenterUpperFactor]

/-- The scale-cancelled core lower-bound factor has a genuine finite terminal
limit. -/
theorem localKernelMassScaleReal_tendsto_terminal
    {α c R : ℝ} (hc : c ≠ 0) :
    Filter.Tendsto (fun t => localKernelMassScaleReal α c t R)
      (nhds 1) (nhds (terminalLocalKernelMassScaleReal α c R)) := by
  have hcontinuous : ContinuousAt
      (fun t => localKernelMassScaleReal α c t R) 1 := by
    unfold localKernelMassScaleReal localCenterUpperFactor
    fun_prop
  simpa [localKernelMassScaleReal, terminalLocalKernelMassScaleReal] using
    hcontinuous.tendsto

theorem terminalLocalKernelMassScaleReal_pos
    {α c R : ℝ} (hc : 0 < c) :
    0 < terminalLocalKernelMassScaleReal α c R := by
  unfold terminalLocalKernelMassScaleReal
  exact mul_pos
    (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hc))
    (Real.exp_pos _)

theorem localKernelMassScale_pos
    {α c t R : ℝ} (hc : 0 < c) :
    0 < localKernelMassScale α c t R := by
  unfold localKernelMassScale
  rw [ENNReal.ofReal_pos]
  exact mul_pos
    (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hc))
    (Real.exp_pos _)

theorem local_scale_cancelled_lower_constant_pos
    {α c t B0 R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    0 < localMassLowerConstant B0 R * localKernelMassScale α c t R := by
  exact ENNReal.mul_pos
    (ne_of_gt (localMassLowerConstant_pos (B0 := B0) hR))
    (ne_of_gt (localKernelMassScale_pos (α := α) (t := t) (R := R) hc))

/-- Quantitative neighborhood consequence: near terminal time the
scale-cancelled factor is bounded below by half of its positive limit. -/
theorem eventually_localKernelMassScaleReal_gt_half_terminal
    {α c R : ℝ} (hc : 0 < c) :
    ∀ᶠ t in nhds 1,
      terminalLocalKernelMassScaleReal α c R / 2 <
        localKernelMassScaleReal α c t R := by
  have hpos := terminalLocalKernelMassScaleReal_pos (α := α) (R := R) hc
  have hhalf : terminalLocalKernelMassScaleReal α c R / 2 <
      terminalLocalKernelMassScaleReal α c R := by linarith
  exact (localKernelMassScaleReal_tendsto_terminal
    (α := α) (R := R) (ne_of_gt hc)).eventually (Ioi_mem_nhds hhalf)

theorem posteriorKernel_local_scale_cancels
    {α c t R : ℝ} (hc : c ≠ 0) (ht : t ≠ 1) :
    posteriorKernelReal c t (localKernelSeparationUpper α c t R) *
        (1 - t) ^ 2 =
      (2 * Real.pi * c)⁻¹ *
        Real.exp (-(localCenterUpperFactor α c t ^ 2 * R ^ 2 / c)) := by
  unfold posteriorKernelReal localKernelSeparationUpper ouPosteriorVariance
  field_simp [hc, sub_ne_zero.mpr ht, Real.pi_ne_zero]

theorem nearbyKernel_mul_gap_sq
    {α c t R : ℝ} (hc : 0 < c) (ht : t < 1) :
    nearbyKernelLowerBound c t (localKernelSeparationUpper α c t R) *
        ENNReal.ofReal ((1 - t) ^ 2) =
      localKernelMassScale α c t R := by
  unfold nearbyKernelLowerBound localKernelMassScale
  rw [← ENNReal.ofReal_mul
    (posteriorKernelReal_pos hc ht).le]
  rw [posteriorKernel_local_scale_cancels (ne_of_gt hc) (ne_of_lt ht)]

theorem radiusSquared_contracted_localBox_le
    {κ α c t δ R : ℝ} {x0 y : ℝ × ℝ}
    (hκ : κ ≠ 0) (hκsmall : 4 * |κ| ≤ α)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hδ : 0 < δ)
    (hmargin : radiusSquared x0 ≤ coreThreshold κ α - δ)
    (hR : 0 ≤ R)
    (hsafe : (1 - t) * R ≤ safeScaledRadius x0 δ)
    (hy : y ∈ localBox x0 (1 - t) R) :
    radiusSquared
        (ouContractedInterpolation κ c t x0 -
          ouContractedInterpolation κ c t y) ≤
      localKernelSeparationUpper α c t R := by
  have hsub := localBox_subset_radialCore_of_interior_margin
    hδ hmargin ht1 hR hsafe
  have hx0 : x0 ∈ radialCore κ α := by
    change radiusSquared x0 ≤ coreThreshold κ α
    linarith
  have hycore := hsub hy
  have hlip := ouContractedInterpolation_upper_lipschitz_on_core
    hκ hκsmall hc0 hc1 ht0 ht1.le hx0 hycore
  let ξ : ℝ × ℝ := ((y.1 - x0.1) / (1 - t),
    (y.2 - x0.2) / (1 - t))
  have hε : 0 < 1 - t := sub_pos.mpr ht1
  have hrepr : y = x0 + (1 - t) • ξ := by
    ext <;> simp [ξ, smul_eq_mul] <;> field_simp [ne_of_gt hε] <;> ring
  have hξbox : ξ ∈ xiBox R := by
    rw [← add_smul_mem_localBox_iff hε, ← hrepr]
    exact hy
  have hξnorm := norm_le_of_mem_xiBox hξbox
  have hnormyx : ‖y - x0‖ ≤ (1 - t) * R := by
    rw [hrepr]
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left hξnorm hε.le
  have hα0 : 0 ≤ α := by
    exact (mul_nonneg (by norm_num) (abs_nonneg κ)).trans hκsmall
  have hs0 := (ouRetainedScale_mem_Icc hc0 hc1).1
  have hfactor0 : 0 ≤ localCenterUpperFactor α c t := by
    unfold localCenterUpperFactor
    positivity
  have hnorm :
      ‖ouContractedInterpolation κ c t x0 -
        ouContractedInterpolation κ c t y‖ ≤
        localCenterUpperFactor α c t * (1 - t) * R := by
    rw [norm_sub_rev]
    calc
      ‖ouContractedInterpolation κ c t y -
          ouContractedInterpolation κ c t x0‖ ≤
          localCenterUpperFactor α c t * ‖y - x0‖ := by
        simpa [localCenterUpperFactor] using hlip
      _ ≤ localCenterUpperFactor α c t * ((1 - t) * R) :=
        mul_le_mul_of_nonneg_left hnormyx hfactor0
      _ = localCenterUpperFactor α c t * (1 - t) * R := by ring
  have hradius := radiusSquared_le_two_productNormSq
    (ouContractedInterpolation κ c t x0 -
      ouContractedInterpolation κ c t y)
  unfold localKernelSeparationUpper
  have hright0 : 0 ≤ localCenterUpperFactor α c t * (1 - t) * R := by
    positivity
  have hsquare :
      ‖ouContractedInterpolation κ c t x0 -
        ouContractedInterpolation κ c t y‖ ^ 2 ≤
        (localCenterUpperFactor α c t * (1 - t) * R) ^ 2 := by
    nlinarith [norm_nonneg
      (ouContractedInterpolation κ c t x0 -
        ouContractedInterpolation κ c t y)]
  linarith

/-- The local box supplies a concrete kernel-height times local-mass lower
bound for the actual core posterior denominator. -/
theorem local_core_denominator_lower
    {κ α c t δ R B0 : ℝ} {x0 : ℝ × ℝ}
    (hκ : κ ≠ 0) (hκsmall : 4 * |κ| ≤ α)
    (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hδ : 0 < δ)
    (hmargin : radiusSquared x0 ≤ coreThreshold κ α - δ)
    (hR : 0 ≤ R)
    (hsafe : (1 - t) * R ≤ safeScaledRadius x0 δ)
    (hx0B : radiusSquared x0 ≤ B0) :
    nearbyKernelLowerBound c t (localKernelSeparationUpper α c t R) *
        localMassLowerConstant B0 R * ENNReal.ofReal ((1 - t) ^ 2) ≤
      corePosteriorDenominator κ α c t
        (ouContractedInterpolation κ c t x0) := by
  have hε : 0 < 1 - t := sub_pos.mpr ht1
  have hmass := (standardGaussianMeasure_localBox_epsilon_sq_bounds
    hε (by linarith : 1 - t ≤ 1) hR hx0B).1
  have hsub := localBox_subset_radialCore_of_interior_margin
    hδ hmargin ht1 hR hsafe
  have hkernel : ∀ y ∈ localBox x0 (1 - t) R,
      nearbyKernelLowerBound c t (localKernelSeparationUpper α c t R) ≤
        posteriorAdditiveKernel c t (ouContractedInterpolation κ c t y)
          (ouContractedInterpolation κ c t x0) := by
    intro y hy
    exact nearbyKernelLowerBound_le_posteriorAdditiveKernel hc ht1
      (radiusSquared_contracted_localBox_le hκ hκsmall hc.le hc1 ht0 ht1
        hδ hmargin hR hsafe hy)
  have hden := local_mass_mul_kernelLower_le_corePosteriorDenominator
    (κ := κ) (α := α) (c := c) (t := t)
    (ouContractedInterpolation κ c t x0)
    (measurableSet_localBox x0 (1 - t) R) hsub
    (nearbyKernelLowerBound c t (localKernelSeparationUpper α c t R)) hkernel
  calc
    nearbyKernelLowerBound c t (localKernelSeparationUpper α c t R) *
          localMassLowerConstant B0 R * ENNReal.ofReal ((1 - t) ^ 2) =
        nearbyKernelLowerBound c t (localKernelSeparationUpper α c t R) *
          (localMassLowerConstant B0 R * ENNReal.ofReal ((1 - t) ^ 2)) := by
      rw [mul_assoc]
    _ ≤ nearbyKernelLowerBound c t (localKernelSeparationUpper α c t R) *
          standardGaussianMeasure (localBox x0 (1 - t) R) :=
      mul_le_mul_right hmass _
    _ ≤ corePosteriorDenominator κ α c t
          (ouContractedInterpolation κ c t x0) := hden

/-- Scale-cancelled form of the preceding theorem.  The singular
`(1-t)⁻²` kernel height and the local Gaussian `(1-t)²` mass have disappeared
from the statement exactly, not only at the level of heuristic asymptotics. -/
theorem local_core_denominator_scale_cancelled_lower
    {κ α c t δ R B0 : ℝ} {x0 : ℝ × ℝ}
    (hκ : κ ≠ 0) (hκsmall : 4 * |κ| ≤ α)
    (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hδ : 0 < δ)
    (hmargin : radiusSquared x0 ≤ coreThreshold κ α - δ)
    (hR : 0 ≤ R)
    (hsafe : (1 - t) * R ≤ safeScaledRadius x0 δ)
    (hx0B : radiusSquared x0 ≤ B0) :
    localMassLowerConstant B0 R * localKernelMassScale α c t R ≤
      corePosteriorDenominator κ α c t
        (ouContractedInterpolation κ c t x0) := by
  have hraw := local_core_denominator_lower hκ hκsmall hc hc1 ht0 ht1
    hδ hmargin hR hsafe hx0B
  calc
    localMassLowerConstant B0 R * localKernelMassScale α c t R =
        nearbyKernelLowerBound c t (localKernelSeparationUpper α c t R) *
          localMassLowerConstant B0 R * ENNReal.ofReal ((1 - t) ^ 2) := by
      rw [← nearbyKernel_mul_gap_sq hc ht1]
      ac_rfl
    _ ≤ corePosteriorDenominator κ α c t
          (ouContractedInterpolation κ c t x0) := hraw

end

end VPSP.RadialTwistLocalCorePosterior

#print axioms VPSP.RadialTwistLocalCorePosterior.localBox_subset_radialCore_of_interior_margin
#print axioms VPSP.RadialTwistLocalCorePosterior.posteriorKernel_local_scale_cancels
#print axioms VPSP.RadialTwistLocalCorePosterior.localKernelMassScaleReal_tendsto_terminal
#print axioms VPSP.RadialTwistLocalCorePosterior.eventually_localKernelMassScaleReal_gt_half_terminal
#print axioms VPSP.RadialTwistLocalCorePosterior.local_scale_cancelled_lower_constant_pos
#print axioms VPSP.RadialTwistLocalCorePosterior.radiusSquared_contracted_localBox_le
#print axioms VPSP.RadialTwistLocalCorePosterior.local_core_denominator_lower
#print axioms VPSP.RadialTwistLocalCorePosterior.local_core_denominator_scale_cancelled_lower
