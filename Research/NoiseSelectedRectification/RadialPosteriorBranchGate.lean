import Research.NoiseSelectedRectification.RadialTwistCoreOverlap
import Research.NoiseSelectedRectification.RadialTwistOUContractedMap
import Research.NoiseSelectedRectification.OUPosteriorBoundaryLayer

/-!
# A genuine radial posterior branch gate

This file tests the posterior likelihood gate on the actual radial-twist
geometry, rather than on an abstract two-branch surrogate.  At the positive
midpoint caustic the core branch `0` and the explicit outside branch
`positiveCausticPointX kappa` have the same zero-noise image.  OU contraction
separates their positive-noise centres, but only at order `c`; after division
by the posterior variance the resulting likelihood penalty is still order
`c`.  Consequently the outside/core Gaussian likelihood ratio tends to one
as `c -> 0+`.

At terminal time the situation is different: the centre is the bijective
target twist, so distinct fixed source points have distinct target centres.
The terminal statements below deliberately stop short of a uniform integral
bound over the whole core complement; that step requires a quantitative
separation or tightness hypothesis on the outside source law.
-/

namespace VPSP.RadialPosteriorBranchGate

open Filter Topology
open scoped Topology
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistDissipation
open VPSP.RadialTwistCoreJacobian
open VPSP.RadialTwistCoreOverlap
open VPSP.RadialTwistOUContractedMap
open VPSP.OUPosteriorBoundaryLayer

noncomputable section

private theorem radiusSquared_smul (a : ℝ) (x : ℝ × ℝ) :
    radiusSquared (a • x) = a ^ 2 * radiusSquared x := by
  change (a * x.1) ^ 2 + (a * x.2) ^ 2 =
    a ^ 2 * (x.1 ^ 2 + x.2 ^ 2)
  ring

/-- The actual outside caustic branch has this exact contracted midpoint
centre.  No abstract branch variable is introduced. -/
theorem contracted_midpoint_positiveCausticPointX
    {κ : ℝ} (hκ : 0 < κ) (c : ℝ) :
    ouContractedInterpolation κ c (1 / 2 : ℝ) (positiveCausticPointX κ) =
      ((1 - (1 / 2 : ℝ)) * (ouRetainedScale c - 1)) •
        positiveCausticPointX κ := by
  have hcollapse :
      straightInterpolation κ (1 / 2 : ℝ) (positiveCausticPointX κ) = (0, 0) := by
    rw [straightInterpolation_half_eq_midpointInterpolation]
    exact positive_twist_midpoint_collapses_circle hκ _
      (positiveCausticPointX_radiusSquared hκ)
  have hmismatch := ouContractedInterpolation_sub_straightInterpolation
    κ c (1 / 2 : ℝ) (positiveCausticPointX κ)
  rw [hcollapse] at hmismatch
  change ouContractedInterpolation κ c (1 / 2 : ℝ) (positiveCausticPointX κ) -
    (0 : ℝ × ℝ) = _ at hmismatch
  simpa using hmismatch

/-- Exact squared centre displacement of the outside caustic branch from the
core observation at the midpoint. -/
theorem radiusSquared_contracted_midpoint_positiveCausticPointX
    {κ : ℝ} (hκ : 0 < κ) (c : ℝ) :
    radiusSquared
        (ouContractedInterpolation κ c (1 / 2 : ℝ)
          (positiveCausticPointX κ)) =
      ((ouRetainedScale c - 1) ^ 2 / 4) * (4 + Real.pi / κ) := by
  rw [contracted_midpoint_positiveCausticPointX hκ c]
  calc
    radiusSquared
        (((1 - (1 / 2 : ℝ)) * (ouRetainedScale c - 1)) •
          positiveCausticPointX κ) =
        ((ouRetainedScale c - 1) ^ 2 / 4) *
          radiusSquared (positiveCausticPointX κ) := by
            rw [radiusSquared_smul]
            ring
    _ = ((ouRetainedScale c - 1) ^ 2 / 4) * (4 + Real.pi / κ) := by
      rw [positiveCausticPointX_radiusSquared hκ]

/-- The standardized midpoint penalty rationalizes to an expression that is
manifestly order `c`. -/
theorem midpoint_penalty_rationalized
    {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hc1 : c < 1) :
    ((((ouRetainedScale c - 1) ^ 2 / 4) * (4 + Real.pi / κ)) /
        (2 * ouPosteriorVariance c (1 / 2 : ℝ))) =
      c * (4 + Real.pi / κ) /
        (2 * (1 + Real.sqrt (1 - c)) ^ 2) := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hsqrtSq : (Real.sqrt (1 - c)) ^ 2 = 1 - c := by
    rw [Real.sq_sqrt]
    linarith
  unfold ouRetainedScale ouPosteriorVariance
  field_simp [hc0]
  nlinarith

/-- Actual Gaussian likelihood identity for the radial outside branch versus
the core branch at observation zero.  The common Gaussian normalization is
kept explicit, so this theorem remains meaningful before taking a ratio. -/
theorem midpoint_outside_kernel_eq_core_mul_exp
    {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hc1 : c < 1) :
    posteriorKernelReal c (1 / 2 : ℝ)
        (radiusSquared
          (ouContractedInterpolation κ c (1 / 2 : ℝ)
            (positiveCausticPointX κ))) =
      posteriorKernelReal c (1 / 2 : ℝ) 0 *
        Real.exp
          (-(c * (4 + Real.pi / κ) /
            (2 * (1 + Real.sqrt (1 - c)) ^ 2))) := by
  rw [radiusSquared_contracted_midpoint_positiveCausticPointX hκ c]
  rw [posteriorKernelReal]
  rw [posteriorKernelReal]
  rw [neg_div]
  rw [midpoint_penalty_rationalized hκ hc hc1]
  simp only [zero_div, neg_zero, Real.exp_zero, mul_one]

/-- The true radial outside/core likelihood multiplier tends to one in the
small-noise midpoint-caustic regime. -/
theorem midpoint_outside_likelihood_multiplier_tendsto_one {κ : ℝ} :
    Tendsto
      (fun c : ℝ =>
        Real.exp
          (-(c * (4 + Real.pi / κ) /
            (2 * (1 + Real.sqrt (1 - c)) ^ 2))))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hcontinuous : ContinuousAt
      (fun c : ℝ =>
        Real.exp
          (-(c * (4 + Real.pi / κ) /
            (2 * (1 + Real.sqrt (1 - c)) ^ 2)))) 0 := by
    have hsqrt : ContinuousAt (fun c : ℝ => Real.sqrt (1 - c)) 0 :=
      Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.sub continuousAt_id)
    have hden : ContinuousAt
        (fun c : ℝ => 2 * (1 + Real.sqrt (1 - c)) ^ 2) 0 :=
      continuousAt_const.mul ((continuousAt_const.add hsqrt).pow 2)
    have hden0 : 2 * (1 + Real.sqrt (1 - (0 : ℝ))) ^ 2 ≠ 0 := by
      norm_num
    exact Real.continuous_exp.continuousAt.comp
      (((continuousAt_id.mul continuousAt_const).div hden hden0).neg)
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) := inf_le_left
  simpa using hcontinuous.tendsto.mono_left hle

/-- At terminal time the contracted radial centre has a unique source root.
This is the structural reason the midpoint counterexample does not extend
unchanged to `t = 1`. -/
theorem terminal_contracted_centres_eq_iff
    (κ c : ℝ) (x y : ℝ × ℝ) :
    ouContractedInterpolation κ c 1 x =
        ouContractedInterpolation κ c 1 y ↔ x = y := by
  simp only [ouContractedInterpolation_one]
  exact (affineRadialTwist_bijective κ).injective.eq_iff

/-- Distinct fixed source branches have strictly positive squared target
separation at terminal time. -/
theorem terminal_fixed_branches_radiusSquared_pos
    {κ : ℝ} {x y : ℝ × ℝ} (hxy : x ≠ y) :
    0 < radiusSquared
      (ouContractedInterpolation κ 0 1 x -
        ouContractedInterpolation κ 0 1 y) := by
  have htarget : affineRadialTwist κ x ≠ affineRadialTwist κ y := by
    exact fun h => hxy ((affineRadialTwist_bijective κ).injective h)
  rw [ouContractedInterpolation_one, ouContractedInterpolation_one]
  unfold radiusSquared
  have hpair :
      (affineRadialTwist κ x - affineRadialTwist κ y).1 ≠ 0 ∨
      (affineRadialTwist κ x - affineRadialTwist κ y).2 ≠ 0 := by
    by_contra h
    push Not at h
    apply htarget
    apply Prod.ext
    · exact sub_eq_zero.mp (by simpa only [Prod.fst_sub] using h.1)
    · exact sub_eq_zero.mp (by simpa only [Prod.snd_sub] using h.2)
  rcases hpair with hfirst | hsecond
  · nlinarith [sq_pos_of_ne_zero hfirst]
  · nlinarith [sq_pos_of_ne_zero hsecond]

end

end VPSP.RadialPosteriorBranchGate

#print axioms VPSP.RadialPosteriorBranchGate.midpoint_outside_kernel_eq_core_mul_exp
#print axioms VPSP.RadialPosteriorBranchGate.midpoint_outside_likelihood_multiplier_tendsto_one
#print axioms VPSP.RadialPosteriorBranchGate.terminal_contracted_centres_eq_iff
