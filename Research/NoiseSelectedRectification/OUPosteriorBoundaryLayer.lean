import Research.NoiseSelectedRectification.RadialTwistOUContractedMap
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Counterexample-first OU posterior boundary layer

The posterior variance is `sigma² = (1-t)² c`.  This file isolates the
stable endpoint algebra before any numerator/denominator regularity claim.
For a fixed positive squared separation, the planar Lebesgue Gaussian kernel
vanishes as `t → 1-`; hence a positive lower bound on a fixed bounded product
set cannot be endpoint-uniform whenever that set contains an off-diagonal
pair.  At the correct separation `distance² = (1-t)² q`, multiplication by
the two-dimensional volume scale `(1-t)²` produces an exact nondegenerate
profile.

These statements concern only the explicit scalar Gaussian kernel.  They do
not assert a posterior density formula, a numerator estimate, or an
OU-rectification velocity theorem.
-/

namespace VPSP.OUPosteriorBoundaryLayer

open Filter Topology Asymptotics Real
open VPSP.RadialTwistOUContractedMap

noncomputable section

/-- Planar Lebesgue Gaussian kernel written as a function of squared
separation `q`. -/
def posteriorKernelReal (c t q : ℝ) : ℝ :=
  (2 * Real.pi * ouPosteriorVariance c t)⁻¹ *
    Real.exp (-q / (2 * ouPosteriorVariance c t))

@[simp] theorem ouPosteriorVariance_at_one (c : ℝ) :
    ouPosteriorVariance c 1 = 0 := by
  simp [ouPosteriorVariance]

/-- Exact endpoint-gap form of the variance. -/
theorem ouPosteriorVariance_one_sub (c epsilon : ℝ) :
    ouPosteriorVariance c (1 - epsilon) = epsilon ^ 2 * c := by
  unfold ouPosteriorVariance
  ring

/-- The kernel is positive at every positive variance. -/
theorem posteriorKernelReal_pos
    {c t q : ℝ} (hc : 0 < c) (ht : t < 1) :
    0 < posteriorKernelReal c t q := by
  unfold posteriorKernelReal
  exact mul_pos
    (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (ouPosteriorVariance_pos hc ht)))
    (Real.exp_pos _)

private theorem tendsto_pow_mul_exp_neg_mul_sq_atTop_zero
    {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Tendsto (fun y : ℝ => y ^ n * Real.exp (-a * y ^ 2)) atTop (𝓝 0) := by
  have hreference : Tendsto
      (fun y : ℝ => Real.exp (-(1 / 2) * y)) atTop (𝓝 0) := by
    exact Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-(1 / 2) : ℝ) < 0))
  have hrpow : Tendsto
      (fun y : ℝ => y ^ (n : ℝ) * Real.exp (-a * y ^ 2))
      atTop (𝓝 0) :=
    (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg
      (s := (n : ℝ)) ha).tendsto_zero_of_tendsto hreference
  apply hrpow.congr'
  filter_upwards with y
  exact congrArg (fun r : ℝ => r * Real.exp (-a * y ^ 2))
    (Real.rpow_natCast y n)

/-- At any fixed positive squared separation, the endpoint kernel vanishes
faster than every power of the endpoint gap. -/
theorem offDiagonalKernel_isLittleO_power_nhdsGT_zero
    {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (N : ℕ) :
    (fun epsilon : ℝ => posteriorKernelReal c (1 - epsilon) q)
      =o[𝓝[>] (0 : ℝ)] (fun epsilon : ℝ => epsilon ^ N) := by
  rw [isLittleO_iff_tendsto']
  · let a := q / (2 * c)
    have ha : 0 < a := by
      dsimp [a]
      positivity
    have htop := tendsto_pow_mul_exp_neg_mul_sq_atTop_zero ha (N + 2)
    have hinv : Tendsto (fun epsilon : ℝ => epsilon⁻¹)
        (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
    have hcomp := htop.comp hinv
    have hscaled := hcomp.const_mul (2 * Real.pi * c)⁻¹
    have hscaled0 : Tendsto
        (fun epsilon : ℝ => (2 * Real.pi * c)⁻¹ *
          (epsilon⁻¹ ^ (N + 2) * Real.exp (-a * epsilon⁻¹ ^ 2)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [Function.comp_def] using hscaled
    apply hscaled0.congr'
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have heps0 : epsilon ≠ 0 := ne_of_gt hepsilon
    have hc0 : c ≠ 0 := ne_of_gt hc
    simp only [posteriorKernelReal, ouPosteriorVariance_one_sub, a]
    field_simp [heps0, hc0, Real.pi_ne_zero, pow_succ]
    all_goals simp [inv_pow, pow_add]
    all_goals field_simp [heps0]
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    intro hzero
    exact (pow_ne_zero N (ne_of_gt hepsilon) hzero).elim

/-- Counterexample gate: every proposed positive endpoint-uniform lower bound
at a fixed off-diagonal pair is eventually violated. -/
theorem eventually_offDiagonalKernel_lt
    {c q L : ℝ} (hc : 0 < c) (hq : 0 < q) (hL : 0 < L) :
    ∀ᶠ epsilon in 𝓝[>] (0 : ℝ),
      posteriorKernelReal c (1 - epsilon) q < L := by
  have hzero : Tendsto
      (fun epsilon : ℝ => posteriorKernelReal c (1 - epsilon) q)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlittle := offDiagonalKernel_isLittleO_power_nhdsGT_zero hc hq 0
    have hone : Tendsto (fun _ : ℝ => (1 : ℝ))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := tendsto_const_nhds
    simpa using hlittle.tendsto_zero_of_tendsto hone
  exact hzero.eventually (Iio_mem_nhds hL)

theorem not_eventually_pos_lowerBound_offDiagonal
    {c q L : ℝ} (hc : 0 < c) (hq : 0 < q) (hL : 0 < L) :
    ¬ (∀ᶠ epsilon in 𝓝[>] (0 : ℝ),
      L ≤ posteriorKernelReal c (1 - epsilon) q) := by
  intro hlower
  have hupper := eventually_offDiagonalKernel_lt hc hq hL
  rcases (hlower.and hupper).exists with ⟨epsilon, hlo, hi⟩
  exact (not_le_of_gt hi) hlo

/-- Correct two-dimensional boundary-layer scaling.  If squared separation is
`epsilon² q`, the singular `epsilon⁻²` kernel height is exactly cancelled by
the local area scale `epsilon²`. -/
theorem boundaryLayerKernel_exact
    {c epsilon q : ℝ} (hc : c ≠ 0) (hepsilon : epsilon ≠ 0) :
    epsilon ^ 2 * posteriorKernelReal c (1 - epsilon) (epsilon ^ 2 * q) =
      (2 * Real.pi * c)⁻¹ * Real.exp (-q / (2 * c)) := by
  simp only [posteriorKernelReal, ouPosteriorVariance_one_sub]
  field_simp [hc, hepsilon, Real.pi_ne_zero]

/-- On the exact diagonal, the rescaled kernel has the nonzero constant
profile `(2πc)⁻¹`; thus the unscaled kernel height cannot have a finite
endpoint limit. -/
theorem diagonalKernel_area_rescaling
    {c epsilon : ℝ} (hc : c ≠ 0) (hepsilon : epsilon ≠ 0) :
    epsilon ^ 2 * posteriorKernelReal c (1 - epsilon) 0 =
      (2 * Real.pi * c)⁻¹ := by
  simpa using boundaryLayerKernel_exact (q := 0) hc hepsilon

/-! ## Quotient scaling consequences -/

/-- A common nonzero boundary-layer kernel-height factor cancels from a
numerator/denominator quotient.  Therefore a denominator proof should track
local mass at scale `epsilon²`, rather than demand a fixed-set pointwise
kernel lower bound. -/
theorem commonKernelScale_cancels
    {scale numerator denominator : ℝ}
    (hscale : scale ≠ 0) (hdenominator : denominator ≠ 0) :
    (scale * numerator) / (scale * denominator) =
      numerator / denominator := by
  field_simp

/-- The posterior response contributes a separate endpoint factor
`epsilon⁻¹`.  Kernel-height cancellation alone cannot control it; the
localized numerator must supply an `O(epsilon)` cancellation. -/
theorem inverseGap_response_quotient
    {epsilon numerator denominator : ℝ}
    (hdenominator : denominator ≠ 0) :
    (epsilon⁻¹ * numerator) / denominator =
      epsilon⁻¹ * (numerator / denominator) := by
  field_simp

end

end VPSP.OUPosteriorBoundaryLayer

#print axioms VPSP.OUPosteriorBoundaryLayer.ouPosteriorVariance_one_sub
#print axioms VPSP.OUPosteriorBoundaryLayer.offDiagonalKernel_isLittleO_power_nhdsGT_zero
#print axioms VPSP.OUPosteriorBoundaryLayer.not_eventually_pos_lowerBound_offDiagonal
#print axioms VPSP.OUPosteriorBoundaryLayer.boundaryLayerKernel_exact
#print axioms VPSP.OUPosteriorBoundaryLayer.commonKernelScale_cancels
#print axioms VPSP.OUPosteriorBoundaryLayer.inverseGap_response_quotient
