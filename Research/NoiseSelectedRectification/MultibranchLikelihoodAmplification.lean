import Research.NoiseSelectedRectification.PosteriorMultibranchQuotient
import Research.NoiseSelectedRectification.OUPosteriorBoundaryLayer
import Research.NoiseSelectedRectification.CausticGaussianTail

/-!
# Prior-tail smallness versus multibranch likelihood amplification

This file gives an abstract two-branch endpoint counterexample.  A source
outside mass may be smaller than every algebraic power and still retain
order-one posterior weight when its Gaussian likelihood is amplified by the
reciprocal factor.  The positive theorem identifies the missing hypothesis:
the product of prior mass and the outside/core likelihood ratio must vanish.

The construction is not asserted to be the actual radial-twist posterior.
It is a minimal obstruction and a quantitative gate for any later
branch-complete radial argument.
-/

namespace VPSP.MultibranchLikelihoodAmplification

open Filter Topology Asymptotics
open VPSP.PosteriorMultibranchQuotient
open VPSP.OUPosteriorBoundaryLayer

noncomputable section

/-- A source-tail scale which is beyond every algebraic order. -/
def sourceTail (a epsilon : ℝ) : ℝ := Real.exp (-a / epsilon)

/-- Core and outside denominator contributions from a two-branch prior and
two scalar likelihoods. -/
def priorCoreContribution (prior coreLikelihood : ℝ) : ℝ :=
  (1 - prior) * coreLikelihood

def priorOutsideContribution (prior outsideLikelihood : ℝ) : ℝ :=
  prior * outsideLikelihood

theorem sourceTail_isLittleO_power_nhdsGT_zero
    {a : ℝ} (ha : 0 < a) (N : ℕ) :
    sourceTail a =o[𝓝[>] (0 : ℝ)] (fun epsilon : ℝ => epsilon ^ N) := by
  exact VPSP.CausticGaussianTail.tail_isLittleO_power_nhdsGT_zero ha N

/-- The exact sufficient likelihood-ratio inequality.  Tail mass enters the
posterior through prior odds times likelihood ratio, not by itself. -/
theorem outsidePosteriorWeight_le_priorOdds_mul_ratio
    {prior coreLikelihood outsideLikelihood ratio : ℝ}
    (hprior0 : 0 ≤ prior) (hprior1 : prior < 1)
    (hcore : 0 < coreLikelihood) (houtside : 0 ≤ outsideLikelihood)
    (hratio : outsideLikelihood ≤ ratio * coreLikelihood) :
    outsidePosteriorWeight
        (priorCoreContribution prior coreLikelihood)
        (priorOutsideContribution prior outsideLikelihood) ≤
      (prior / (1 - prior)) * ratio := by
  have hcoreContribution : 0 < priorCoreContribution prior coreLikelihood := by
    unfold priorCoreContribution
    exact mul_pos (sub_pos.mpr hprior1) hcore
  have houtsideContribution :
      0 ≤ priorOutsideContribution prior outsideLikelihood := by
    exact mul_nonneg hprior0 houtside
  calc
    outsidePosteriorWeight
        (priorCoreContribution prior coreLikelihood)
        (priorOutsideContribution prior outsideLikelihood) ≤
        priorOutsideContribution prior outsideLikelihood /
          priorCoreContribution prior coreLikelihood := by
      unfold outsidePosteriorWeight
      exact div_le_div_of_nonneg_left houtsideContribution hcoreContribution
        (le_add_of_nonneg_right houtsideContribution)
    _ ≤ priorOutsideContribution prior (ratio * coreLikelihood) /
          priorCoreContribution prior coreLikelihood := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hratio hprior0) hcoreContribution.le
    _ = (prior / (1 - prior)) * ratio := by
      unfold priorOutsideContribution priorCoreContribution
      field_simp [ne_of_gt hcore, ne_of_gt (sub_pos.mpr hprior1)]

/-- Convenient small-prior form: if `prior ≤ 1/2`, posterior outside weight
is at most `2 * prior * likelihoodRatio`. -/
theorem outsidePosteriorWeight_le_two_mul_prior_mul_ratio
    {prior ratio : ℝ}
    (hprior0 : 0 ≤ prior) (hpriorHalf : prior ≤ 1 / 2)
    (hratio0 : 0 ≤ ratio) :
    outsidePosteriorWeight
        (priorCoreContribution prior 1)
        (priorOutsideContribution prior ratio) ≤
      2 * prior * ratio := by
  have hprior1 : prior < 1 := lt_of_le_of_lt hpriorHalf (by norm_num)
  have hbase := outsidePosteriorWeight_le_priorOdds_mul_ratio
    (ratio := ratio) hprior0 hprior1 (by norm_num : (0 : ℝ) < 1)
      hratio0 (by simp)
  calc
    outsidePosteriorWeight
        (priorCoreContribution prior 1)
        (priorOutsideContribution prior ratio) ≤
        (prior / (1 - prior)) * ratio := hbase
    _ ≤ 2 * prior * ratio := by
      have hden : 0 < 1 - prior := sub_pos.mpr hprior1
      have hpriorOdds : prior / (1 - prior) ≤ 2 * prior := by
        apply (div_le_iff₀ hden).2
        nlinarith
      exact mul_le_mul_of_nonneg_right hpriorOdds hratio0

/-- Asymptotic positive theorem: posterior outside weight vanishes once the
prior-times-likelihood-ratio product vanishes and the prior is eventually at
most one half. -/
theorem outsidePosteriorWeight_tendsto_zero_of_prior_mul_ratio
    {prior ratio : ℝ → ℝ} {l : Filter ℝ}
    (hprior0 : ∀ᶠ epsilon in l, 0 ≤ prior epsilon)
    (hpriorHalf : ∀ᶠ epsilon in l, prior epsilon ≤ 1 / 2)
    (hratio0 : ∀ᶠ epsilon in l, 0 ≤ ratio epsilon)
    (hproduct : Tendsto (fun epsilon => prior epsilon * ratio epsilon) l (𝓝 0)) :
    Tendsto
      (fun epsilon => outsidePosteriorWeight
        (priorCoreContribution (prior epsilon) 1)
        (priorOutsideContribution (prior epsilon) (ratio epsilon)))
      l (𝓝 0) := by
  have hupper : Tendsto
      (fun epsilon => 2 * (prior epsilon * ratio epsilon)) l (𝓝 0) := by
    simpa using hproduct.const_mul 2
  apply squeeze_zero'
  · filter_upwards [hprior0, hpriorHalf, hratio0] with epsilon hp0 hpHalf hr0
    unfold outsidePosteriorWeight priorCoreContribution priorOutsideContribution
    exact div_nonneg (mul_nonneg hp0 hr0)
      (add_nonneg (mul_nonneg (by linarith) (by norm_num)) (mul_nonneg hp0 hr0))
  · filter_upwards [hprior0, hpriorHalf, hratio0] with epsilon hp0 hpHalf hr0
    exact outsidePosteriorWeight_le_two_mul_prior_mul_ratio hp0 hpHalf hr0
  · simpa [mul_assoc] using hupper

/-! ## Gaussian reciprocal-amplification counterexample -/

/-- Squared separation of the core branch in the minimal Gaussian example.
It shrinks to zero, but only at order `epsilon`, which is wider than the
kernel's order-`epsilon²` squared boundary layer. -/
def amplifiedCoreSeparation (c a epsilon : ℝ) : ℝ :=
  2 * c * a * epsilon

/-- Exact Gaussian likelihood amplification: the core likelihood is the
outside likelihood multiplied by the super-polynomial source-tail factor. -/
theorem coreKernel_eq_sourceTail_mul_outsideKernel
    {c a epsilon : ℝ} (hc : c ≠ 0) (hepsilon : epsilon ≠ 0) :
    posteriorKernelReal c (1 - epsilon)
        (amplifiedCoreSeparation c a epsilon) =
      sourceTail a epsilon * posteriorKernelReal c (1 - epsilon) 0 := by
  unfold amplifiedCoreSeparation sourceTail posteriorKernelReal
  rw [ouPosteriorVariance_one_sub]
  field_simp [hc, hepsilon, Real.pi_ne_zero]
  simp

/-- Despite a source outside mass that is beyond every algebraic order, the
Gaussian-amplified outside posterior weight is exactly `1/(2-prior)`. -/
theorem gaussianAmplifiedPosteriorWeight_formula
    {c a epsilon : ℝ}
    (hc : 0 < c) (hepsilon : 0 < epsilon) :
    outsidePosteriorWeight
        (priorCoreContribution (sourceTail a epsilon)
          (posteriorKernelReal c (1 - epsilon)
            (amplifiedCoreSeparation c a epsilon)))
        (priorOutsideContribution (sourceTail a epsilon)
          (posteriorKernelReal c (1 - epsilon) 0)) =
      (2 - sourceTail a epsilon)⁻¹ := by
  have htail : sourceTail a epsilon ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hk0 : posteriorKernelReal c (1 - epsilon) 0 ≠ 0 := by
    exact ne_of_gt (posteriorKernelReal_pos hc (by linarith))
  have hkernel := coreKernel_eq_sourceTail_mul_outsideKernel
    (ne_of_gt hc) (ne_of_gt hepsilon) (a := a)
  unfold priorCoreContribution priorOutsideContribution outsidePosteriorWeight
  rw [hkernel]
  field_simp [htail, hk0]
  ring

/-- In particular the outside posterior weight stays at least one half for
every positive endpoint gap, although its source mass is super-polynomially
small. -/
theorem gaussianAmplifiedPosteriorWeight_ge_half
    {c a epsilon : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hepsilon : 0 < epsilon) :
    (1 / 2 : ℝ) ≤
      outsidePosteriorWeight
        (priorCoreContribution (sourceTail a epsilon)
          (posteriorKernelReal c (1 - epsilon)
            (amplifiedCoreSeparation c a epsilon)))
        (priorOutsideContribution (sourceTail a epsilon)
          (posteriorKernelReal c (1 - epsilon) 0)) := by
  rw [gaussianAmplifiedPosteriorWeight_formula hc hepsilon]
  have htail0 : 0 < sourceTail a epsilon := Real.exp_pos _
  have htail1 : sourceTail a epsilon < 1 := by
    unfold sourceTail
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos ha) hepsilon
  have hden : 0 < 2 - sourceTail a epsilon := by linarith
  rw [inv_eq_one_div]
  exact (le_div_iff₀ hden).2 (by nlinarith)

end

end VPSP.MultibranchLikelihoodAmplification

#print axioms VPSP.MultibranchLikelihoodAmplification.sourceTail_isLittleO_power_nhdsGT_zero
#print axioms VPSP.MultibranchLikelihoodAmplification.outsidePosteriorWeight_le_priorOdds_mul_ratio
#print axioms VPSP.MultibranchLikelihoodAmplification.outsidePosteriorWeight_tendsto_zero_of_prior_mul_ratio
#print axioms VPSP.MultibranchLikelihoodAmplification.coreKernel_eq_sourceTail_mul_outsideKernel
#print axioms VPSP.MultibranchLikelihoodAmplification.gaussianAmplifiedPosteriorWeight_ge_half
