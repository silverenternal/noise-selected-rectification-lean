import Research.NoiseSelectedRectification.RadialTwistPositiveNoiseVelocity
import Research.NoiseSelectedRectification.OUPosteriorBoundaryLayer

/-!
# A separation gate for the outside posterior branch

This file isolates the quantitative statement needed after the genuine radial
branch test.  A source-tail estimate alone cannot suppress an outside branch.
What does suffice is separation of its contracted centres from the
observation, measured in units of the posterior variance.

The result is deliberately conditional on an almost-everywhere separation
hypothesis.  Establishing that hypothesis for the complete radial core
complement near the terminal layer is a separate geometric/tightness problem.
-/

namespace VPSP.PosteriorSeparationGate

open Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCoreInjectivity
open VPSP.RadialTwistCorePosteriorGate
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.OUPosteriorBoundaryLayer

noncomputable section

/-- The posterior kernel at the smallest permitted squared separation. -/
def separatedKernelUpperBound (c t delta : ℝ) : ENNReal :=
  ENNReal.ofReal (posteriorKernelReal c t delta)

/-- The same scalar profile used as a lower bound when squared separation is
known from above. -/
def nearbyKernelLowerBound (c t q : ℝ) : ENNReal :=
  ENNReal.ofReal (posteriorKernelReal c t q)

/-- Gaussian monotonicity in squared separation, with the variance kept
strictly positive. -/
theorem posteriorAdditiveKernel_le_of_separation
    {c t delta : ℝ} (hc : 0 < c) (ht : t < 1)
    {m z : ℝ × ℝ}
    (hsep : delta ≤ radiusSquared (z - m)) :
    posteriorAdditiveKernel c t m z ≤ separatedKernelUpperBound c t delta := by
  unfold posteriorAdditiveKernel separatedKernelUpperBound
  apply ENNReal.ofReal_le_ofReal
  unfold additiveGaussianKernelReal posteriorKernelReal
  apply mul_le_mul_of_nonneg_left
  · rw [Real.exp_le_exp]
    have hv : 0 < 2 * ouPosteriorVariance c t := by
      exact mul_pos (by norm_num) (ouPosteriorVariance_pos hc ht)
    exact (div_le_div_iff_of_pos_right hv).2 (neg_le_neg hsep)
  · exact (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (ouPosteriorVariance_pos hc ht))).le

/-- Gaussian monotonicity in the reverse direction: a local squared-distance
upper bound gives a pointwise kernel lower bound. -/
theorem nearbyKernelLowerBound_le_posteriorAdditiveKernel
    {c t q : ℝ} (hc : 0 < c) (ht : t < 1)
    {m z : ℝ × ℝ}
    (hnear : radiusSquared (z - m) ≤ q) :
    nearbyKernelLowerBound c t q ≤ posteriorAdditiveKernel c t m z := by
  unfold posteriorAdditiveKernel nearbyKernelLowerBound
  apply ENNReal.ofReal_le_ofReal
  unfold additiveGaussianKernelReal posteriorKernelReal
  apply mul_le_mul_of_nonneg_left
  · rw [Real.exp_le_exp]
    have hv : 0 < 2 * ouPosteriorVariance c t := by
      exact mul_pos (by norm_num) (ouPosteriorVariance_pos hc ht)
    exact (div_le_div_iff_of_pos_right hv).2 (neg_le_neg hnear)
  · exact (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (ouPosteriorVariance_pos hc ht))).le

/-- The contracted outside measure has mass at most one.  This is an exact
probability statement, not a hidden normalization assumption for the
posterior kernel. -/
theorem contractedOutsideMeasure_univ_le_one
    (κ α c t : ℝ) :
    contractedOutsideMeasure κ α c t Set.univ ≤ 1 := by
  unfold contractedOutsideMeasure
  rw [Measure.map_apply
    (measurable_ouContractedInterpolation κ c t) MeasurableSet.univ]
  simp only [preimage_univ, Measure.restrict_apply_univ]
  calc
    standardGaussianMeasure (radialCore κ α)ᶜ ≤
        standardGaussianMeasure Set.univ := measure_mono (subset_univ _)
    _ = 1 := measure_univ

/-- A measurable local source set inside the radial core converts any
pointwise kernel lower bound into a lower bound for the complete core
denominator.  This is the denominator-side counterpart of the outside
separation estimate below. -/
theorem local_mass_mul_kernelLower_le_corePosteriorDenominator
    {κ α c t : ℝ} (z : ℝ × ℝ)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    (hsub : s ⊆ radialCore κ α) (kernelLower : ENNReal)
    (hlower : ∀ x ∈ s,
      kernelLower ≤ posteriorAdditiveKernel c t
        (ouContractedInterpolation κ c t x) z) :
    kernelLower * standardGaussianMeasure s ≤
      corePosteriorDenominator κ α c t z := by
  have hk : Measurable (fun m : ℝ × ℝ =>
      posteriorAdditiveKernel c t m z) := by
    unfold posteriorAdditiveKernel additiveGaussianKernel
      additiveGaussianKernelReal ouPosteriorVariance radiusSquared
    fun_prop
  unfold corePosteriorDenominator contractedCoreMeasure
  rw [lintegral_map hk (measurable_ouContractedInterpolation κ c t)]
  calc
    kernelLower * standardGaussianMeasure s =
        ∫⁻ _x in s, kernelLower ∂standardGaussianMeasure :=
      (setLIntegral_const s kernelLower).symm
    _ ≤ ∫⁻ x in s,
        posteriorAdditiveKernel c t (ouContractedInterpolation κ c t x) z
          ∂standardGaussianMeasure := setLIntegral_mono' hs hlower
    _ ≤ ∫⁻ x in radialCore κ α,
        posteriorAdditiveKernel c t (ouContractedInterpolation κ c t x) z
          ∂standardGaussianMeasure := by
      rw [← lintegral_indicator hs,
        ← lintegral_indicator (measurableSet_radialCore κ α)]
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ s
      · simp [hx, hsub hx]
      · simp [hx]

/-- An almost-everywhere lower separation of all outside contracted centres
gives a sharp scalar upper bound on the entire outside denominator. -/
theorem outsidePosteriorDenominator_le_of_ae_separation
    {κ α c t delta : ℝ} (hc : 0 < c) (ht : t < 1)
    (z : ℝ × ℝ)
    (hsep : ∀ᵐ m ∂contractedOutsideMeasure κ α c t,
      delta ≤ radiusSquared (z - m)) :
    outsidePosteriorDenominator κ α c t z ≤
      separatedKernelUpperBound c t delta := by
  unfold outsidePosteriorDenominator
  calc
    (∫⁻ m, posteriorAdditiveKernel c t m z
        ∂contractedOutsideMeasure κ α c t) ≤
        ∫⁻ _m, separatedKernelUpperBound c t delta
          ∂contractedOutsideMeasure κ α c t :=
      lintegral_mono_ae <| hsep.mono fun m hm =>
        posteriorAdditiveKernel_le_of_separation hc ht hm
    _ = separatedKernelUpperBound c t delta *
        contractedOutsideMeasure κ α c t Set.univ := lintegral_const _
    _ ≤ separatedKernelUpperBound c t delta * 1 :=
      mul_le_mul_right (contractedOutsideMeasure_univ_le_one κ α c t) _
    _ = separatedKernelUpperBound c t delta := mul_one _

end

end VPSP.PosteriorSeparationGate

#print axioms VPSP.PosteriorSeparationGate.posteriorAdditiveKernel_le_of_separation
#print axioms VPSP.PosteriorSeparationGate.nearbyKernelLowerBound_le_posteriorAdditiveKernel
#print axioms VPSP.PosteriorSeparationGate.contractedOutsideMeasure_univ_le_one
#print axioms VPSP.PosteriorSeparationGate.local_mass_mul_kernelLower_le_corePosteriorDenominator
#print axioms VPSP.PosteriorSeparationGate.outsidePosteriorDenominator_le_of_ae_separation
