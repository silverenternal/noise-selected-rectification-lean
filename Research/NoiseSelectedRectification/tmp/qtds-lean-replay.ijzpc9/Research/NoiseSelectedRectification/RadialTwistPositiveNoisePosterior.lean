import Research.NoiseSelectedRectification.RadialTwistOUContractedMap
import Research.NoiseSelectedRectification.PlanarMehlerKernel

/-!
# Positive-noise radial-twist posterior measure layer

The interpolation observation has deterministic centre
`ouContractedInterpolation κ c t x` and additive planar Gaussian variance
`(1-t)²c`.  This module aligns that additive kernel with both Mehler
normalizations, then splits its denominator by the original source core.

No contracted-map inverse or RN density is assumed.  Consequently the core
term remains an integral against a mapped restricted measure, which is the
correct interface for later contracted-core work.
-/

namespace VPSP.RadialTwistPositiveNoisePosterior

open Set MeasureTheory
open scoped ENNReal NNReal
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianRadialTwistProbability
open VPSP.RadialTwistCoreInjectivity
open VPSP.RadialTwistCorePosteriorGate
open VPSP.RadialTwistCorePushforward
open VPSP.RadialTwistOUContractedMap
open VPSP.PlanarMehlerKernel

noncomputable section

/-- Planar Gaussian density with mean `m` and scalar covariance `v I₂`,
relative to Lebesgue measure. -/
def additiveGaussianKernelReal (v : ℝ) (m z : ℝ × ℝ) : ℝ :=
  (2 * Real.pi * v)⁻¹ * Real.exp (-radiusSquared (z - m) / (2 * v))

def additiveGaussianKernel (v : ℝ) (m z : ℝ × ℝ) : ENNReal :=
  ENNReal.ofReal (additiveGaussianKernelReal v m z)

/-- The actual positive-noise posterior kernel, with variance `(1-t)²c`. -/
def posteriorAdditiveKernel (c t : ℝ) (m z : ℝ × ℝ) : ENNReal :=
  additiveGaussianKernel (ouPosteriorVariance c t) m z

/-- Correlation whose Mehler conditional variance equals the posterior
additive variance. -/
def posteriorMehlerCorrelation (c t : ℝ) : ℝ :=
  Real.sqrt (1 - ouPosteriorVariance c t)

theorem posteriorVariance_lt_one {c t : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ouPosteriorVariance c t < 1 := by
  have hscale0 : 0 ≤ 1 - t := by linarith
  have hscale1 : 1 - t ≤ 1 := by linarith
  have hsq := mul_self_le_mul_self hscale0 hscale1
  unfold ouPosteriorVariance
  nlinarith

theorem posteriorMehlerCorrelation_pos {c t : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 < posteriorMehlerCorrelation c t := by
  unfold posteriorMehlerCorrelation
  exact Real.sqrt_pos.2
    (sub_pos.mpr (posteriorVariance_lt_one hc0 hc1 ht0 ht1))

theorem posteriorMehlerCorrelation_lt_one {c t : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    posteriorMehlerCorrelation c t < 1 := by
  have hvlt := posteriorVariance_lt_one hc0 hc1 ht0 ht1
  unfold posteriorMehlerCorrelation
  rw [Real.sqrt_lt (sub_nonneg.mpr hvlt.le)
    (by norm_num : (0 : ℝ) ≤ 1)]
  have hv := ouPosteriorVariance_pos hc0 ht1
  nlinarith

theorem ouVariance_posteriorMehlerCorrelation {c t : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ouVariance (posteriorMehlerCorrelation c t) = ouPosteriorVariance c t := by
  unfold ouVariance posteriorMehlerCorrelation
  rw [Real.sq_sqrt
    (sub_nonneg.mpr (posteriorVariance_lt_one hc0 hc1 ht0 ht1).le)]
  ring

/-- Exact alignment with the Lebesgue-relative Mehler kernel.  The Mehler
source argument is rescaled so its conditional mean equals the arbitrary
posterior centre `m`. -/
theorem posteriorAdditiveKernel_eq_lebesgueMehlerKernel {c t : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (m z : ℝ × ℝ) :
    posteriorAdditiveKernel c t m z =
      lebesgueMehlerKernel (posteriorMehlerCorrelation c t)
        ((posteriorMehlerCorrelation c t)⁻¹ • m) z := by
  unfold posteriorAdditiveKernel additiveGaussianKernel lebesgueMehlerKernel
  congr 1
  unfold additiveGaussianKernelReal lebesgueMehlerKernelReal
  rw [ouVariance_posteriorMehlerCorrelation hc0 hc1 ht0 ht1]
  rw [smul_inv_smul₀ (ne_of_gt
    (posteriorMehlerCorrelation_pos hc0 hc1 ht0 ht1))]

/-- Exact alignment with the Gaussian-relative Mehler normalization. -/
theorem posteriorAdditiveKernel_eq_gaussianMehlerKernel_mul_density {c t : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (m z : ℝ × ℝ) :
    posteriorAdditiveKernel c t m z =
      gaussianMehlerKernel (posteriorMehlerCorrelation c t)
          ((posteriorMehlerCorrelation c t)⁻¹ • m) z *
        standardGaussianDensity z := by
  rw [gaussian_normalization_identity]
  exact posteriorAdditiveKernel_eq_lebesgueMehlerKernel
    hc0 hc1 ht0 ht1 m z

theorem posteriorAdditiveKernel_measurable :
    Measurable (fun p : ℝ × (ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) =>
      posteriorAdditiveKernel p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold posteriorAdditiveKernel additiveGaussianKernel additiveGaussianKernelReal
    ouPosteriorVariance radiusSquared
  fun_prop

theorem posteriorAdditiveKernel_pos {c t : ℝ}
    (hc : 0 < c) (ht : t < 1) (m z : ℝ × ℝ) :
    0 < posteriorAdditiveKernel c t m z := by
  unfold posteriorAdditiveKernel additiveGaussianKernel
  rw [ENNReal.ofReal_pos]
  unfold additiveGaussianKernelReal
  exact mul_pos
    (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (ouPosteriorVariance_pos hc ht)))
    (Real.exp_pos _)

theorem posteriorAdditiveKernel_ne_top (c t : ℝ) (m z : ℝ × ℝ) :
    posteriorAdditiveKernel c t m z ≠ ∞ := ENNReal.ofReal_ne_top

/-- Global kernel upper bound at a fixed positive variance. -/
def posteriorKernelUpperBound (c t : ℝ) : ENNReal :=
  ENNReal.ofReal ((2 * Real.pi * ouPosteriorVariance c t)⁻¹)

theorem posteriorAdditiveKernel_le_upper {c t : ℝ}
    (hc : 0 < c) (ht : t < 1) (m z : ℝ × ℝ) :
    posteriorAdditiveKernel c t m z ≤ posteriorKernelUpperBound c t := by
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_of_le_one_right
  · exact (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (ouPosteriorVariance_pos hc ht))).le
  · rw [Real.exp_le_one_iff]
    have hr : 0 ≤ radiusSquared (z - m) := by
      unfold radiusSquared
      positivity
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr)
      (mul_nonneg (by norm_num) (ouPosteriorVariance_pos hc ht).le)

theorem measurable_ouContractedInterpolation (κ c t : ℝ) :
    Measurable (ouContractedInterpolation κ c t) := by
  have hlinear : Continuous (fun x : ℝ × ℝ =>
      (1 - t) • (ouRetainedScale c • x)) := by fun_prop
  have htwist : Continuous (affineRadialTwist κ) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hasFDerivAt_affineRadialTwist κ x).continuousAt
  unfold ouContractedInterpolation
  exact (hlinear.add (htwist.const_smul t)).measurable

/-- Contracted centres arising from Gaussian source points inside the radial core. -/
def contractedCoreMeasure (κ α c t : ℝ) : Measure (ℝ × ℝ) :=
  Measure.map (ouContractedInterpolation κ c t)
    (standardGaussianMeasure.restrict (radialCore κ α))

/-- Contracted centres arising from complementary source points. -/
def contractedOutsideMeasure (κ α c t : ℝ) : Measure (ℝ × ℝ) :=
  Measure.map (ouContractedInterpolation κ c t)
    (standardGaussianMeasure.restrict (radialCore κ α)ᶜ)

theorem contractedMeasure_decomposition (κ α c t : ℝ) :
    Measure.map (ouContractedInterpolation κ c t) standardGaussianMeasure =
      contractedCoreMeasure κ α c t + contractedOutsideMeasure κ α c t := by
  have hsplit : standardGaussianMeasure.restrict (radialCore κ α) +
      standardGaussianMeasure.restrict (radialCore κ α)ᶜ = standardGaussianMeasure :=
    Measure.restrict_add_restrict_compl (measurableSet_radialCore κ α)
  rw [← hsplit]
  rw [Measure.map_add _ _ (measurable_ouContractedInterpolation κ c t)]
  rfl

def posteriorDenominator (κ c t : ℝ) (z : ℝ × ℝ) : ENNReal :=
  ∫⁻ m, posteriorAdditiveKernel c t m z
    ∂Measure.map (ouContractedInterpolation κ c t) standardGaussianMeasure

def corePosteriorDenominator (κ α c t : ℝ) (z : ℝ × ℝ) : ENNReal :=
  ∫⁻ m, posteriorAdditiveKernel c t m z ∂contractedCoreMeasure κ α c t

def outsidePosteriorDenominator (κ α c t : ℝ) (z : ℝ × ℝ) : ENNReal :=
  ∫⁻ m, posteriorAdditiveKernel c t m z ∂contractedOutsideMeasure κ α c t

/-- Exact denominator split.  The two target-side measures may overlap. -/
theorem posteriorDenominator_decomposition (κ α c t : ℝ) (z : ℝ × ℝ) :
    posteriorDenominator κ c t z =
      corePosteriorDenominator κ α c t z +
        outsidePosteriorDenominator κ α c t z := by
  unfold posteriorDenominator corePosteriorDenominator outsidePosteriorDenominator
  rw [contractedMeasure_decomposition]
  exact lintegral_add_measure _ _ _

theorem corePosteriorDenominator_le_full (κ α c t : ℝ) (z : ℝ × ℝ) :
    corePosteriorDenominator κ α c t z ≤ posteriorDenominator κ c t z := by
  rw [posteriorDenominator_decomposition κ α c t z]
  exact le_add_right le_rfl

theorem outsidePosteriorDenominator_le_full (κ α c t : ℝ) (z : ℝ × ℝ) :
    outsidePosteriorDenominator κ α c t z ≤ posteriorDenominator κ c t z := by
  rw [posteriorDenominator_decomposition κ α c t z]
  exact le_add_left le_rfl

/-- At every fixed positive noise level before `t=1`, the full denominator is
strictly positive.  This is pointwise and not endpoint-uniform. -/
theorem posteriorDenominator_pos {κ c t : ℝ}
    (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    0 < posteriorDenominator κ c t z := by
  unfold posteriorDenominator
  rw [lintegral_pos_iff_support]
  · have hsupp : Function.support (fun m => posteriorAdditiveKernel c t m z) =
        Set.univ := by
      exact Set.eq_univ_of_forall fun m =>
        ne_of_gt (posteriorAdditiveKernel_pos hc ht m z)
    rw [hsupp]
    rw [Measure.map_apply
      (measurable_ouContractedInterpolation κ c t) MeasurableSet.univ]
    simp
  · unfold posteriorAdditiveKernel additiveGaussianKernel additiveGaussianKernelReal
      ouPosteriorVariance radiusSquared
    fun_prop

/-- The Gaussian prefactor bounds the full denominator at every fixed
positive noise level, proving finiteness without assuming kernel normalization. -/
theorem posteriorDenominator_lt_top {κ c t : ℝ}
    (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    posteriorDenominator κ c t z < ∞ := by
  unfold posteriorDenominator
  calc
    (∫⁻ m, posteriorAdditiveKernel c t m z
      ∂Measure.map (ouContractedInterpolation κ c t) standardGaussianMeasure) ≤
        ∫⁻ _m, posteriorKernelUpperBound c t
          ∂Measure.map (ouContractedInterpolation κ c t) standardGaussianMeasure :=
      lintegral_mono fun m => posteriorAdditiveKernel_le_upper hc ht m z
    _ = posteriorKernelUpperBound c t := by
      rw [lintegral_const]
      rw [Measure.map_apply
        (measurable_ouContractedInterpolation κ c t) MeasurableSet.univ]
      simp
    _ < ∞ := ENNReal.ofReal_ne_top.lt_top

theorem corePosteriorDenominator_lt_top {κ α c t : ℝ}
    (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    corePosteriorDenominator κ α c t z < ∞ :=
  (corePosteriorDenominator_le_full κ α c t z).trans_lt
    (posteriorDenominator_lt_top hc ht z)

theorem outsidePosteriorDenominator_lt_top {κ α c t : ℝ}
    (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    outsidePosteriorDenominator κ α c t z < ∞ :=
  (outsidePosteriorDenominator_le_full κ α c t z).trans_lt
    (posteriorDenominator_lt_top hc ht z)

end

end VPSP.RadialTwistPositiveNoisePosterior

#print axioms VPSP.RadialTwistPositiveNoisePosterior.posteriorAdditiveKernel_eq_lebesgueMehlerKernel
#print axioms VPSP.RadialTwistPositiveNoisePosterior.posteriorAdditiveKernel_eq_gaussianMehlerKernel_mul_density
#print axioms VPSP.RadialTwistPositiveNoisePosterior.posteriorDenominator_decomposition
#print axioms VPSP.RadialTwistPositiveNoisePosterior.posteriorDenominator_pos
#print axioms VPSP.RadialTwistPositiveNoisePosterior.posteriorDenominator_lt_top
