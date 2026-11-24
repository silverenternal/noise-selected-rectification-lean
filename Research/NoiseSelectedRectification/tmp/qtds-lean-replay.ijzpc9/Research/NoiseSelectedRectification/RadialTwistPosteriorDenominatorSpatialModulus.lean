import Research.NoiseSelectedRectification.RadialTwistPosteriorSpatialModulus

/-!
# Local spatial modulus of the full posterior denominator

This file passes the observation-variable Gaussian-kernel estimate through
the *actual* mapped Gaussian source measure.  The `ENNReal` denominator is
first identified with a finite real Bochner integral; only then is the local
modulus integrated.  The resulting constant retains the first product-norm
moment of the source Gaussian and is valid on a fixed observation ball.

No global spatial Lipschitz constant and no endpoint-uniform estimate is
asserted.
-/

namespace VPSP.RadialTwistPosteriorDenominatorSpatialModulus

open Set MeasureTheory
open scoped ENNReal
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianRadialTwistFlow
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistPosteriorSpatialModulus

noncomputable section

/-- The finite first product-norm moment used by the denominator modulus. -/
def standardGaussianProductNormFirstMoment : ℝ :=
  ∫ x : ℝ × ℝ, ‖x‖ ∂standardGaussianMeasure

theorem integrable_standardGaussian_productNorm :
    Integrable (fun x : ℝ × ℝ => ‖x‖) standardGaussianMeasure :=
  (position_memLp_two.integrable (by norm_num)).norm

theorem standardGaussianProductNormFirstMoment_nonneg :
    0 ≤ standardGaussianProductNormFirstMoment := by
  unfold standardGaussianProductNormFirstMoment
  exact integral_nonneg fun _ => norm_nonneg _

theorem abs_ouRetainedScale_le_one {c : ℝ} (hc : 0 ≤ c) :
    |ouRetainedScale c| ≤ 1 := by
  unfold ouRetainedScale
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_one.mpr (by linarith)

/-- The contracted centre has at most linear growth under the physical
assumption `c ≥ 0`; no bound on `κ` is needed because the radial twist has
linear product-norm growth. -/
theorem norm_ouContractedInterpolation_le
    {c : ℝ} (hc : 0 ≤ c) (κ t : ℝ) (x : ℝ × ℝ) :
    ‖ouContractedInterpolation κ c t x‖ ≤
      (|1 - t| + 2 * |t|) * ‖x‖ := by
  have hs := abs_ouRetainedScale_le_one hc
  have htwist := norm_affineRadialTwist_le_two κ x
  have hsx : |ouRetainedScale c| * ‖x‖ ≤ ‖x‖ := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hs (norm_nonneg x)
  unfold ouContractedInterpolation
  calc
    ‖(1 - t) • (ouRetainedScale c • x) + t • affineRadialTwist κ x‖ ≤
        ‖(1 - t) • (ouRetainedScale c • x)‖ +
          ‖t • affineRadialTwist κ x‖ := norm_add_le _ _
    _ = |1 - t| * (|ouRetainedScale c| * ‖x‖) +
          |t| * ‖affineRadialTwist κ x‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ |1 - t| * ‖x‖ + |t| * (2 * ‖x‖) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hsx (abs_nonneg _))
        (mul_le_mul_of_nonneg_left htwist (abs_nonneg _))
    _ = (|1 - t| + 2 * |t|) * ‖x‖ := by ring

theorem additiveGaussianKernelReal_nonneg {v : ℝ} (hv : 0 < v)
    (m z : ℝ × ℝ) :
    0 ≤ additiveGaussianKernelReal v m z := by
  unfold additiveGaussianKernelReal
  exact mul_nonneg
    (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv)).le
    (Real.exp_pos _).le

theorem additiveGaussianKernelReal_le_prefactor {v : ℝ} (hv : 0 < v)
    (m z : ℝ × ℝ) :
    additiveGaussianKernelReal v m z ≤ (2 * Real.pi * v)⁻¹ := by
  have hpre : 0 ≤ (2 * Real.pi * v)⁻¹ :=
    (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv)).le
  unfold additiveGaussianKernelReal
  apply mul_le_of_le_one_right hpre
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by unfold radiusSquared; positivity))
    (mul_nonneg (by norm_num) hv.le)

theorem additiveGaussianKernelReal_integrable_source {v : ℝ} (hv : 0 < v)
    (κ c t : ℝ) (z : ℝ × ℝ) :
    Integrable (fun x => additiveGaussianKernelReal v
      (ouContractedInterpolation κ c t x) z) standardGaussianMeasure := by
  have hmajorant : Integrable
      (fun _x : ℝ × ℝ => (2 * Real.pi * v)⁻¹)
      standardGaussianMeasure := integrable_const _
  apply hmajorant.mono'
  · have hcontinuous : Continuous (fun x : ℝ × ℝ =>
        additiveGaussianKernelReal v
          (ouContractedInterpolation κ c t x) z) := by
      have hkernel : Continuous (fun m : ℝ × ℝ =>
          additiveGaussianKernelReal v m z) := by
        unfold additiveGaussianKernelReal radiusSquared
        fun_prop
      exact hkernel.comp (continuous_ouContractedInterpolation κ c t)
    exact hcontinuous.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (additiveGaussianKernelReal_nonneg hv _ _)]
      exact additiveGaussianKernelReal_le_prefactor hv _ _

/-- Exact bridge from the finite `ENNReal` likelihood integral to the real
source-space integral.  Both the `toReal` finiteness condition and the map
of the genuine contracted interpolation are discharged explicitly. -/
theorem posteriorDenominatorReal_eq_source_integral
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    posteriorDenominatorReal κ c t z =
      ∫ x, additiveGaussianKernelReal (ouPosteriorVariance c t)
        (ouContractedInterpolation κ c t x) z ∂standardGaussianMeasure := by
  let μc : Measure (ℝ × ℝ) :=
    Measure.map (ouContractedInterpolation κ c t) standardGaussianMeasure
  have hmeas : AEMeasurable
      (fun m : ℝ × ℝ => posteriorAdditiveKernel c t m z) μc := by
    apply Measurable.aemeasurable
    unfold posteriorAdditiveKernel additiveGaussianKernel
      additiveGaussianKernelReal ouPosteriorVariance radiusSquared
    fun_prop
  have hfinite : ∀ᵐ m ∂μc, posteriorAdditiveKernel c t m z < ∞ :=
    Filter.Eventually.of_forall fun m =>
      (posteriorAdditiveKernel_ne_top c t m z).lt_top
  have htoReal := integral_toReal hmeas hfinite
  have hv := ouPosteriorVariance_pos hc ht
  have hpointwise : ∀ m : ℝ × ℝ,
      (posteriorAdditiveKernel c t m z).toReal =
        additiveGaussianKernelReal (ouPosteriorVariance c t) m z := by
    intro m
    unfold posteriorAdditiveKernel additiveGaussianKernel
    exact ENNReal.toReal_ofReal
      (additiveGaussianKernelReal_nonneg hv m z)
  have hstrong : AEStronglyMeasurable
      (fun m : ℝ × ℝ => additiveGaussianKernelReal
        (ouPosteriorVariance c t) m z) μc := by
    have hcontinuous : Continuous (fun m : ℝ × ℝ =>
        additiveGaussianKernelReal (ouPosteriorVariance c t) m z) := by
      unfold additiveGaussianKernelReal ouPosteriorVariance radiusSquared
      fun_prop
    exact hcontinuous.aestronglyMeasurable
  unfold posteriorDenominatorReal posteriorDenominator
  change (∫⁻ m, posteriorAdditiveKernel c t m z ∂μc).toReal = _
  rw [← htoReal]
  calc
    (∫ m, (posteriorAdditiveKernel c t m z).toReal ∂μc) =
        ∫ m, additiveGaussianKernelReal
          (ouPosteriorVariance c t) m z ∂μc := by
      exact integral_congr_ae (Filter.Eventually.of_forall hpointwise)
    _ = ∫ x, additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t x) z
          ∂standardGaussianMeasure := by
      exact integral_map
        (measurable_ouContractedInterpolation κ c t).aemeasurable hstrong

/-- Explicit local constant after integrating the centre dependence through
the source Gaussian. -/
def posteriorDenominatorSpatialConstant (c t R : ℝ) : ℝ :=
  (2 * Real.pi * ouPosteriorVariance c t)⁻¹ *
    (2 / ouPosteriorVariance c t) *
    (R + (|1 - t| + 2 * |t|) * standardGaussianProductNormFirstMoment)

/-- The full, finite posterior denominator is locally Lipschitz in the
observation variable on every fixed product-norm ball.  The constant is
explicit in the positive variance and the true Gaussian first moment. -/
theorem abs_posteriorDenominatorReal_sub_le
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1)
    {z w : ℝ × ℝ} {R : ℝ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    |posteriorDenominatorReal κ c t z -
        posteriorDenominatorReal κ c t w| ≤
      posteriorDenominatorSpatialConstant c t R * ‖z - w‖ := by
  let v := ouPosteriorVariance c t
  let B := |1 - t| + 2 * |t|
  let C := (2 * Real.pi * v)⁻¹ * (2 / v)
  have hv : 0 < v := ouPosteriorVariance_pos hc ht
  have hc0 : 0 ≤ c := hc.le
  have hC : 0 ≤ C := mul_nonneg
    (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv)).le
    (div_nonneg (by norm_num) hv.le)
  have hB : 0 ≤ B := add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _))
  have hR : 0 ≤ R := le_trans (norm_nonneg z) hz
  have hnormInt := integrable_standardGaussian_productNorm
  have hmajorant : Integrable (fun x : ℝ × ℝ =>
      C * (R + B * ‖x‖) * ‖z - w‖) standardGaussianMeasure :=
    (((integrable_const R).add (hnormInt.const_mul B)).const_mul C).mul_const _
  have hfz := additiveGaussianKernelReal_integrable_source hv κ c t z
  have hfw := additiveGaussianKernelReal_integrable_source hv κ c t w
  rw [posteriorDenominatorReal_eq_source_integral hc ht z,
    posteriorDenominatorReal_eq_source_integral hc ht w,
    ← integral_sub hfz hfw]
  calc
    |∫ x, additiveGaussianKernelReal v
          (ouContractedInterpolation κ c t x) z -
        additiveGaussianKernelReal v
          (ouContractedInterpolation κ c t x) w
        ∂standardGaussianMeasure| ≤
        ∫ x, |additiveGaussianKernelReal v
            (ouContractedInterpolation κ c t x) z -
          additiveGaussianKernelReal v
            (ouContractedInterpolation κ c t x) w|
          ∂standardGaussianMeasure := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun x => additiveGaussianKernelReal v
            (ouContractedInterpolation κ c t x) z -
          additiveGaussianKernelReal v
            (ouContractedInterpolation κ c t x) w)
    _ ≤ ∫ x, C * (R + B * ‖x‖) * ‖z - w‖
          ∂standardGaussianMeasure := by
      apply integral_mono (hfz.sub hfw).norm hmajorant
      intro x
      have hkernel := abs_additiveGaussianKernelReal_sub_le hv hz hw
        (m := ouContractedInterpolation κ c t x)
      have hcenter := norm_ouContractedInterpolation_le hc0 κ t x
      calc
        |additiveGaussianKernelReal v
              (ouContractedInterpolation κ c t x) z -
            additiveGaussianKernelReal v
              (ouContractedInterpolation κ c t x) w| ≤
            C * (R + ‖ouContractedInterpolation κ c t x‖) * ‖z - w‖ := by
          simpa [C] using hkernel
        _ ≤ C * (R + B * ‖x‖) * ‖z - w‖ := by
          gcongr
    _ = posteriorDenominatorSpatialConstant c t R * ‖z - w‖ := by
      rw [integral_mul_const, integral_const_mul]
      rw [integral_add (integrable_const R) (hnormInt.const_mul B)]
      rw [integral_const, integral_const_mul]
      simp only [probReal_univ, one_smul]
      rfl

end

end VPSP.RadialTwistPosteriorDenominatorSpatialModulus

#print axioms VPSP.RadialTwistPosteriorDenominatorSpatialModulus.posteriorDenominatorReal_eq_source_integral
#print axioms VPSP.RadialTwistPosteriorDenominatorSpatialModulus.abs_posteriorDenominatorReal_sub_le
