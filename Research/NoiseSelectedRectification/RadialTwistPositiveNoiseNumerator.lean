import Research.NoiseSelectedRectification.RadialTwistPositiveNoisePosterior
import Research.NoiseSelectedRectification.GaussianRadialTwistFlow

/-!
# Positive-noise radial-twist vector numerator

This module defines the actual vector-valued posterior numerator as a Bochner
integral against the source Gaussian.  At fixed `c > 0`, `t < 1`, and `z`,
the integrand is strongly measurable and integrable.  The proof uses the
fixed-parameter Gaussian-kernel upper bound, radial preservation of Euclidean
energy, the product-norm bridge, and the existing Gaussian `L²` moment.

The numerator is split exactly over the original radial core and its
complement.  No endpoint-uniform estimate or generator identification is
made.
-/

namespace VPSP.RadialTwistPositiveNoiseNumerator

open Set MeasureTheory
open scoped ENNReal NNReal
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianRadialTwistFlow
open VPSP.RadialTwistCoreInjectivity
open VPSP.RadialTwistCorePosteriorGate
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.PlanarEnergyNormBridge

noncomputable section

/-- The true vector numerator integrand
`K_(c,t)(G_(c,t)(x),z) • ((T(x)-z)/(1-t))`. -/
def posteriorNumeratorIntegrand (κ c t : ℝ) (z x : ℝ × ℝ) : ℝ × ℝ :=
  additiveGaussianKernelReal (ouPosteriorVariance c t)
      (ouContractedInterpolation κ c t x) z •
    ((1 - t)⁻¹ • (affineRadialTwist κ x - z))

def posteriorNumerator (κ c t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ∫ x, posteriorNumeratorIntegrand κ c t z x ∂standardGaussianMeasure

def corePosteriorNumerator (κ α c t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ∫ x, posteriorNumeratorIntegrand κ c t z x
    ∂standardGaussianMeasure.restrict (radialCore κ α)

def outsidePosteriorNumerator (κ α c t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ∫ x, posteriorNumeratorIntegrand κ c t z x
    ∂standardGaussianMeasure.restrict (radialCore κ α)ᶜ

theorem continuous_affineRadialTwist (κ : ℝ) :
    Continuous (affineRadialTwist κ) :=
  continuous_iff_continuousAt.mpr fun x =>
    (hasFDerivAt_affineRadialTwist κ x).continuousAt

theorem continuous_ouContractedInterpolation (κ c t : ℝ) :
    Continuous (ouContractedInterpolation κ c t) := by
  have hlinear : Continuous (fun x : ℝ × ℝ =>
      (1 - t) • (ouRetainedScale c • x)) := by fun_prop
  unfold ouContractedInterpolation
  exact hlinear.add ((continuous_affineRadialTwist κ).const_smul t)

theorem posteriorNumeratorIntegrand_continuous (κ c t : ℝ) (z : ℝ × ℝ) :
    Continuous (posteriorNumeratorIntegrand κ c t z) := by
  have hkernelBase : Continuous (fun m : ℝ × ℝ =>
      additiveGaussianKernelReal (ouPosteriorVariance c t) m z) := by
    unfold additiveGaussianKernelReal ouPosteriorVariance radiusSquared
    fun_prop
  have hkernel := hkernelBase.comp (continuous_ouContractedInterpolation κ c t)
  have hz : Continuous (fun _x : ℝ × ℝ => z) := continuous_const
  have hdisplacement : Continuous (fun x : ℝ × ℝ =>
      (1 - t)⁻¹ • (affineRadialTwist κ x - z)) :=
    ((continuous_affineRadialTwist κ).sub hz).const_smul ((1 - t)⁻¹)
  unfold posteriorNumeratorIntegrand
  exact hkernel.smul hdisplacement

theorem posteriorNumeratorIntegrand_stronglyMeasurable
    (κ c t : ℝ) (z : ℝ × ℝ) :
    StronglyMeasurable (posteriorNumeratorIntegrand κ c t z) :=
  (posteriorNumeratorIntegrand_continuous κ c t z).stronglyMeasurable

/-- The radial twist preserves Euclidean radius, but Mathlib's product norm
is the max norm.  This theorem makes the required norm conversion explicit. -/
theorem norm_affineRadialTwist_le_two (κ : ℝ) (x : ℝ × ℝ) :
    ‖affineRadialTwist κ x‖ ≤ 2 * ‖x‖ := by
  have hlower := productNormSq_le_radiusSquared (affineRadialTwist κ x)
  have hradius : radiusSquared (affineRadialTwist κ x) = radiusSquared x := by
    unfold affineRadialTwist
    exact radiusSquared_radialTwist _ _
  have hupper := radiusSquared_le_two_productNormSq x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp
  calc
    ‖affineRadialTwist κ x‖ ^ 2 ≤ radiusSquared (affineRadialTwist κ x) := hlower
    _ = radiusSquared x := hradius
    _ ≤ 2 * ‖x‖ ^ 2 := hupper
    _ ≤ (2 * ‖x‖) ^ 2 := by nlinarith [sq_nonneg ‖x‖]

/-- Fixed-parameter scalar multiplying the Gaussian first-moment majorant. -/
def numeratorMajorantConstant (c t : ℝ) : ℝ :=
  (2 * Real.pi * ouPosteriorVariance c t)⁻¹ * |(1 - t)⁻¹|

theorem posteriorNumeratorIntegrand_norm_le {κ c t : ℝ}
    (hc : 0 < c) (ht : t < 1) (z x : ℝ × ℝ) :
    ‖posteriorNumeratorIntegrand κ c t z x‖ ≤
      numeratorMajorantConstant c t * (2 * ‖x‖ + ‖z‖) := by
  have hv := ouPosteriorVariance_pos hc ht
  let M : ℝ := (2 * Real.pi * ouPosteriorVariance c t)⁻¹
  have hM : 0 ≤ M := (inv_pos.mpr
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) hv)).le
  have hkernel0 : 0 ≤ additiveGaussianKernelReal (ouPosteriorVariance c t)
      (ouContractedInterpolation κ c t x) z := by
    unfold additiveGaussianKernelReal
    exact mul_nonneg hM (Real.exp_pos _).le
  have hkernel : additiveGaussianKernelReal (ouPosteriorVariance c t)
      (ouContractedInterpolation κ c t x) z ≤ M := by
    unfold additiveGaussianKernelReal
    apply mul_le_of_le_one_right hM
    rw [Real.exp_le_one_iff]
    have hr : 0 ≤ radiusSquared
        (z - ouContractedInterpolation κ c t x) := by
      unfold radiusSquared
      positivity
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr)
      (mul_nonneg (by norm_num) hv.le)
  have hdisplacement : ‖affineRadialTwist κ x - z‖ ≤ 2 * ‖x‖ + ‖z‖ :=
    (norm_sub_le _ _).trans
      (add_le_add (norm_affineRadialTwist_le_two κ x) le_rfl)
  unfold posteriorNumeratorIntegrand numeratorMajorantConstant
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hkernel0]
  change additiveGaussianKernelReal (ouPosteriorVariance c t)
      (ouContractedInterpolation κ c t x) z *
        (|(1 - t)⁻¹| * ‖affineRadialTwist κ x - z‖) ≤
    (M * |(1 - t)⁻¹|) * (2 * ‖x‖ + ‖z‖)
  calc
    additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t x) z *
          (|(1 - t)⁻¹| * ‖affineRadialTwist κ x - z‖) ≤
        M * (|(1 - t)⁻¹| * (2 * ‖x‖ + ‖z‖)) := by
      gcongr
    _ = (M * |(1 - t)⁻¹|) * (2 * ‖x‖ + ‖z‖) := by ring

/-- Fixed-parameter Bochner integrability.  The constant may diverge as
`t → 1`; no uniform estimate is encoded. -/
theorem posteriorNumeratorIntegrand_integrable {κ c t : ℝ}
    (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    Integrable (posteriorNumeratorIntegrand κ c t z)
      standardGaussianMeasure := by
  have hid : Integrable (id : ℝ × ℝ → ℝ × ℝ) standardGaussianMeasure :=
    position_memLp_two.integrable (by norm_num)
  have hnorm : Integrable (fun x : ℝ × ℝ => ‖x‖)
      standardGaussianMeasure := hid.norm
  have hmajorant : Integrable (fun x : ℝ × ℝ =>
      numeratorMajorantConstant c t * (2 * ‖x‖ + ‖z‖))
      standardGaussianMeasure :=
    ((hnorm.const_mul 2).add (integrable_const ‖z‖)).const_mul _
  apply hmajorant.mono'
  · exact (posteriorNumeratorIntegrand_stronglyMeasurable
      κ c t z).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x =>
      posteriorNumeratorIntegrand_norm_le hc ht z x

theorem corePosteriorNumeratorIntegrand_integrable {κ α c t : ℝ}
    (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    Integrable (posteriorNumeratorIntegrand κ c t z)
      (standardGaussianMeasure.restrict (radialCore κ α)) :=
  (posteriorNumeratorIntegrand_integrable hc ht z).restrict

theorem outsidePosteriorNumeratorIntegrand_integrable {κ α c t : ℝ}
    (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    Integrable (posteriorNumeratorIntegrand κ c t z)
      (standardGaussianMeasure.restrict (radialCore κ α)ᶜ) :=
  (posteriorNumeratorIntegrand_integrable hc ht z).restrict

/-- Exact Bochner-integral split over the source core and its complement. -/
theorem posteriorNumerator_decomposition {κ α c t : ℝ}
    (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    posteriorNumerator κ c t z =
      corePosteriorNumerator κ α c t z +
        outsidePosteriorNumerator κ α c t z := by
  have hsplit : standardGaussianMeasure.restrict (radialCore κ α) +
      standardGaussianMeasure.restrict (radialCore κ α)ᶜ =
        standardGaussianMeasure :=
    Measure.restrict_add_restrict_compl (measurableSet_radialCore κ α)
  change (∫ x, posteriorNumeratorIntegrand κ c t z x
      ∂standardGaussianMeasure) =
    (∫ x, posteriorNumeratorIntegrand κ c t z x
      ∂standardGaussianMeasure.restrict (radialCore κ α)) +
    ∫ x, posteriorNumeratorIntegrand κ c t z x
      ∂standardGaussianMeasure.restrict (radialCore κ α)ᶜ
  calc
    (∫ x, posteriorNumeratorIntegrand κ c t z x ∂standardGaussianMeasure) =
        ∫ x, posteriorNumeratorIntegrand κ c t z x
          ∂(standardGaussianMeasure.restrict (radialCore κ α) +
            standardGaussianMeasure.restrict (radialCore κ α)ᶜ) := by rw [hsplit]
    _ = _ := integral_add_measure
      (posteriorNumeratorIntegrand_integrable hc ht z).restrict
      (posteriorNumeratorIntegrand_integrable hc ht z).restrict

end

end VPSP.RadialTwistPositiveNoiseNumerator

#print axioms VPSP.RadialTwistPositiveNoiseNumerator.posteriorNumeratorIntegrand_stronglyMeasurable
#print axioms VPSP.RadialTwistPositiveNoiseNumerator.norm_affineRadialTwist_le_two
#print axioms VPSP.RadialTwistPositiveNoiseNumerator.posteriorNumeratorIntegrand_integrable
#print axioms VPSP.RadialTwistPositiveNoiseNumerator.posteriorNumerator_decomposition
