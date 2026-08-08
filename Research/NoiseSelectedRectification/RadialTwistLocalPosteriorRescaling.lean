import Research.NoiseSelectedRectification.TranslatedDilatedIntegral
import Research.NoiseSelectedRectification.RadialTwistLocalCoreNumerator
import Research.NoiseSelectedRectification.RadialTwistLocalPosteriorProfile
import Research.NoiseSelectedRectification.RadialTwistBoundaryLayerKernelProfile

/-!
# Exact local posterior rescaling

This module rewrites the genuine local denominator and numerator on the fixed
boundary-layer chart `x = x0 + epsilon xi`.  The two-dimensional Jacobian and
the singular Gaussian kernel height cancel exactly.  Consequently the local
posterior quotient is represented by a nonsingular weighted integral over
the symmetric `xiBox`; no point-mass approximation is used.
-/

namespace VPSP.RadialTwistLocalPosteriorRescaling

open Set MeasureTheory Filter Topology
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistLocalCoreNumerator
open VPSP.RadialTwistLocalPosteriorProfile
open VPSP.RadialTwistBoundaryLayerKernelProfile
open VPSP.TranslatedDilatedGaussianMass
open VPSP.TranslatedDilatedIntegral
open VPSP.OUPosteriorBoundaryLayer

noncomputable section

/-- The base (direction-independent) terminal drift selected after the odd
linearized response cancels. -/
def terminalBaseDrift (κ c : ℝ) (x0 : ℝ × ℝ) : ℝ × ℝ :=
  affineRadialTwist κ x0 - ouRetainedScale c • x0

/-- Area-rescaled true posterior kernel on the source boundary-layer chart. -/
def localBoundaryLayerKernel
    (κ c ε : ℝ) (x0 ξ : ℝ × ℝ) : ℝ :=
  ε ^ 2 * additiveGaussianKernelReal (ouPosteriorVariance c (1 - ε))
    (ouContractedInterpolation κ c (1 - ε) (x0 + ε • ξ))
    (ouContractedInterpolation κ c (1 - ε) x0)

/-- Source density times the nonsingular local kernel. -/
def localBoundaryLayerWeight
    (κ c ε : ℝ) (x0 ξ : ℝ × ℝ) : ℝ :=
  (standardGaussianDensity (x0 + ε • ξ)).toReal *
    localBoundaryLayerKernel κ c ε x0 ξ

/-- The actual local denominator before rescaling. -/
def localCorePosteriorDenominatorReal
    (κ c ε : ℝ) (x0 : ℝ × ℝ) (R : ℝ) : ℝ :=
  ∫ x in localBox x0 ε R,
    additiveGaussianKernelReal (ouPosteriorVariance c (1 - ε))
      (ouContractedInterpolation κ c (1 - ε) x)
      (ouContractedInterpolation κ c (1 - ε) x0)
    ∂standardGaussianMeasure

/-- Fixed-chart form of the local denominator. -/
def rescaledLocalCorePosteriorDenominator
    (κ c ε : ℝ) (x0 : ℝ × ℝ) (R : ℝ) : ℝ :=
  ∫ ξ in xiBox R, localBoundaryLayerWeight κ c ε x0 ξ ∂volume

/-- Fixed-chart form of the local numerator. -/
def rescaledLocalCorePosteriorNumerator
    (κ c ε : ℝ) (x0 : ℝ × ℝ) (R : ℝ) : ℝ × ℝ :=
  ∫ ξ in xiBox R,
    localBoundaryLayerWeight κ c ε x0 ξ •
      normalizedTargetResponse κ c ε x0 ξ ∂volume

/-- The kernel definition agrees exactly with the scalar profile used by the
boundary-layer theorem. -/
theorem localBoundaryLayerKernel_eq_posteriorKernel
    (κ c ε : ℝ) (x0 ξ : ℝ × ℝ) :
    localBoundaryLayerKernel κ c ε x0 ξ =
      ε ^ 2 * posteriorKernelReal c (1 - ε)
        (radiusSquared (boundaryLayerCentreDisplacement κ c ε x0 ξ)) := by
  unfold localBoundaryLayerKernel additiveGaussianKernelReal posteriorKernelReal
  have hradius :
      radiusSquared
          (ouContractedInterpolation κ c (1 - ε) x0 -
            ouContractedInterpolation κ c (1 - ε) (x0 + ε • ξ)) =
        radiusSquared
          (ouContractedInterpolation κ c (1 - ε) (x0 + ε • ξ) -
            ouContractedInterpolation κ c (1 - ε) x0) := by
    rw [show
      ouContractedInterpolation κ c (1 - ε) x0 -
          ouContractedInterpolation κ c (1 - ε) (x0 + ε • ξ) =
        -(ouContractedInterpolation κ c (1 - ε) (x0 + ε • ξ) -
          ouContractedInterpolation κ c (1 - ε) x0) by abel]
    simp [radiusSquared]
    ring
  rw [hradius]
  rfl

/-- The actual local denominator equals its nonsingular fixed-chart form. -/
theorem localCorePosteriorDenominatorReal_eq_rescaled
    {ε : ℝ} (hε : 0 < ε) (κ c : ℝ) (x0 : ℝ × ℝ) (R : ℝ) :
    localCorePosteriorDenominatorReal κ c ε x0 R =
      rescaledLocalCorePosteriorDenominator κ c ε x0 R := by
  unfold localCorePosteriorDenominatorReal
  rw [integral_localBox_standardGaussian_eq_smul _ hε x0 R]
  simp only [smul_eq_mul]
  rw [← integral_const_mul]
  unfold rescaledLocalCorePosteriorDenominator
  apply setIntegral_congr_fun (by
    exact measurableSet_Icc.prod measurableSet_Icc)
  intro ξ _
  simp only [localBoundaryLayerWeight, localBoundaryLayerKernel]
  ring

/-- The actual local Bochner numerator equals its nonsingular fixed-chart
form. -/
theorem localCorePosteriorNumerator_eq_rescaled
    {ε : ℝ} (hε : 0 < ε) (κ c : ℝ) (x0 : ℝ × ℝ) (R : ℝ) :
    localCorePosteriorNumerator κ c (1 - ε) x0 R =
      rescaledLocalCorePosteriorNumerator κ c ε x0 R := by
  have hgap : 1 - (1 - ε) = ε := by ring
  unfold localCorePosteriorNumerator
  rw [hgap]
  rw [integral_localBox_standardGaussian_eq_smul _ hε x0 R]
  rw [← integral_smul]
  unfold rescaledLocalCorePosteriorNumerator
  apply setIntegral_congr_fun (by
    exact measurableSet_Icc.prod measurableSet_Icc)
  intro ξ _
  unfold posteriorNumeratorIntegrand localBoundaryLayerWeight
    localBoundaryLayerKernel normalizedTargetResponse
  simp only [hgap, smul_smul]
  congr 1
  ring

theorem continuous_standardGaussianDensity_toReal_comp
    (x0 : ℝ × ℝ) (ε : ℝ) :
    Continuous (fun ξ : ℝ × ℝ =>
      (standardGaussianDensity (x0 + ε • ξ)).toReal) := by
  have heq : (fun ξ : ℝ × ℝ =>
      (standardGaussianDensity (x0 + ε • ξ)).toReal) =
      (fun ξ : ℝ × ℝ => (2 * Real.pi)⁻¹ *
        Real.exp (-(radiusSquared (x0 + ε • ξ)) / 2)) := by
    funext ξ
    unfold standardGaussianDensity
    rw [ENNReal.toReal_ofReal]
    positivity
  rw [heq]
  unfold radiusSquared
  fun_prop

theorem continuous_localBoundaryLayerWeight
    (κ c ε : ℝ) (x0 : ℝ × ℝ) :
    Continuous (localBoundaryLayerWeight κ c ε x0) := by
  unfold localBoundaryLayerWeight localBoundaryLayerKernel
  apply (continuous_standardGaussianDensity_toReal_comp x0 ε).mul
  unfold additiveGaussianKernelReal ouPosteriorVariance
    ouContractedInterpolation radiusSquared affineRadialTwist radialTwist
    affineProfile
  simp only [radiusSquared]
  fun_prop

theorem continuous_affineRadialTwistDifferenceQuotient
    (κ ε : ℝ) (x0 : ℝ × ℝ) :
    Continuous (affineRadialTwistDifferenceQuotient κ ε x0) := by
  unfold affineRadialTwistDifferenceQuotient
  exact (((continuous_affineRadialTwist κ).comp
    (by fun_prop : Continuous (fun ξ : ℝ × ℝ => x0 + ε • ξ))).sub
      continuous_const).const_smul ε⁻¹

/-- Exact centred form: subtracting the base drift leaves only the nonlinear
target secant.  This is the quantity whose limiting oddness must be proved. -/
theorem rescaledLocalCorePosteriorNumerator_sub_base
    {ε : ℝ} (hε : ε ≠ 0) (κ c : ℝ) (x0 : ℝ × ℝ) (R : ℝ) :
    rescaledLocalCorePosteriorNumerator κ c ε x0 R -
        rescaledLocalCorePosteriorDenominator κ c ε x0 R •
          terminalBaseDrift κ c x0 =
      ∫ ξ in xiBox R,
        localBoundaryLayerWeight κ c ε x0 ξ •
          affineRadialTwistDifferenceQuotient κ ε x0 ξ ∂volume := by
  unfold rescaledLocalCorePosteriorNumerator
    rescaledLocalCorePosteriorDenominator terminalBaseDrift
  rw [← integral_smul_const]
  have hcompact : IsCompact (xiBox R) := isCompact_Icc.prod isCompact_Icc
  have hnum : IntegrableOn
      (fun ξ => localBoundaryLayerWeight κ c ε x0 ξ •
        normalizedTargetResponse κ c ε x0 ξ)
      (xiBox R) volume := by
    apply ContinuousOn.integrableOn_compact hcompact
    apply Continuous.continuousOn
    apply (continuous_localBoundaryLayerWeight κ c ε x0).smul
    unfold normalizedTargetResponse
    exact (((continuous_affineRadialTwist κ).comp
      (by fun_prop : Continuous (fun ξ : ℝ × ℝ => x0 + ε • ξ))).sub
        continuous_const).const_smul ε⁻¹
  have hbase : IntegrableOn
      (fun ξ => localBoundaryLayerWeight κ c ε x0 ξ •
        (affineRadialTwist κ x0 - ouRetainedScale c • x0))
      (xiBox R) volume := by
    apply ContinuousOn.integrableOn_compact hcompact
    exact ((continuous_localBoundaryLayerWeight κ c ε x0).smul
      continuous_const).continuousOn
  rw [← integral_sub hnum hbase]
  apply setIntegral_congr_fun (by
    exact measurableSet_Icc.prod measurableSet_Icc)
  intro ξ _
  change localBoundaryLayerWeight κ c ε x0 ξ •
      normalizedTargetResponse κ c ε x0 ξ -
        localBoundaryLayerWeight κ c ε x0 ξ •
          (affineRadialTwist κ x0 - ouRetainedScale c • x0) =
    localBoundaryLayerWeight κ c ε x0 ξ •
      affineRadialTwistDifferenceQuotient κ ε x0 ξ
  rw [normalizedTargetResponse_eq_differenceQuotient_add_drift
    hε κ c x0 ξ]
  simp [smul_add]

end

end VPSP.RadialTwistLocalPosteriorRescaling

#print axioms VPSP.RadialTwistLocalPosteriorRescaling.localCorePosteriorDenominatorReal_eq_rescaled
#print axioms VPSP.RadialTwistLocalPosteriorRescaling.localCorePosteriorNumerator_eq_rescaled
#print axioms VPSP.RadialTwistLocalPosteriorRescaling.rescaledLocalCorePosteriorNumerator_sub_base
