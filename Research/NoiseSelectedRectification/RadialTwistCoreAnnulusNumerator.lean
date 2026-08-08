import Research.NoiseSelectedRectification.RadialTwistLocalCoreNumerator
import Research.NoiseSelectedRectification.GaussianFirstMomentAnnulus

/-!
# Terminal core-annulus numerator

This module closes the geometric part of the nonlocal-core remainder exposed
by `RadialTwistLocalCoreNumerator`.  On the core, the OU-contracted centre has
a positive lower-Lipschitz factor.  Outside the terminal-scale source box this
turns the posterior kernel into a Gaussian annulus weight in the rescaled
coordinate `xi = (y-x0)/(1-t)`.

The conclusion is an explicit first-moment Gaussian tail bound.  It does not
control the outside-core branch and therefore does not claim the full posterior
quotient or endpoint rectification theorem.
-/

namespace VPSP.RadialTwistCoreAnnulusNumerator

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianRadialTwistProbability
open VPSP.GaussianRadialTwistFlow
open VPSP.RadialTwistCoreInjectivity
open VPSP.RadialTwistCorePosteriorGate
open VPSP.RadialTwistCoreInteriorMargin
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedInjectivity
open VPSP.RadialTwistOUCoreBoundaryLayer
open VPSP.TranslatedDilatedGaussianMass
open VPSP.RadialTwistLocalCorePosterior
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistLocalCoreNumerator
open VPSP.PlanarEnergyNormBridge
open VPSP.GaussianFirstMomentAnnulus

noncomputable section

local instance : Measure.IsAddHaarMeasure volume (G := ℝ × ℝ) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- Core sources outside the terminal-scale box. -/
def coreAnnulus (κ α t : ℝ) (x0 : ℝ × ℝ) (R : ℝ) : Set (ℝ × ℝ) :=
  radialCore κ α \ localBox x0 (1 - t) R

theorem measurableSet_coreAnnulus (κ α t : ℝ) (x0 : ℝ × ℝ) (R : ℝ) :
    MeasurableSet (coreAnnulus κ α t x0 R) :=
  (measurableSet_radialCore κ α).diff
    (measurableSet_localBox x0 (1 - t) R)

/-- The exact lower-Lipschitz coefficient of the contracted centre. -/
def coreContractedLowerFactor (α c t : ℝ) : ℝ :=
  (1 - t) * ouRetainedScale c + t - 18 * α * t

/-- Gaussian exponent left after the product-norm/Euclidean-energy bridge. -/
def coreAnnulusExponent (α c t : ℝ) : ℝ :=
  coreContractedLowerFactor α c t ^ 2 / (4 * c)

def coreAnnulusSlope (α : ℝ) : ℝ := 1 + 18 * α

def coreAnnulusOffset (κ c : ℝ) (x0 : ℝ × ℝ) : ℝ :=
  ‖affineRadialTwist κ x0 - ouRetainedScale c • x0‖

/-- The defining difference really is the integral over `core \ localBox`
whenever the local box is contained in the core. -/
theorem nonlocalCoreNumeratorRemainder_eq_integral_coreAnnulus
    {κ α c t δ R : ℝ} {x0 : ℝ × ℝ}
    (hc : 0 < c) (ht : t < 1)
    (hδ : 0 < δ)
    (hmargin : radiusSquared x0 ≤ coreThreshold κ α - δ)
    (hR : 0 ≤ R)
    (hsafe : (1 - t) * R ≤ safeScaledRadius x0 δ) :
    nonlocalCoreNumeratorRemainder κ α c t x0 R =
      ∫ y in coreAnnulus κ α t x0 R,
        posteriorNumeratorIntegrand κ c t
          (ouContractedInterpolation κ c t x0) y
          ∂standardGaussianMeasure := by
  have hsub : localBox x0 (1 - t) R ⊆ radialCore κ α :=
    localBox_subset_radialCore_of_interior_margin
      hδ hmargin ht hR hsafe
  have hint : IntegrableOn
      (posteriorNumeratorIntegrand κ c t
        (ouContractedInterpolation κ c t x0))
      (radialCore κ α) standardGaussianMeasure :=
    (posteriorNumeratorIntegrand_integrable hc ht _).integrableOn
  have hdiff := setIntegral_sdiff
    (measurableSet_localBox x0 (1 - t) R) hint hsub
  unfold nonlocalCoreNumeratorRemainder corePosteriorNumerator
    localCorePosteriorNumerator coreAnnulus
  exact hdiff.symm

/-- Lower-Lipschitz separation converted to the rescaled Euclidean-energy
coordinate.  The factor two is exactly the max-norm bridge in dimension two. -/
theorem contracted_radiusSquared_lower_rescaled
    {κ α c t : ℝ} (hκ : κ ≠ 0) (hκsmall : 4 * |κ| ≤ α)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hlower : 0 < coreContractedLowerFactor α c t)
    {x0 y : ℝ × ℝ}
    (hx0 : x0 ∈ radialCore κ α) (hy : y ∈ radialCore κ α) :
    (1 - t) ^ 2 * coreContractedLowerFactor α c t ^ 2 *
        radiusSquared ((1 - t)⁻¹ • (y - x0)) ≤
      2 * radiusSquared
        (ouContractedInterpolation κ c t y -
          ouContractedInterpolation κ c t x0) := by
  let ε := 1 - t
  let ξ : ℝ × ℝ := ε⁻¹ • (y - x0)
  let L := coreContractedLowerFactor α c t
  have hε : 0 < ε := sub_pos.mpr ht1
  have hlip := ouContractedInterpolation_lower_lipschitz_on_core
    hκ hκsmall hc0 hc1 ht0 ht1.le hx0 hy
  change L * ‖y - x0‖ ≤
      ‖ouContractedInterpolation κ c t y -
        ouContractedInterpolation κ c t x0‖ at hlip
  have hξnorm : ‖ξ‖ = ε⁻¹ * ‖y - x0‖ := by
    unfold ξ
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
  have hsq : L ^ 2 * ‖y - x0‖ ^ 2 ≤
      ‖ouContractedInterpolation κ c t y -
        ouContractedInterpolation κ c t x0‖ ^ 2 := by
    have hsquared := (sq_le_sq₀
      (mul_nonneg hlower.le (norm_nonneg (y - x0)))
      (norm_nonneg (ouContractedInterpolation κ c t y -
        ouContractedInterpolation κ c t x0))).2 hlip
    calc
      L ^ 2 * ‖y - x0‖ ^ 2 = (L * ‖y - x0‖) ^ 2 := by ring
      _ ≤ ‖ouContractedInterpolation κ c t y -
          ouContractedInterpolation κ c t x0‖ ^ 2 := by
        simpa [L] using hsquared
  have hξrad := radiusSquared_le_two_productNormSq ξ
  have hGrad := productNormSq_le_radiusSquared
    (ouContractedInterpolation κ c t y -
      ouContractedInterpolation κ c t x0)
  change ε ^ 2 * L ^ 2 * radiusSquared ξ ≤ _
  have hrel : ε * ‖ξ‖ = ‖y - x0‖ := by
    rw [hξnorm]
    field_simp [ne_of_gt hε]
  calc
    ε ^ 2 * L ^ 2 * radiusSquared ξ ≤
        ε ^ 2 * L ^ 2 * (2 * ‖ξ‖ ^ 2) := by
      gcongr
    _ = 2 * (L ^ 2 * (ε * ‖ξ‖) ^ 2) := by ring
    _ = 2 * (L ^ 2 * ‖y - x0‖ ^ 2) := by rw [hrel]
    _ ≤ 2 * ‖ouContractedInterpolation κ c t y -
        ouContractedInterpolation κ c t x0‖ ^ 2 := by gcongr
    _ ≤ 2 * radiusSquared
        (ouContractedInterpolation κ c t y -
          ouContractedInterpolation κ c t x0) := by gcongr

/-- Actual posterior numerator integrand bounded by a rescaled Gaussian
first-moment weight on the whole core. -/
theorem posteriorNumeratorIntegrand_norm_le_coreAnnulusWeight
    {κ α c t : ℝ} (hκ : κ ≠ 0) (hκsmall : 4 * |κ| ≤ α)
    (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hlower : 0 < coreContractedLowerFactor α c t)
    {x0 y : ℝ × ℝ}
    (hx0 : x0 ∈ radialCore κ α) (hy : y ∈ radialCore κ α) :
    ‖posteriorNumeratorIntegrand κ c t
        (ouContractedInterpolation κ c t x0) y‖ ≤
      localPosteriorKernelPeak c t *
        planarGaussianFirstMomentWeight
          (coreAnnulusExponent α c t) (coreAnnulusSlope α)
          (coreAnnulusOffset κ c x0)
          ((1 - t)⁻¹ • (y - x0)) := by
  let ε := 1 - t
  let ξ : ℝ × ℝ := ε⁻¹ • (y - x0)
  let L := coreContractedLowerFactor α c t
  have hε : 0 < ε := sub_pos.mpr ht1
  have hα : 0 ≤ α :=
    (mul_nonneg (by norm_num) (abs_nonneg κ)).trans hκsmall
  have hrepr : y = coreBoundaryLayerPoint t x0 ξ := by
    unfold coreBoundaryLayerPoint ξ ε
    rw [smul_inv_smul₀ (ne_of_gt hε)]
    exact (add_sub_cancel x0 y).symm
  have hdisp := norm_normalized_target_sub_rootCenter_boundaryLayer_le
    hκ hκsmall hc.le hc1 ht0 ht1 hx0 (by simpa [hrepr] using hy)
  have hsep := contracted_radiusSquared_lower_rescaled hκ hκsmall hc.le hc1
    ht0 ht1 hlower hx0 hy
  have hexponent :
      -radiusSquared
          (ouContractedInterpolation κ c t x0 -
            ouContractedInterpolation κ c t y) /
          (2 * ouPosteriorVariance c t) ≤
        -(coreAnnulusExponent α c t * radiusSquared ξ) := by
    have hrev : radiusSquared
        (ouContractedInterpolation κ c t x0 -
          ouContractedInterpolation κ c t y) =
        radiusSquared
          (ouContractedInterpolation κ c t y -
            ouContractedInterpolation κ c t x0) := by
      unfold radiusSquared
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    rw [hrev]
    unfold coreAnnulusExponent ouPosteriorVariance
    change -radiusSquared _ / (2 * (ε ^ 2 * c)) ≤
      -(L ^ 2 / (4 * c) * radiusSquared ξ)
    have hden : 0 < 4 * c * ε ^ 2 := by positivity
    rw [neg_div, neg_le_neg_iff]
    calc
      L ^ 2 / (4 * c) * radiusSquared ξ =
          (ε ^ 2 * L ^ 2 * radiusSquared ξ) / (4 * c * ε ^ 2) := by
        field_simp [ne_of_gt hc, ne_of_gt hε]
      _ ≤ (2 * radiusSquared
          (ouContractedInterpolation κ c t y -
            ouContractedInterpolation κ c t x0)) / (4 * c * ε ^ 2) := by
        exact div_le_div_of_nonneg_right hsep hden.le
      _ = radiusSquared
          (ouContractedInterpolation κ c t y -
            ouContractedInterpolation κ c t x0) / (2 * (ε ^ 2 * c)) := by
        field_simp [ne_of_gt hc, ne_of_gt hε]
        ring
  have hkernel : additiveGaussianKernelReal (ouPosteriorVariance c t)
      (ouContractedInterpolation κ c t y)
      (ouContractedInterpolation κ c t x0) ≤
    localPosteriorKernelPeak c t *
      Real.exp (-(coreAnnulusExponent α c t * radiusSquared ξ)) := by
    unfold additiveGaussianKernelReal localPosteriorKernelPeak
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent)
      (inv_nonneg.mpr (mul_nonneg
        (mul_nonneg (by norm_num) Real.pi_pos.le)
        (ouPosteriorVariance_pos hc ht1).le))
  have hk0 : 0 ≤ additiveGaussianKernelReal (ouPosteriorVariance c t)
      (ouContractedInterpolation κ c t y)
      (ouContractedInterpolation κ c t x0) := by
    unfold additiveGaussianKernelReal
    exact mul_nonneg
      (inv_nonneg.mpr (mul_nonneg
        (mul_nonneg (by norm_num) Real.pi_pos.le)
        (ouPosteriorVariance_pos hc ht1).le))
      (Real.exp_pos _).le
  have hpeak0 := localPosteriorKernelPeak_nonneg hc ht1
  have hweight0 : 0 ≤ (coreAnnulusSlope α * ‖ξ‖ +
      coreAnnulusOffset κ c x0) := by
    unfold coreAnnulusSlope coreAnnulusOffset
    positivity
  unfold posteriorNumeratorIntegrand planarGaussianFirstMomentWeight
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk0]
  calc
    additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t y)
          (ouContractedInterpolation κ c t x0) *
        ‖(1 - t)⁻¹ •
          (affineRadialTwist κ y -
            ouContractedInterpolation κ c t x0)‖ ≤
      (localPosteriorKernelPeak c t *
        Real.exp (-(coreAnnulusExponent α c t * radiusSquared ξ))) *
        (coreAnnulusSlope α * ‖ξ‖ +
          coreAnnulusOffset κ c x0) := by
      apply mul_le_mul hkernel
      · simpa [hrepr, coreAnnulusSlope, coreAnnulusOffset] using hdisp
      · exact norm_nonneg _
      · exact mul_nonneg hpeak0 (Real.exp_pos _).le
    _ = localPosteriorKernelPeak c t *
        (Real.exp (-(coreAnnulusExponent α c t * radiusSquared ξ)) *
          (coreAnnulusSlope α * ‖ξ‖ + coreAnnulusOffset κ c x0)) := by ring
    _ = localPosteriorKernelPeak c t *
        planarGaussianFirstMomentWeight
          (coreAnnulusExponent α c t) (coreAnnulusSlope α)
          (coreAnnulusOffset κ c x0)
          ((1 - t)⁻¹ • (y - x0)) := by
      simp [planarGaussianFirstMomentWeight, ξ, ε]

private theorem normalizedCoreAnnulusWeight_integrable_volume
    {κ α c t : ℝ} (hc : 0 < c) (ht : t < 1)
    (hlower : 0 < coreContractedLowerFactor α c t)
    (hA : 0 ≤ coreAnnulusSlope α) (x0 : ℝ × ℝ) :
    Integrable (fun y : ℝ × ℝ =>
      planarGaussianFirstMomentWeight
        (coreAnnulusExponent α c t) (coreAnnulusSlope α)
        (coreAnnulusOffset κ c x0) ((1 - t)⁻¹ • (y - x0))) volume := by
  have ha : 0 < coreAnnulusExponent α c t := by
    unfold coreAnnulusExponent
    positivity
  have hbase := planarGaussianFirstMomentWeight_integrable ha hA
    (norm_nonneg (affineRadialTwist κ x0 - ouRetainedScale c • x0))
  have hε : (1 - t)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (sub_pos.mpr ht))
  have hscaled := hbase.comp_smul hε
  have htranslated := hscaled.comp_sub_right x0
  simpa [coreAnnulusOffset] using htranslated

private theorem normalizedCoreAnnulusWeight_integrable_gaussian
    {κ α c t : ℝ} (hc : 0 < c)
    (hA : 0 ≤ coreAnnulusSlope α) (x0 : ℝ × ℝ) :
    Integrable (fun y : ℝ × ℝ =>
      planarGaussianFirstMomentWeight
        (coreAnnulusExponent α c t) (coreAnnulusSlope α)
        (coreAnnulusOffset κ c x0) ((1 - t)⁻¹ • (y - x0)))
      standardGaussianMeasure := by
  have hid : Integrable (id : ℝ × ℝ → ℝ × ℝ) standardGaussianMeasure :=
    position_memLp_two.integrable (by norm_num)
  have hnorm : Integrable (fun y : ℝ × ℝ => ‖y‖)
      standardGaussianMeasure := hid.norm
  let C := |(1 - t)⁻¹|
  let A := coreAnnulusSlope α
  let B := coreAnnulusOffset κ c x0
  have hmajorant : Integrable (fun y : ℝ × ℝ =>
      A * (C * (‖y‖ + ‖x0‖)) + B) standardGaussianMeasure :=
    (((hnorm.add (integrable_const ‖x0‖)).const_mul C).const_mul A).add
      (integrable_const B)
  apply hmajorant.mono'
  · unfold planarGaussianFirstMomentWeight coreAnnulusExponent
      coreAnnulusSlope coreAnnulusOffset
    exact (by
      unfold radiusSquared
      fun_prop : StronglyMeasurable (fun y : ℝ × ℝ =>
        Real.exp (-((coreContractedLowerFactor α c t) ^ 2 / (4 * c)) *
            radiusSquared ((1 - t)⁻¹ • (y - x0))) *
          ((1 + 18 * α) * ‖(1 - t)⁻¹ • (y - x0)‖ +
            ‖affineRadialTwist κ x0 - ouRetainedScale c • x0‖))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y => by
      have hcoord : ‖(1 - t)⁻¹ • (y - x0)‖ ≤ C * (‖y‖ + ‖x0‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_sub_le y x0) (abs_nonneg _)
      have hexp : Real.exp (-(coreAnnulusExponent α c t *
          radiusSquared ((1 - t)⁻¹ • (y - x0)))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact neg_nonpos.mpr (mul_nonneg
          (by unfold coreAnnulusExponent; positivity)
          (by unfold radiusSquared; positivity))
      have hfactor0 : 0 ≤ A * ‖(1 - t)⁻¹ • (y - x0)‖ + B :=
        add_nonneg (mul_nonneg hA (norm_nonneg _)) (norm_nonneg _)
      have hfactor : A * ‖(1 - t)⁻¹ • (y - x0)‖ + B ≤
          A * (C * (‖y‖ + ‖x0‖)) + B := by
        gcongr
      unfold planarGaussianFirstMomentWeight
      rw [norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (Real.exp_pos _).le,
        Real.norm_eq_abs, abs_of_nonneg (by simpa [A, B] using hfactor0)]
      calc
        _ ≤
          1 * (coreAnnulusSlope α * ‖(1 - t)⁻¹ • (y - x0)‖ +
              coreAnnulusOffset κ c x0) := by
            apply mul_le_mul_of_nonneg_right
            · simpa [neg_mul] using hexp
            · simpa [A, B] using hfactor0
        _ ≤ A * (C * (‖y‖ + ‖x0‖)) + B := by
          simpa [A, B] using hfactor

/-- The nonlocal core numerator has no residual `1/(1-t)` singularity.  It
is bounded by an explicit rescaled Gaussian first-moment tail. -/
theorem norm_nonlocalCoreNumeratorRemainder_le_firstMomentTail
    {κ α c t δ R : ℝ} {x0 : ℝ × ℝ}
    (hκ : κ ≠ 0) (hκsmall : 4 * |κ| ≤ α)
    (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hlower : 0 < coreContractedLowerFactor α c t)
    (hδ : 0 < δ)
    (hmargin : radiusSquared x0 ≤ coreThreshold κ α - δ)
    (hR : 0 ≤ R)
    (hsafe : (1 - t) * R ≤ safeScaledRadius x0 δ) :
    ‖nonlocalCoreNumeratorRemainder κ α c t x0 R‖ ≤
      (2 * Real.pi)⁻¹ * (2 * Real.pi * c)⁻¹ *
        planarGaussianFirstMomentTail
          (coreAnnulusExponent α c t) (coreAnnulusSlope α)
          (coreAnnulusOffset κ c x0) R := by
  let W : ℝ × ℝ → ℝ := fun y =>
    planarGaussianFirstMomentWeight
      (coreAnnulusExponent α c t) (coreAnnulusSlope α)
      (coreAnnulusOffset κ c x0) ((1 - t)⁻¹ • (y - x0))
  let P := localPosteriorKernelPeak c t
  let K := (2 * Real.pi)⁻¹
  have hα : 0 ≤ α :=
    (mul_nonneg (by norm_num) (abs_nonneg κ)).trans hκsmall
  have hA : 0 ≤ coreAnnulusSlope α := by
    unfold coreAnnulusSlope
    linarith
  have hx0 : x0 ∈ radialCore κ α := by
    change radiusSquared x0 ≤ coreThreshold κ α
    linarith
  have hWvol : Integrable W volume :=
    normalizedCoreAnnulusWeight_integrable_volume hc ht1 hlower hA x0
  have hWgauss : Integrable W standardGaussianMeasure :=
    normalizedCoreAnnulusWeight_integrable_gaussian hc hA x0
  have hP0 : 0 ≤ P := localPosteriorKernelPeak_nonneg hc ht1
  have hW0 : ∀ y, 0 ≤ W y := fun y =>
    planarGaussianFirstMomentWeight_nonneg hA (norm_nonneg _) _
  have hnorm : ‖nonlocalCoreNumeratorRemainder κ α c t x0 R‖ ≤
      ∫ y in coreAnnulus κ α t x0 R, P * W y
        ∂standardGaussianMeasure := by
    rw [nonlocalCoreNumeratorRemainder_eq_integral_coreAnnulus hc ht1
      hδ hmargin hR hsafe]
    exact norm_integral_le_of_norm_le
      ((hWgauss.const_mul P).restrict)
      (ae_restrict_of_forall_mem (measurableSet_coreAnnulus κ α t x0 R)
        fun y hy => by
          exact posteriorNumeratorIntegrand_norm_le_coreAnnulusWeight
            hκ hκsmall hc hc1 ht0 ht1 hlower hx0 hy.1)
  have hDensity : ∀ y : ℝ × ℝ,
      (standardGaussianDensity y).toReal ≤ K := by
    intro y
    unfold standardGaussianDensity K
    rw [ENNReal.toReal_ofReal (by positivity)]
    apply mul_le_of_le_one_right
    · exact (inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos)).le
    · rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by unfold radiusSquared; positivity)) (by norm_num)
  have hPWvol : Integrable (fun y => P * W y) volume := hWvol.const_mul P
  have hDensityPWvol : Integrable (fun y =>
      (standardGaussianDensity y).toReal * (P * W y)) volume := by
    apply ((hPWvol.const_mul K)).mono'
    · have hd : StronglyMeasurable (fun y : ℝ × ℝ =>
          (standardGaussianDensity y).toReal) :=
        standardGaussianDensity_measurable.ennreal_toReal.stronglyMeasurable
      have hw : StronglyMeasurable W := by
        unfold W planarGaussianFirstMomentWeight coreAnnulusExponent
          coreAnnulusSlope coreAnnulusOffset radiusSquared
        fun_prop
      exact (hd.mul (hw.const_mul P)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun y => by
        have hd0 : 0 ≤ (standardGaussianDensity y).toReal := ENNReal.toReal_nonneg
        have hpw0 : 0 ≤ P * W y := mul_nonneg hP0 (hW0 y)
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hd0,
          Real.norm_eq_abs, abs_of_nonneg hpw0]
        exact mul_le_mul_of_nonneg_right (hDensity y) hpw0
  have hconvert :
      (∫ y in coreAnnulus κ α t x0 R, P * W y
          ∂standardGaussianMeasure) =
        ∫ y in coreAnnulus κ α t x0 R,
          (standardGaussianDensity y).toReal * (P * W y) ∂volume := by
    rw [standardGaussianMeasure]
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
      standardGaussianDensity_measurable]
    · apply setIntegral_congr_fun (measurableSet_coreAnnulus κ α t x0 R)
      intro y _
      simp [smul_eq_mul]
    · filter_upwards with y
      exact ENNReal.ofReal_lt_top
    · exact measurableSet_coreAnnulus κ α t x0 R
  have hdensityBound :
      (∫ y in coreAnnulus κ α t x0 R,
          (standardGaussianDensity y).toReal * (P * W y) ∂volume) ≤
        ∫ y in coreAnnulus κ α t x0 R, K * (P * W y) ∂volume := by
    exact setIntegral_mono_on hDensityPWvol.integrableOn
      ((hPWvol.const_mul K).integrableOn)
      (measurableSet_coreAnnulus κ α t x0 R) fun y _ =>
        mul_le_mul_of_nonneg_right (hDensity y)
          (mul_nonneg hP0 (hW0 y))
  have hsubset : coreAnnulus κ α t x0 R ⊆
      (localBox x0 (1 - t) R)ᶜ := by
    unfold coreAnnulus
    exact sdiff_subset_compl (radialCore κ α) (localBox x0 (1 - t) R)
  have henlarge :
      (∫ y in coreAnnulus κ α t x0 R, K * (P * W y) ∂volume) ≤
        ∫ y in (localBox x0 (1 - t) R)ᶜ, K * (P * W y) ∂volume := by
    exact setIntegral_mono_set ((hPWvol.const_mul K).integrableOn)
      (Filter.Eventually.of_forall fun y => by
        exact mul_nonneg (by unfold K; positivity)
          (mul_nonneg hP0 (hW0 y)))
      (Filter.Eventually.of_forall fun y hy => hsubset hy)
  have hscale := integral_normalized_weight_compl_localBox_eq
    (sub_pos.mpr ht1) x0 (coreAnnulusExponent α c t)
      (coreAnnulusSlope α) (coreAnnulusOffset κ c x0) R
  calc
    ‖nonlocalCoreNumeratorRemainder κ α c t x0 R‖ ≤
        ∫ y in coreAnnulus κ α t x0 R, P * W y
          ∂standardGaussianMeasure := hnorm
    _ = ∫ y in coreAnnulus κ α t x0 R,
          (standardGaussianDensity y).toReal * (P * W y) ∂volume := hconvert
    _ ≤ ∫ y in coreAnnulus κ α t x0 R, K * (P * W y) ∂volume := hdensityBound
    _ ≤ ∫ y in (localBox x0 (1 - t) R)ᶜ, K * (P * W y) ∂volume := henlarge
    _ = K * P * ((1 - t) ^ 2 *
        planarGaussianFirstMomentTail
          (coreAnnulusExponent α c t) (coreAnnulusSlope α)
          (coreAnnulusOffset κ c x0) R) := by
      rw [← hscale]
      rw [← integral_const_mul]
      apply setIntegral_congr_fun (measurableSet_localBox x0 (1 - t) R).compl
      intro y _
      simp only [W]
      ring
    _ = (2 * Real.pi)⁻¹ * (2 * Real.pi * c)⁻¹ *
        planarGaussianFirstMomentTail
          (coreAnnulusExponent α c t) (coreAnnulusSlope α)
          (coreAnnulusOffset κ c x0) R := by
      unfold K P localPosteriorKernelPeak ouPosteriorVariance
      field_simp [ne_of_gt hc, ne_of_gt (sub_pos.mpr ht1), Real.pi_ne_zero]

/-- Relative version with an independent fixed inner box `r0` for the core
denominator and a possibly larger annulus cutoff `R` for the numerator.  This
separation avoids the false move of using a denominator lower bound that
itself decays when `R` grows. -/
theorem norm_normalized_nonlocalCoreRemainder_le_firstMomentTail
    {κ α c t δ r0 R B0 : ℝ} {x0 : ℝ × ℝ}
    (hκ : κ ≠ 0) (hκsmall : 4 * |κ| ≤ α)
    (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hlower : 0 < coreContractedLowerFactor α c t)
    (hδ : 0 < δ)
    (hmargin : radiusSquared x0 ≤ coreThreshold κ α - δ)
    (hr0 : 0 < r0)
    (hsafe0 : (1 - t) * r0 ≤ safeScaledRadius x0 δ)
    (hR : 0 ≤ R)
    (hsafeR : (1 - t) * R ≤ safeScaledRadius x0 δ)
    (hx0B : radiusSquared x0 ≤ B0) :
    ‖(corePosteriorDenominator κ α c t
          (ouContractedInterpolation κ c t x0)).toReal⁻¹ •
        nonlocalCoreNumeratorRemainder κ α c t x0 R‖ ≤
      ((localMassLowerConstant B0 r0 *
          localKernelMassScale α c t r0).toReal)⁻¹ *
        ((2 * Real.pi)⁻¹ * (2 * Real.pi * c)⁻¹ *
          planarGaussianFirstMomentTail
            (coreAnnulusExponent α c t) (coreAnnulusSlope α)
            (coreAnnulusOffset κ c x0) R) := by
  let L : ENNReal := localMassLowerConstant B0 r0 *
    localKernelMassScale α c t r0
  let D : ENNReal := corePosteriorDenominator κ α c t
    (ouContractedInterpolation κ c t x0)
  let U : ℝ := (2 * Real.pi)⁻¹ * (2 * Real.pi * c)⁻¹ *
    planarGaussianFirstMomentTail
      (coreAnnulusExponent α c t) (coreAnnulusSlope α)
      (coreAnnulusOffset κ c x0) R
  have hLleD : L ≤ D :=
    local_core_denominator_scale_cancelled_lower hκ hκsmall hc hc1
      ht0 ht1 hδ hmargin hr0.le hsafe0 hx0B
  have hLtop : L ≠ ∞ := by
    unfold L localMassLowerConstant unitScaleGaussianDensityLower
      localKernelMassScale
    repeat' apply ENNReal.mul_ne_top
    all_goals exact ENNReal.ofReal_ne_top
  have hDtop : D ≠ ∞ :=
    (corePosteriorDenominator_lt_top hc ht1
      (ouContractedInterpolation κ c t x0)).ne
  have hLposENN : 0 < L := by
    unfold L
    rw [ENNReal.mul_pos_iff]
    refine ⟨localMassLowerConstant_pos hr0, ?_⟩
    unfold localKernelMassScale
    rw [ENNReal.ofReal_pos]
    exact mul_pos
      (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hc))
      (Real.exp_pos _)
  have hLpos : 0 < L.toReal := ENNReal.toReal_pos hLposENN.ne' hLtop
  have hDreal : L.toReal ≤ D.toReal :=
    (ENNReal.toReal_le_toReal hLtop hDtop).2 hLleD
  have hDpos : 0 < D.toReal := hLpos.trans_le hDreal
  have hrem : ‖nonlocalCoreNumeratorRemainder κ α c t x0 R‖ ≤ U :=
    norm_nonlocalCoreNumeratorRemainder_le_firstMomentTail
      hκ hκsmall hc hc1 ht0 ht1 hlower hδ hmargin hR hsafeR
  have hU0 : 0 ≤ U := (norm_nonneg _).trans hrem
  change ‖D.toReal⁻¹ • nonlocalCoreNumeratorRemainder κ α c t x0 R‖ ≤
    L.toReal⁻¹ * U
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hDpos)]
  calc
    D.toReal⁻¹ * ‖nonlocalCoreNumeratorRemainder κ α c t x0 R‖ ≤
        D.toReal⁻¹ * U :=
      mul_le_mul_of_nonneg_left hrem (inv_pos.mpr hDpos).le
    _ ≤ L.toReal⁻¹ * U :=
      mul_le_mul_of_nonneg_right ((inv_le_inv₀ hDpos hLpos).2 hDreal) hU0

end

end VPSP.RadialTwistCoreAnnulusNumerator

#print axioms VPSP.RadialTwistCoreAnnulusNumerator.nonlocalCoreNumeratorRemainder_eq_integral_coreAnnulus
#print axioms VPSP.RadialTwistCoreAnnulusNumerator.contracted_radiusSquared_lower_rescaled
#print axioms VPSP.RadialTwistCoreAnnulusNumerator.posteriorNumeratorIntegrand_norm_le_coreAnnulusWeight
#print axioms VPSP.RadialTwistCoreAnnulusNumerator.norm_nonlocalCoreNumeratorRemainder_le_firstMomentTail
#print axioms VPSP.RadialTwistCoreAnnulusNumerator.norm_normalized_nonlocalCoreRemainder_le_firstMomentTail
