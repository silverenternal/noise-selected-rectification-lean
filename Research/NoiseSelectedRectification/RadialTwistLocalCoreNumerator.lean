import Research.NoiseSelectedRectification.RadialTwistLocalCorePosterior
import Research.NoiseSelectedRectification.RadialTwistPositiveNoiseNumerator
import Research.NoiseSelectedRectification.RadialTwistPositiveNoiseVelocity

/-!
# Local core numerator at the terminal OU scale

This module integrates the pointwise `O(1-t)` displacement cancellation on
the actual translated Gaussian source box.  In dimension two, the posterior
kernel peak is `O((1-t)⁻²)` and the source mass is `O((1-t)²)`, so their
product is uniformly finite after the velocity normalization already present
in `posteriorNumeratorIntegrand`.

The result controls the genuine Bochner integral over the local core box.  It
does **not** replace the full core numerator by its local part: controlling
the remaining core annulus is a separate concentration/moment obligation.
-/

namespace VPSP.RadialTwistLocalCoreNumerator

open Set MeasureTheory
open scoped ENNReal NNReal
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianRadialTwistProbability
open VPSP.RadialTwistCoreInjectivity
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUCoreBoundaryLayer
open VPSP.RadialTwistCoreInteriorMargin
open VPSP.TranslatedDilatedGaussianMass
open VPSP.RadialTwistLocalCorePosterior
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.PosteriorMultibranchQuotient

noncomputable section

/-- The actual posterior numerator restricted to the terminal-scale source
box around one interior core root. -/
def localCorePosteriorNumerator
    (κ c t : ℝ) (x0 : ℝ × ℝ) (R : ℝ) : ℝ × ℝ :=
  ∫ x, posteriorNumeratorIntegrand κ c t
      (ouContractedInterpolation κ c t x0) x
    ∂standardGaussianMeasure.restrict (localBox x0 (1 - t) R)

/-- The local numerator contribution normalized by the actual full core
denominator.  This is a genuine summand of the core branch quotient, not a
replacement for the missing nonlocal core numerator. -/
def localCoreContributionVelocity
    (κ α c t : ℝ) (x0 : ℝ × ℝ) (R : ℝ) : ℝ × ℝ :=
  (corePosteriorDenominator κ α c t
      (ouContractedInterpolation κ c t x0)).toReal⁻¹ •
    localCorePosteriorNumerator κ c t x0 R

/-- Exact nonlocal part still missing from the local analysis.  It is kept as
an actual numerator difference, rather than silently discarded. -/
def nonlocalCoreNumeratorRemainder
    (κ α c t : ℝ) (x0 : ℝ × ℝ) (R : ℝ) : ℝ × ℝ :=
  corePosteriorNumerator κ α c t
      (ouContractedInterpolation κ c t x0) -
    localCorePosteriorNumerator κ c t x0 R

theorem corePosteriorNumerator_eq_local_add_remainder
    (κ α c t : ℝ) (x0 : ℝ × ℝ) (R : ℝ) :
    corePosteriorNumerator κ α c t
        (ouContractedInterpolation κ c t x0) =
      localCorePosteriorNumerator κ c t x0 R +
        nonlocalCoreNumeratorRemainder κ α c t x0 R := by
  simp [nonlocalCoreNumeratorRemainder]

/-- The full core velocity splits exactly into the controlled local
contribution and one explicit nonlocal remainder contribution. -/
theorem corePosteriorVelocity_eq_local_add_remainder
    (κ α c t : ℝ) (x0 : ℝ × ℝ) (R : ℝ) :
    corePosteriorVelocity κ α c t
        (ouContractedInterpolation κ c t x0) =
      localCoreContributionVelocity κ α c t x0 R +
        (corePosteriorDenominator κ α c t
          (ouContractedInterpolation κ c t x0)).toReal⁻¹ •
            nonlocalCoreNumeratorRemainder κ α c t x0 R := by
  unfold corePosteriorVelocity branchVelocity corePosteriorDenominatorReal
    localCoreContributionVelocity
  rw [corePosteriorNumerator_eq_local_add_remainder, smul_add]

/-- Uniform bound for the normalized target displacement on the `ξ` box,
retaining the actual twist parameter at the reference root. -/
def localNormalizedDisplacementBoundAt
    (κ α c : ℝ) (x0 : ℝ × ℝ) (R : ℝ) : ℝ :=
  (1 + 18 * α) * R +
    ‖affineRadialTwist κ x0 - ouRetainedScale c • x0‖

/-- Real kernel peak.  Keeping this separate makes the dimensional
`(1-t)⁻²` cancellation explicit. -/
def localPosteriorKernelPeak (c t : ℝ) : ℝ :=
  (2 * Real.pi * ouPosteriorVariance c t)⁻¹

theorem additiveGaussianKernelReal_le_localPeak
    {c t : ℝ} (hc : 0 < c) (ht : t < 1) (m z : ℝ × ℝ) :
    additiveGaussianKernelReal (ouPosteriorVariance c t) m z ≤
      localPosteriorKernelPeak c t := by
  unfold additiveGaussianKernelReal localPosteriorKernelPeak
  apply mul_le_of_le_one_right
  · exact (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (ouPosteriorVariance_pos hc ht))).le
  · rw [Real.exp_le_one_iff]
    have hr : 0 ≤ radiusSquared (z - m) := by
      unfold radiusSquared
      positivity
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr)
      (mul_nonneg (by norm_num) (ouPosteriorVariance_pos hc ht).le)

theorem localPosteriorKernelPeak_nonneg
    {c t : ℝ} (hc : 0 < c) (ht : t < 1) :
    0 ≤ localPosteriorKernelPeak c t :=
  (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (ouPosteriorVariance_pos hc ht))).le

/-- Actual pointwise integrand bound on the translated local source box. -/
theorem posteriorNumeratorIntegrand_norm_le_on_localBox
    {κ α c t δ R : ℝ} {x0 y : ℝ × ℝ}
    (hκ : κ ≠ 0) (hκsmall : 4 * |κ| ≤ α)
    (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hδ : 0 < δ)
    (hmargin : radiusSquared x0 ≤ coreThreshold κ α - δ)
    (hR : 0 ≤ R)
    (hsafe : (1 - t) * R ≤ safeScaledRadius x0 δ)
    (hy : y ∈ localBox x0 (1 - t) R) :
    ‖posteriorNumeratorIntegrand κ c t
        (ouContractedInterpolation κ c t x0) y‖ ≤
      localPosteriorKernelPeak c t *
        localNormalizedDisplacementBoundAt κ α c x0 R := by
  let ξ : ℝ × ℝ := ((y.1 - x0.1) / (1 - t),
    (y.2 - x0.2) / (1 - t))
  have hε : 0 < 1 - t := sub_pos.mpr ht1
  have hrepr : y = coreBoundaryLayerPoint t x0 ξ := by
    ext <;> simp [coreBoundaryLayerPoint, ξ, smul_eq_mul] <;>
      field_simp [ne_of_gt hε] <;> ring
  have hξbox : ξ ∈ xiBox R := by
    rw [hrepr] at hy
    rw [← add_smul_mem_localBox_iff hε]
    simpa [coreBoundaryLayerPoint] using hy
  have hξnorm : ‖ξ‖ ≤ R := norm_le_of_mem_xiBox hξbox
  have hx0 : x0 ∈ radialCore κ α := by
    change radiusSquared x0 ≤ coreThreshold κ α
    linarith
  have hycore : y ∈ radialCore κ α :=
    localBox_subset_radialCore_of_interior_margin
      hδ hmargin ht1 hR hsafe hy
  have hdisp := norm_normalized_target_sub_rootCenter_boundaryLayer_le
    hκ hκsmall hc.le hc1 ht0 ht1 hx0 (by simpa [hrepr] using hycore)
  have hdispR :
      ‖(1 - t)⁻¹ •
          (affineRadialTwist κ y - ouContractedInterpolation κ c t x0)‖ ≤
        localNormalizedDisplacementBoundAt κ α c x0 R := by
    rw [hrepr]
    calc
      _ ≤ (1 + 18 * α) * ‖ξ‖ +
          ‖affineRadialTwist κ x0 - ouRetainedScale c • x0‖ := hdisp
      _ ≤ (1 + 18 * α) * R +
          ‖affineRadialTwist κ x0 - ouRetainedScale c • x0‖ := by
        have hα : 0 ≤ α :=
          (mul_nonneg (by norm_num) (abs_nonneg κ)).trans hκsmall
        gcongr
  have hk0 : 0 ≤ additiveGaussianKernelReal (ouPosteriorVariance c t)
      (ouContractedInterpolation κ c t y)
      (ouContractedInterpolation κ c t x0) := by
    unfold additiveGaussianKernelReal
    exact mul_nonneg
      (inv_nonneg.mpr (mul_nonneg
        (mul_nonneg (by norm_num) Real.pi_pos.le)
        (ouPosteriorVariance_pos hc ht1).le))
      (Real.exp_pos _).le
  have hD0 : 0 ≤ localNormalizedDisplacementBoundAt κ α c x0 R := by
    have hα : 0 ≤ α :=
      (mul_nonneg (by norm_num) (abs_nonneg κ)).trans hκsmall
    unfold localNormalizedDisplacementBoundAt
    exact add_nonneg (mul_nonneg (by linarith) hR) (norm_nonneg _)
  unfold posteriorNumeratorIntegrand
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk0]
  exact mul_le_mul
    (additiveGaussianKernelReal_le_localPeak hc ht1 _ _) hdispR
    (norm_nonneg _) (localPosteriorKernelPeak_nonneg hc ht1)

/-- The Bochner local numerator is bounded by kernel peak, normalized
displacement, and the exact local Gaussian mass. -/
theorem norm_localCorePosteriorNumerator_le_mass
    {κ α c t δ R : ℝ} {x0 : ℝ × ℝ}
    (hκ : κ ≠ 0) (hκsmall : 4 * |κ| ≤ α)
    (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hδ : 0 < δ)
    (hmargin : radiusSquared x0 ≤ coreThreshold κ α - δ)
    (hR : 0 ≤ R)
    (hsafe : (1 - t) * R ≤ safeScaledRadius x0 δ) :
    ‖localCorePosteriorNumerator κ c t x0 R‖ ≤
      localPosteriorKernelPeak c t *
        localNormalizedDisplacementBoundAt κ α c x0 R *
          (standardGaussianMeasure (localBox x0 (1 - t) R)).toReal := by
  let C := localPosteriorKernelPeak c t *
    localNormalizedDisplacementBoundAt κ α c x0 R
  have hbound : ∀ᵐ y ∂standardGaussianMeasure.restrict
      (localBox x0 (1 - t) R),
      ‖posteriorNumeratorIntegrand κ c t
        (ouContractedInterpolation κ c t x0) y‖ ≤ C := by
    filter_upwards [ae_restrict_mem
      (measurableSet_localBox x0 (1 - t) R)] with y hy
    exact posteriorNumeratorIntegrand_norm_le_on_localBox hκ hκsmall hc hc1
      ht0 ht1 hδ hmargin hR hsafe hy
  unfold localCorePosteriorNumerator
  calc
    _ ≤ C * (standardGaussianMeasure.restrict
          (localBox x0 (1 - t) R)).real Set.univ :=
      MeasureTheory.norm_integral_le_of_norm_le_const hbound
    _ = C * (standardGaussianMeasure
          (localBox x0 (1 - t) R)).toReal := by
      rw [Measure.real, Measure.restrict_apply MeasurableSet.univ]
      simp

/-- Endpoint-scale cancellation for the integrated local numerator.  The
right side has no singular factor in `1-t`. -/
theorem norm_localCorePosteriorNumerator_scale_cancelled
    {κ α c t δ R B0 : ℝ} {x0 : ℝ × ℝ}
    (hκ : κ ≠ 0) (hκsmall : 4 * |κ| ≤ α)
    (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hδ : 0 < δ)
    (hmargin : radiusSquared x0 ≤ coreThreshold κ α - δ)
    (hR : 0 ≤ R)
    (hsafe : (1 - t) * R ≤ safeScaledRadius x0 δ)
    (hx0B : radiusSquared x0 ≤ B0) :
    ‖localCorePosteriorNumerator κ c t x0 R‖ ≤
      (2 * Real.pi * c)⁻¹ *
        localNormalizedDisplacementBoundAt κ α c x0 R *
          (localMassUpperConstant R).toReal := by
  have hmassENN := (standardGaussianMeasure_localBox_epsilon_sq_bounds
    (sub_pos.mpr ht1) (by linarith : 1 - t ≤ 1) hR hx0B).2
  have hmassTop : standardGaussianMeasure (localBox x0 (1 - t) R) ≠ ∞ :=
    (measure_lt_top _ _).ne
  have hupperTop : localMassUpperConstant R *
      ENNReal.ofReal ((1 - t) ^ 2) ≠ ∞ := by
    apply ENNReal.mul_ne_top
    · unfold localMassUpperConstant localGaussianDensityUpper
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    · exact ENNReal.ofReal_ne_top
  have hmass :
      (standardGaussianMeasure (localBox x0 (1 - t) R)).toReal ≤
        (localMassUpperConstant R).toReal * (1 - t) ^ 2 := by
    have h := (ENNReal.toReal_le_toReal hmassTop hupperTop).2 hmassENN
    rw [ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sq_nonneg (1 - t))] at h
    exact h
  have hraw := norm_localCorePosteriorNumerator_le_mass hκ hκsmall hc hc1
    ht0 ht1 hδ hmargin hR hsafe
  have hpeak0 := localPosteriorKernelPeak_nonneg hc ht1
  have hD0 : 0 ≤ localNormalizedDisplacementBoundAt κ α c x0 R := by
    have hα : 0 ≤ α :=
      (mul_nonneg (by norm_num) (abs_nonneg κ)).trans hκsmall
    unfold localNormalizedDisplacementBoundAt
    exact add_nonneg (mul_nonneg (by linarith) hR) (norm_nonneg _)
  calc
    _ ≤ localPosteriorKernelPeak c t *
          localNormalizedDisplacementBoundAt κ α c x0 R *
            (standardGaussianMeasure (localBox x0 (1 - t) R)).toReal := hraw
    _ ≤ localPosteriorKernelPeak c t *
          localNormalizedDisplacementBoundAt κ α c x0 R *
            ((localMassUpperConstant R).toReal * (1 - t) ^ 2) := by
      gcongr
    _ = (2 * Real.pi * c)⁻¹ *
          localNormalizedDisplacementBoundAt κ α c x0 R *
            (localMassUpperConstant R).toReal := by
      unfold localPosteriorKernelPeak ouPosteriorVariance
      field_simp [ne_of_gt hc, ne_of_gt (sub_pos.mpr ht1), Real.pi_ne_zero]

/-- Concrete finite bound for the actual local contribution divided by the
actual core denominator.  The lower factor is scale-cancelled.  What remains
before a theorem about `corePosteriorVelocity` is precisely a bound for the
core numerator on the complement of this local box. -/
theorem norm_localCoreContributionVelocity_le
    {κ α c t δ R B0 : ℝ} {x0 : ℝ × ℝ}
    (hκ : κ ≠ 0) (hκsmall : 4 * |κ| ≤ α)
    (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hδ : 0 < δ)
    (hmargin : radiusSquared x0 ≤ coreThreshold κ α - δ)
    (hR : 0 < R)
    (hsafe : (1 - t) * R ≤ safeScaledRadius x0 δ)
    (hx0B : radiusSquared x0 ≤ B0) :
    ‖localCoreContributionVelocity κ α c t x0 R‖ ≤
      ((localMassLowerConstant B0 R *
          localKernelMassScale α c t R).toReal)⁻¹ *
        ((2 * Real.pi * c)⁻¹ *
          localNormalizedDisplacementBoundAt κ α c x0 R *
            (localMassUpperConstant R).toReal) := by
  let L : ENNReal := localMassLowerConstant B0 R *
    localKernelMassScale α c t R
  let D : ENNReal := corePosteriorDenominator κ α c t
    (ouContractedInterpolation κ c t x0)
  let U : ℝ := (2 * Real.pi * c)⁻¹ *
    localNormalizedDisplacementBoundAt κ α c x0 R *
      (localMassUpperConstant R).toReal
  have hLleD : L ≤ D := by
    exact local_core_denominator_scale_cancelled_lower hκ hκsmall hc hc1
      ht0 ht1 hδ hmargin hR.le hsafe hx0B
  have hLtop : L ≠ ∞ := by
    unfold L localMassLowerConstant unitScaleGaussianDensityLower
      localKernelMassScale
    repeat' apply ENNReal.mul_ne_top
    all_goals exact ENNReal.ofReal_ne_top
  have hDtop : D ≠ ∞ := by
    exact (corePosteriorDenominator_lt_top hc ht1
      (ouContractedInterpolation κ c t x0)).ne
  have hLposENN : 0 < L := by
    unfold L
    rw [ENNReal.mul_pos_iff]
    refine ⟨localMassLowerConstant_pos hR, ?_⟩
    unfold localKernelMassScale
    rw [ENNReal.ofReal_pos]
    exact mul_pos
      (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hc))
      (Real.exp_pos _)
  have hLpos : 0 < L.toReal :=
    ENNReal.toReal_pos hLposENN.ne' hLtop
  have hDreal : L.toReal ≤ D.toReal :=
    (ENNReal.toReal_le_toReal hLtop hDtop).2 hLleD
  have hDpos : 0 < D.toReal := hLpos.trans_le hDreal
  have hU : ‖localCorePosteriorNumerator κ c t x0 R‖ ≤ U := by
    exact norm_localCorePosteriorNumerator_scale_cancelled hκ hκsmall hc hc1
      ht0 ht1 hδ hmargin hR.le hsafe hx0B
  have hU0 : 0 ≤ U := (norm_nonneg _).trans hU
  unfold localCoreContributionVelocity
  change ‖D.toReal⁻¹ • localCorePosteriorNumerator κ c t x0 R‖ ≤
    L.toReal⁻¹ * U
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hDpos)]
  calc
    D.toReal⁻¹ * ‖localCorePosteriorNumerator κ c t x0 R‖ ≤
        D.toReal⁻¹ * U := mul_le_mul_of_nonneg_left hU (inv_pos.mpr hDpos).le
    _ ≤ L.toReal⁻¹ * U := by
      exact mul_le_mul_of_nonneg_right
        ((inv_le_inv₀ hDpos hLpos).2 hDreal) hU0

/-- Minimal remaining analytic gate for the full core branch.  If the
nonlocal core numerator is dominated by `M` times the actual core
denominator, the full core velocity is bounded by the already-controlled
local contribution plus `M`.  Establishing this remainder domination (for
example by a Gaussian annulus moment or symmetry cancellation) is the exact
next lemma; it is not assumed by any unconditional theorem above. -/
theorem norm_corePosteriorVelocity_le_local_add_of_remainder_gate
    {κ α c t R M : ℝ} {x0 : ℝ × ℝ}
    (hD : 0 < (corePosteriorDenominator κ α c t
      (ouContractedInterpolation κ c t x0)).toReal)
    (hremainder :
      ‖nonlocalCoreNumeratorRemainder κ α c t x0 R‖ ≤
        M * (corePosteriorDenominator κ α c t
          (ouContractedInterpolation κ c t x0)).toReal) :
    ‖corePosteriorVelocity κ α c t
        (ouContractedInterpolation κ c t x0)‖ ≤
      ‖localCoreContributionVelocity κ α c t x0 R‖ + M := by
  let D := (corePosteriorDenominator κ α c t
    (ouContractedInterpolation κ c t x0)).toReal
  have hscaled :
      ‖(corePosteriorDenominator κ α c t
          (ouContractedInterpolation κ c t x0)).toReal⁻¹ •
          nonlocalCoreNumeratorRemainder κ α c t x0 R‖ ≤ M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hD)]
    calc
      D⁻¹ * ‖nonlocalCoreNumeratorRemainder κ α c t x0 R‖ ≤
          D⁻¹ * (M * D) :=
        mul_le_mul_of_nonneg_left hremainder (inv_pos.mpr hD).le
      _ = M * (D⁻¹ * D) := by ring
      _ = M := by rw [inv_mul_cancel₀ (ne_of_gt hD), mul_one]
  rw [corePosteriorVelocity_eq_local_add_remainder κ α c t x0 R]
  calc
    ‖localCoreContributionVelocity κ α c t x0 R +
        (corePosteriorDenominator κ α c t
          (ouContractedInterpolation κ c t x0)).toReal⁻¹ •
            nonlocalCoreNumeratorRemainder κ α c t x0 R‖ ≤
      ‖localCoreContributionVelocity κ α c t x0 R‖ +
        ‖(corePosteriorDenominator κ α c t
          (ouContractedInterpolation κ c t x0)).toReal⁻¹ •
            nonlocalCoreNumeratorRemainder κ α c t x0 R‖ := norm_add_le _ _
    _ ≤ ‖localCoreContributionVelocity κ α c t x0 R‖ + M :=
      add_le_add (le_refl _) hscaled

end

end VPSP.RadialTwistLocalCoreNumerator

#print axioms VPSP.RadialTwistLocalCoreNumerator.posteriorNumeratorIntegrand_norm_le_on_localBox
#print axioms VPSP.RadialTwistLocalCoreNumerator.norm_localCorePosteriorNumerator_le_mass
#print axioms VPSP.RadialTwistLocalCoreNumerator.norm_localCorePosteriorNumerator_scale_cancelled
#print axioms VPSP.RadialTwistLocalCoreNumerator.norm_localCoreContributionVelocity_le
#print axioms VPSP.RadialTwistLocalCoreNumerator.corePosteriorVelocity_eq_local_add_remainder
#print axioms VPSP.RadialTwistLocalCoreNumerator.norm_corePosteriorVelocity_le_local_add_of_remainder_gate
