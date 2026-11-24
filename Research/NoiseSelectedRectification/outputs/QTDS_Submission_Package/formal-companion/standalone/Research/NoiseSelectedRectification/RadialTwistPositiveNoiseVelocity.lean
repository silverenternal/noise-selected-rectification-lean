import Research.NoiseSelectedRectification.RadialTwistPositiveNoiseNumerator
import Research.NoiseSelectedRectification.PosteriorMultibranchQuotient
import Research.NoiseSelectedRectification.RadialTwistCoreOverlap

/-!
# Concrete positive-noise posterior velocity

This module joins the finite positive denominator and the Bochner-integrable
vector numerator into the actual radial-twist conditional velocity.  It also
specializes the abstract multibranch quotient algebra to the concrete
core/outside integrals.

All statements are at fixed `c > 0` and `t < 1`.  No endpoint limit,
rectification ODE, or viscosity generator is asserted.
-/

namespace VPSP.RadialTwistPositiveNoiseVelocity

open Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCoreInjectivity
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.PosteriorMultibranchQuotient
open VPSP.RadialTwistCoreOverlap

noncomputable section

def posteriorDenominatorReal (κ c t : ℝ) (z : ℝ × ℝ) : ℝ :=
  (posteriorDenominator κ c t z).toReal

def corePosteriorDenominatorReal (κ α c t : ℝ) (z : ℝ × ℝ) : ℝ :=
  (corePosteriorDenominator κ α c t z).toReal

def outsidePosteriorDenominatorReal (κ α c t : ℝ) (z : ℝ × ℝ) : ℝ :=
  (outsidePosteriorDenominator κ α c t z).toReal

def posteriorVelocity (κ c t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  branchVelocity (posteriorNumerator κ c t z)
    (posteriorDenominatorReal κ c t z)

def corePosteriorVelocity (κ α c t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  branchVelocity (corePosteriorNumerator κ α c t z)
    (corePosteriorDenominatorReal κ α c t z)

def outsidePosteriorVelocity (κ α c t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  branchVelocity (outsidePosteriorNumerator κ α c t z)
    (outsidePosteriorDenominatorReal κ α c t z)

/-- The concrete full real denominator is strictly positive at every fixed
positive noise level before the interpolation endpoint. -/
theorem posteriorDenominatorReal_pos {κ c t : ℝ}
    (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    0 < posteriorDenominatorReal κ c t z := by
  unfold posteriorDenominatorReal
  exact ENNReal.toReal_pos
    (ne_of_gt (posteriorDenominator_pos hc ht z))
    (ne_of_lt (posteriorDenominator_lt_top hc ht z))

/-- `toReal` preserves the exact core/outside denominator split because both
contributions are already known finite. -/
theorem posteriorDenominatorReal_decomposition
    {κ α c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    posteriorDenominatorReal κ c t z =
      corePosteriorDenominatorReal κ α c t z +
        outsidePosteriorDenominatorReal κ α c t z := by
  unfold posteriorDenominatorReal corePosteriorDenominatorReal
    outsidePosteriorDenominatorReal
  rw [posteriorDenominator_decomposition κ α c t z]
  exact ENNReal.toReal_add
    (ne_of_lt (corePosteriorDenominator_lt_top hc ht z))
    (ne_of_lt (outsidePosteriorDenominator_lt_top hc ht z))

/-- Under the quantitative core assumptions, the source core has positive
Gaussian mass because it contains a neighborhood of the origin. -/
theorem standardGaussianMeasure_radialCore_pos
    {κ α : ℝ} (hκ : 0 < κ) (hκsmall : 4 * |κ| ≤ α) :
    0 < standardGaussianMeasure (radialCore κ α) := by
  have hnhds := radialCore_mem_nhds_origin hκ hκsmall
  rcases mem_nhds_iff.mp hnhds with ⟨U, hUcore, hUopen, hzero⟩
  exact (standardGaussianMeasure_pos_of_isOpen hUopen ⟨_, hzero⟩).trans_le
    (measure_mono hUcore)

/-- The complementary source also has positive mass on the same parameter
range; the certified outside-overlap source is an explicit positive subset. -/
theorem standardGaussianMeasure_radialCore_compl_pos
    {κ α : ℝ} (hκ : 0 < κ) (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18) :
    0 < standardGaussianMeasure (radialCore κ α)ᶜ := by
  exact (standardGaussianMeasure_outsideCoreOverlapSource_pos
    hκ hκsmall hα).trans_le (measure_mono inter_subset_left)

theorem corePosteriorDenominator_pos
    {κ α c t : ℝ} (hκ : 0 < κ) (hκsmall : 4 * |κ| ≤ α)
    (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    0 < corePosteriorDenominator κ α c t z := by
  unfold corePosteriorDenominator
  rw [lintegral_pos_iff_support]
  · have hsupp : Function.support (fun m => posteriorAdditiveKernel c t m z) =
        Set.univ := by
      exact Set.eq_univ_of_forall fun m =>
        ne_of_gt (posteriorAdditiveKernel_pos hc ht m z)
    rw [hsupp]
    unfold contractedCoreMeasure
    rw [Measure.map_apply
      (measurable_ouContractedInterpolation κ c t) MeasurableSet.univ]
    simpa using standardGaussianMeasure_radialCore_pos hκ hκsmall
  · unfold posteriorAdditiveKernel additiveGaussianKernel
      additiveGaussianKernelReal ouPosteriorVariance radiusSquared
    fun_prop

theorem outsidePosteriorDenominator_pos
    {κ α c t : ℝ} (hκ : 0 < κ) (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18) (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    0 < outsidePosteriorDenominator κ α c t z := by
  unfold outsidePosteriorDenominator
  rw [lintegral_pos_iff_support]
  · have hsupp : Function.support (fun m => posteriorAdditiveKernel c t m z) =
        Set.univ := by
      exact Set.eq_univ_of_forall fun m =>
        ne_of_gt (posteriorAdditiveKernel_pos hc ht m z)
    rw [hsupp]
    unfold contractedOutsideMeasure
    rw [Measure.map_apply
      (measurable_ouContractedInterpolation κ c t) MeasurableSet.univ]
    simpa using standardGaussianMeasure_radialCore_compl_pos hκ hκsmall hα
  · unfold posteriorAdditiveKernel additiveGaussianKernel
      additiveGaussianKernelReal ouPosteriorVariance radiusSquared
    fun_prop

theorem corePosteriorDenominatorReal_pos
    {κ α c t : ℝ} (hκ : 0 < κ) (hκsmall : 4 * |κ| ≤ α)
    (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    0 < corePosteriorDenominatorReal κ α c t z := by
  unfold corePosteriorDenominatorReal
  exact ENNReal.toReal_pos
    (ne_of_gt (corePosteriorDenominator_pos hκ hκsmall hc ht z))
    (ne_of_lt (corePosteriorDenominator_lt_top hc ht z))

theorem outsidePosteriorDenominatorReal_pos
    {κ α c t : ℝ} (hκ : 0 < κ) (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18) (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    0 < outsidePosteriorDenominatorReal κ α c t z := by
  unfold outsidePosteriorDenominatorReal
  exact ENNReal.toReal_pos
    (ne_of_gt (outsidePosteriorDenominator_pos hκ hκsmall hα hc ht z))
    (ne_of_lt (outsidePosteriorDenominator_lt_top hc ht z))

/-- The actual posterior velocity is exactly the abstract full two-branch
quotient instantiated with the concrete core/outside integrals. -/
theorem posteriorVelocity_eq_fullVelocity
    {κ α c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    posteriorVelocity κ c t z =
      fullVelocity
        (corePosteriorNumerator κ α c t z)
        (outsidePosteriorNumerator κ α c t z)
        (corePosteriorDenominatorReal κ α c t z)
        (outsidePosteriorDenominatorReal κ α c t z) := by
  unfold posteriorVelocity fullVelocity branchVelocity
  rw [posteriorNumerator_decomposition hc ht z,
    posteriorDenominatorReal_decomposition hc ht z]

/-- Whenever both concrete branch denominators are positive, the real radial
posterior velocity is their denominator-weighted mixture. -/
theorem posteriorVelocity_eq_weighted_branches
    {κ α c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ)
    (hcore : 0 < corePosteriorDenominatorReal κ α c t z)
    (houtside : 0 < outsidePosteriorDenominatorReal κ α c t z) :
    posteriorVelocity κ c t z =
      corePosteriorWeight
          (corePosteriorDenominatorReal κ α c t z)
          (outsidePosteriorDenominatorReal κ α c t z) •
        corePosteriorVelocity κ α c t z +
      outsidePosteriorWeight
          (corePosteriorDenominatorReal κ α c t z)
          (outsidePosteriorDenominatorReal κ α c t z) •
        outsidePosteriorVelocity κ α c t z := by
  rw [posteriorVelocity_eq_fullVelocity hc ht z]
  exact fullVelocity_eq_weighted_branches
    (ne_of_gt hcore) (ne_of_gt houtside)
    (ne_of_gt (add_pos hcore houtside))

/-- Concrete form of the core-only approximation error. -/
theorem posteriorVelocity_sub_corePosteriorVelocity
    {κ α c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ)
    (hcore : 0 < corePosteriorDenominatorReal κ α c t z)
    (houtside : 0 < outsidePosteriorDenominatorReal κ α c t z) :
    posteriorVelocity κ c t z - corePosteriorVelocity κ α c t z =
      outsidePosteriorWeight
          (corePosteriorDenominatorReal κ α c t z)
          (outsidePosteriorDenominatorReal κ α c t z) •
        (outsidePosteriorVelocity κ α c t z -
          corePosteriorVelocity κ α c t z) := by
  rw [posteriorVelocity_eq_fullVelocity hc ht z]
  exact fullVelocity_sub_coreVelocity
    (ne_of_gt hcore) (ne_of_gt houtside)
    (ne_of_gt (add_pos hcore houtside))

/-- Fully instantiated branch-mixture identity with branch positivity derived
from the radial source geometry rather than assumed. -/
theorem posteriorVelocity_eq_weighted_branches_radial
    {κ α c t : ℝ} (hκ : 0 < κ) (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18) (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    posteriorVelocity κ c t z =
      corePosteriorWeight
          (corePosteriorDenominatorReal κ α c t z)
          (outsidePosteriorDenominatorReal κ α c t z) •
        corePosteriorVelocity κ α c t z +
      outsidePosteriorWeight
          (corePosteriorDenominatorReal κ α c t z)
          (outsidePosteriorDenominatorReal κ α c t z) •
        outsidePosteriorVelocity κ α c t z := by
  exact posteriorVelocity_eq_weighted_branches hc ht z
    (corePosteriorDenominatorReal_pos hκ hκsmall hc ht z)
    (outsidePosteriorDenominatorReal_pos hκ hκsmall hα hc ht z)

/-- Norm-level concrete branch error.  This is the exact scalar gate that the
terminal separation/tightness argument must drive to zero. -/
theorem norm_posteriorVelocity_sub_corePosteriorVelocity_radial
    {κ α c t : ℝ} (hκ : 0 < κ) (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18) (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    ‖posteriorVelocity κ c t z - corePosteriorVelocity κ α c t z‖ =
      outsidePosteriorWeight
          (corePosteriorDenominatorReal κ α c t z)
          (outsidePosteriorDenominatorReal κ α c t z) *
        ‖outsidePosteriorVelocity κ α c t z -
          corePosteriorVelocity κ α c t z‖ := by
  rw [posteriorVelocity_eq_fullVelocity hc ht z]
  exact norm_fullVelocity_sub_coreVelocity
    (corePosteriorDenominatorReal_pos hκ hκsmall hc ht z)
    (outsidePosteriorDenominatorReal_pos hκ hκsmall hα hc ht z)

/-- Concrete posterior-weight ratio gate.  A later separation theorem only
needs to compare the actual outside denominator with the certified core lower
bound. -/
theorem outsidePosteriorWeight_le_denominator_ratio_radial
    {κ α c t : ℝ} (hκ : 0 < κ) (hκsmall : 4 * |κ| ≤ α)
    (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    outsidePosteriorWeight
        (corePosteriorDenominatorReal κ α c t z)
        (outsidePosteriorDenominatorReal κ α c t z) ≤
      outsidePosteriorDenominatorReal κ α c t z /
        corePosteriorDenominatorReal κ α c t z := by
  exact outsidePosteriorWeight_le_outside_div_core
    (corePosteriorDenominatorReal_pos hκ hκsmall hc ht z)
    (ENNReal.toReal_nonneg)

/-- Numerically stable concrete full/core comparison.  It uses the actual
outside numerator and denominator directly and never forms the potentially
ill-conditioned quotient `outsideNumerator / outsideDenominator`. -/
theorem norm_posteriorVelocity_sub_corePosteriorVelocity_le_direct
    {κ α c t : ℝ} (hκ : 0 < κ) (hκsmall : 4 * |κ| ≤ α)
    (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    ‖posteriorVelocity κ c t z - corePosteriorVelocity κ α c t z‖ ≤
      (corePosteriorDenominatorReal κ α c t z +
        outsidePosteriorDenominatorReal κ α c t z)⁻¹ *
          ‖outsidePosteriorNumerator κ α c t z‖ +
      (outsidePosteriorDenominatorReal κ α c t z /
        ((corePosteriorDenominatorReal κ α c t z +
            outsidePosteriorDenominatorReal κ α c t z) *
          corePosteriorDenominatorReal κ α c t z)) *
            ‖corePosteriorNumerator κ α c t z‖ := by
  rw [posteriorVelocity_eq_fullVelocity hc ht z]
  exact norm_fullVelocity_sub_coreVelocity_le_direct _ _
    (corePosteriorDenominatorReal_pos hκ hκsmall hc ht z)
    ENNReal.toReal_nonneg

end

end VPSP.RadialTwistPositiveNoiseVelocity

#print axioms VPSP.RadialTwistPositiveNoiseVelocity.posteriorDenominatorReal_pos
#print axioms VPSP.RadialTwistPositiveNoiseVelocity.posteriorDenominatorReal_decomposition
#print axioms VPSP.RadialTwistPositiveNoiseVelocity.posteriorVelocity_eq_weighted_branches
#print axioms VPSP.RadialTwistPositiveNoiseVelocity.posteriorVelocity_sub_corePosteriorVelocity
#print axioms VPSP.RadialTwistPositiveNoiseVelocity.posteriorVelocity_eq_weighted_branches_radial
#print axioms VPSP.RadialTwistPositiveNoiseVelocity.norm_posteriorVelocity_sub_corePosteriorVelocity_radial
#print axioms VPSP.RadialTwistPositiveNoiseVelocity.outsidePosteriorWeight_le_denominator_ratio_radial
#print axioms VPSP.RadialTwistPositiveNoiseVelocity.norm_posteriorVelocity_sub_corePosteriorVelocity_le_direct
