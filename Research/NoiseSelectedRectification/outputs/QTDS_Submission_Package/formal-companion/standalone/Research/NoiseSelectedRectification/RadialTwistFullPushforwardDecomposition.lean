import Research.NoiseSelectedRectification.RadialTwistCorePushforward

/-!
# Full radial-twist pushforward decomposition

This module decomposes the full Gaussian pushforward into the explicit core
density contribution and the pushforward of the complementary source mass.
The second term is retained exactly; it is never identified with zero, even
on the exact core image.

An abstract positive-kernel transform then records the only denominator
lower bound available without additional overlap or endpoint estimates: the
full transform dominates its core contribution pointwise.
-/

namespace VPSP.RadialTwistFullPushforwardDecomposition

open Set MeasureTheory
open scoped ENNReal NNReal
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCoreBounds
open VPSP.RadialTwistCoreJacobian
open VPSP.RadialTwistCoreInjectivity
open VPSP.RadialTwistCoreInverse
open VPSP.RadialTwistCorePosteriorGate
open VPSP.RadialTwistCorePushforward

noncomputable section

/-- The already identified density contribution from Gaussian source points
inside the radial core. -/
def coreContribution (κ α t : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (radialCoreImage κ α t)).withDensity
    (coreGaussianPushforwardDensity κ α t)

/-- The exact contribution of source points outside the radial core.  No
support-disjointness from `coreContribution` is asserted. -/
def outsideCoreContribution (κ α t : ℝ) : Measure (ℝ × ℝ) :=
  Measure.map (straightInterpolation κ t)
    (standardGaussianMeasure.restrict (radialCore κ α)ᶜ)

/-- Exact full-measure decomposition. -/
theorem full_pushforward_decomposition {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Measure.map (straightInterpolation κ t) standardGaussianMeasure =
      coreContribution κ α t + outsideCoreContribution κ α t := by
  have hsplit : standardGaussianMeasure.restrict (radialCore κ α) +
      standardGaussianMeasure.restrict (radialCore κ α)ᶜ =
        standardGaussianMeasure :=
    Measure.restrict_add_restrict_compl (measurableSet_radialCore κ α)
  rw [← hsplit]
  rw [Measure.map_add _ _ (measurable_straightInterpolation κ t)]
  rw [map_restrict_standardGaussian_eq_withDensity hκ hκsmall hα ht0 ht1]
  rfl

/-- The outside term is a nonnegative measure.  This makes explicit that it
can only add mass to nonnegative posterior denominators. -/
theorem outsideCoreContribution_nonnegative (κ α t : ℝ) :
    0 ≤ outsideCoreContribution κ α t := bot_le

/-- Mapping preserves the total mass of the outside source contribution. -/
theorem outsideCoreContribution_univ (κ α t : ℝ) :
    outsideCoreContribution κ α t Set.univ =
      standardGaussianMeasure ((radialCore κ α)ᶜ) := by
  unfold outsideCoreContribution
  rw [Measure.map_apply (measurable_straightInterpolation κ t) MeasurableSet.univ]
  simp

/-- The explicit core density measure is dominated by the full pushforward. -/
theorem coreContribution_le_full {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    coreContribution κ α t ≤
      Measure.map (straightInterpolation κ t) standardGaussianMeasure := by
  rw [full_pushforward_decomposition hκ hκsmall hα ht0 ht1]
  exact Measure.le_add_right le_rfl

/-- The complementary source contribution is likewise dominated by the full
pushforward; the two summands need not have disjoint target support. -/
theorem outsideCoreContribution_le_full {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    outsideCoreContribution κ α t ≤
      Measure.map (straightInterpolation κ t) standardGaussianMeasure := by
  rw [full_pushforward_decomposition hκ hκsmall hα ht0 ht1]
  exact Measure.le_add_left le_rfl

/-- Every nonnegative test integral against the full pushforward is at least
its explicit core-density contribution. -/
theorem lintegral_coreContribution_le_full {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (g : ℝ × ℝ → ENNReal) :
    ∫⁻ y, g y ∂coreContribution κ α t ≤
      ∫⁻ y, g y
        ∂Measure.map (straightInterpolation κ t) standardGaussianMeasure :=
  lintegral_mono' (coreContribution_le_full hκ hκsmall hα ht0 ht1) le_rfl

/-- Abstract Mehler/OU-style positive-kernel transform.  `ENNReal` makes
kernel nonnegativity structural, without imposing endpoint-uniform bounds. -/
def positiveKernelTransform {X Y : Type*} [MeasurableSpace Y]
    (K : X → Y → ENNReal) (μ : Measure Y) (x : X) : ENNReal :=
  ∫⁻ y, K x y ∂μ

/-- Positive-kernel transforms preserve the exact core/outside additive
decomposition. -/
theorem positiveKernelTransform_decomposition {X : Type*} [MeasurableSpace X]
    {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (K : X → (ℝ × ℝ) → ENNReal) (x : X) :
    positiveKernelTransform K
        (Measure.map (straightInterpolation κ t) standardGaussianMeasure) x =
      positiveKernelTransform K (coreContribution κ α t) x +
        positiveKernelTransform K (outsideCoreContribution κ α t) x := by
  rw [full_pushforward_decomposition hκ hκsmall hα ht0 ht1]
  exact lintegral_add_measure _ _ _

/-- Pointwise denominator lower bound inherited by any nonnegative kernel,
including a Mehler kernel once supplied by a later module. -/
theorem positiveKernelTransform_core_le_full {X : Type*} [MeasurableSpace X]
    {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (K : X → (ℝ × ℝ) → ENNReal) (x : X) :
    positiveKernelTransform K (coreContribution κ α t) x ≤
      positiveKernelTransform K
        (Measure.map (straightInterpolation κ t) standardGaussianMeasure) x :=
  lintegral_coreContribution_le_full hκ hκsmall hα ht0 ht1 (K x)

/-- Strict positivity of a core kernel integral transfers to the full
denominator at the same parameter and evaluation point.  This remains a
pointwise statement, not a uniform endpoint estimate. -/
theorem positiveKernelTransform_full_pos_of_core_pos
    {X : Type*} [MeasurableSpace X]
    {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (K : X → (ℝ × ℝ) → ENNReal) (x : X)
    (hcore : 0 < positiveKernelTransform K (coreContribution κ α t) x) :
    0 < positiveKernelTransform K
      (Measure.map (straightInterpolation κ t) standardGaussianMeasure) x :=
  hcore.trans_le
    (positiveKernelTransform_core_le_full
      hκ hκsmall hα ht0 ht1 K x)

end

end VPSP.RadialTwistFullPushforwardDecomposition

#print axioms VPSP.RadialTwistFullPushforwardDecomposition.full_pushforward_decomposition
#print axioms VPSP.RadialTwistFullPushforwardDecomposition.outsideCoreContribution_univ
#print axioms VPSP.RadialTwistFullPushforwardDecomposition.lintegral_coreContribution_le_full
#print axioms VPSP.RadialTwistFullPushforwardDecomposition.positiveKernelTransform_core_le_full
