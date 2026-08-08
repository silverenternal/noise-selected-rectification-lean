import Research.NoiseSelectedRectification.RadialTwistOUCoreBoundaryLayer
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Explicit interior margin for the radial-twist core

This file discharges the core-membership obligation left by the OU boundary
layer.  If `x0` lies `delta` below the squared-radius threshold, then a source
chart `x0 + (1-t) xi` remains in the core under the explicit quadratic budget

`4 ||x0|| (1-t) R + 2 (1-t)^2 R^2 <= delta`.

The constants account honestly for Mathlib's product max norm versus the
Euclidean squared radius.  The file also packages the corresponding closed
source chart as a nonempty measurable set and connects the margin directly to
the existing two-sided OU centre estimate.
-/

namespace VPSP.RadialTwistCoreInteriorMargin

open Set
open VPSP.GaussianRadialTwist
open VPSP.RadialTwistCoreInjectivity
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedInjectivity
open VPSP.RadialTwistOUCoreBoundaryLayer
open VPSP.PlanarEnergyNormBridge

noncomputable section

/-- Named squared-radius threshold of the LC2 core. -/
def coreThreshold (κ α : ℝ) : ℝ := 4 + α / |κ|

theorem radialCore_eq_sublevel (κ α : ℝ) :
    radialCore κ α = {x | radiusSquared x ≤ coreThreshold κ α} := by
  rfl

/-- Product-norm perturbation bound for the Euclidean squared radius.  The
dimension-two constants are explicit. -/
theorem radiusSquared_add_le
    (x v : ℝ × ℝ) :
    radiusSquared (x + v) ≤
      radiusSquared x + 4 * ‖x‖ * ‖v‖ + 2 * ‖v‖ ^ 2 := by
  have hx := coordinate_abs_le_productNorm x
  have hv := coordinate_abs_le_productNorm v
  have hprod1 : x.1 * v.1 ≤ ‖x‖ * ‖v‖ := by
    calc
      x.1 * v.1 ≤ |x.1 * v.1| := le_abs_self _
      _ = |x.1| * |v.1| := abs_mul _ _
      _ ≤ ‖x‖ * ‖v‖ :=
        mul_le_mul hx.1 hv.1 (abs_nonneg _) (norm_nonneg _)
  have hprod2 : x.2 * v.2 ≤ ‖x‖ * ‖v‖ := by
    calc
      x.2 * v.2 ≤ |x.2 * v.2| := le_abs_self _
      _ = |x.2| * |v.2| := abs_mul _ _
      _ ≤ ‖x‖ * ‖v‖ :=
        mul_le_mul hx.2 hv.2 (abs_nonneg _) (norm_nonneg _)
  have hrv := radiusSquared_le_two_productNormSq v
  unfold radiusSquared at hrv ⊢
  change (x.1 + v.1) ^ 2 + (x.2 + v.2) ^ 2 ≤
    x.1 ^ 2 + x.2 ^ 2 + 4 * ‖x‖ * ‖v‖ + 2 * ‖v‖ ^ 2
  nlinarith

/-- Exact quadratic core-margin budget for one boundary-layer coordinate. -/
theorem coreBoundaryLayerPoint_mem_radialCore_of_margin
    {κ α δ t : ℝ} {x0 ξ : ℝ × ℝ}
    (_hδ : 0 < δ)
    (hmargin : radiusSquared x0 ≤ coreThreshold κ α - δ)
    (ht1 : t ≤ 1)
    (hbudget :
      4 * ‖x0‖ * ((1 - t) * ‖ξ‖) +
        2 * ((1 - t) * ‖ξ‖) ^ 2 ≤ δ) :
    coreBoundaryLayerPoint t x0 ξ ∈ radialCore κ α := by
  have hradius := radiusSquared_add_le x0 ((1 - t) • ξ)
  have hnorm : ‖(1 - t) • ξ‖ = (1 - t) * ‖ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht1)]
  rw [hnorm] at hradius
  change radiusSquared (coreBoundaryLayerPoint t x0 ξ) ≤ coreThreshold κ α
  unfold coreBoundaryLayerPoint
  nlinarith

/-- Uniform radius-`R` version of the quadratic margin budget. -/
theorem coreBoundaryLayerPoint_mem_radialCore_of_radius
    {κ α δ t R : ℝ} {x0 ξ : ℝ × ℝ}
    (hδ : 0 < δ)
    (hmargin : radiusSquared x0 ≤ coreThreshold κ α - δ)
    (ht1 : t ≤ 1)
    (hR : 0 ≤ R)
    (hξ : ‖ξ‖ ≤ R)
    (hbudget :
      4 * ‖x0‖ * ((1 - t) * R) +
        2 * ((1 - t) * R) ^ 2 ≤ δ) :
    coreBoundaryLayerPoint t x0 ξ ∈ radialCore κ α := by
  have hε : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hu0 : 0 ≤ (1 - t) * ‖ξ‖ := mul_nonneg hε (norm_nonneg _)
  have hU0 : 0 ≤ (1 - t) * R := mul_nonneg hε hR
  have huU : (1 - t) * ‖ξ‖ ≤ (1 - t) * R :=
    mul_le_mul_of_nonneg_left hξ hε
  have hlinear :
      4 * ‖x0‖ * ((1 - t) * ‖ξ‖) ≤
        4 * ‖x0‖ * ((1 - t) * R) := by
    gcongr
  have hsquare :
      ((1 - t) * ‖ξ‖) ^ 2 ≤ ((1 - t) * R) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr huU)
      (add_nonneg hU0 hu0)]
  apply coreBoundaryLayerPoint_mem_radialCore_of_margin hδ hmargin ht1
  nlinarith

/-- A closed-form safe radius in the scaled coordinate `u=(1-t)R`. -/
def safeScaledRadius (x0 : ℝ × ℝ) (δ : ℝ) : ℝ :=
  min 1 (δ / (4 * ‖x0‖ + 2))

theorem safeScaledRadius_pos {x0 : ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ) :
    0 < safeScaledRadius x0 δ := by
  unfold safeScaledRadius
  apply lt_min (by norm_num)
  exact div_pos hδ (by positivity)

/-- The closed-form radius implies the exact quadratic budget. -/
theorem quadratic_budget_of_le_safeScaledRadius
    {x0 : ℝ × ℝ} {δ u : ℝ}
    (_hδ : 0 < δ) (hu0 : 0 ≤ u)
    (hu : u ≤ safeScaledRadius x0 δ) :
    4 * ‖x0‖ * u + 2 * u ^ 2 ≤ δ := by
  have hu1 : u ≤ 1 := hu.trans (min_le_left _ _)
  have hudiv : u ≤ δ / (4 * ‖x0‖ + 2) :=
    hu.trans (min_le_right _ _)
  have hden : 0 < 4 * ‖x0‖ + 2 := by positivity
  have hlinear : (4 * ‖x0‖ + 2) * u ≤ δ :=
    by simpa [mul_comm] using (le_div_iff₀ hden).mp hudiv
  have husq : u ^ 2 ≤ u := by nlinarith
  nlinarith

/-- Convenient explicit core-membership gate: it is enough to bound the
scaled chart radius by `safeScaledRadius`. -/
theorem coreBoundaryLayerPoint_mem_radialCore_of_safeRadius
    {κ α δ t R : ℝ} {x0 ξ : ℝ × ℝ}
    (hδ : 0 < δ)
    (hmargin : radiusSquared x0 ≤ coreThreshold κ α - δ)
    (ht1 : t ≤ 1)
    (hR : 0 ≤ R)
    (hξ : ‖ξ‖ ≤ R)
    (hsafe : (1 - t) * R ≤ safeScaledRadius x0 δ) :
    coreBoundaryLayerPoint t x0 ξ ∈ radialCore κ α := by
  apply coreBoundaryLayerPoint_mem_radialCore_of_radius
    hδ hmargin ht1 hR hξ
  exact quadratic_budget_of_le_safeScaledRadius hδ
    (mul_nonneg (sub_nonneg.mpr ht1) hR) hsafe

/-- Closed source chart obtained by translating and scaling a product-norm
closed ball. -/
def coreBoundaryLayerSourceSet (t : ℝ) (x0 : ℝ × ℝ) (R : ℝ) :
    Set (ℝ × ℝ) :=
  coreBoundaryLayerPoint t x0 '' Metric.closedBall (0, 0) R

theorem continuous_coreBoundaryLayerPoint (t : ℝ) (x0 : ℝ × ℝ) :
    Continuous (coreBoundaryLayerPoint t x0) := by
  unfold coreBoundaryLayerPoint
  fun_prop

/-- The closed source chart is compact and hence measurable. -/
theorem isCompact_coreBoundaryLayerSourceSet (t : ℝ) (x0 : ℝ × ℝ) (R : ℝ) :
    IsCompact (coreBoundaryLayerSourceSet t x0 R) := by
  unfold coreBoundaryLayerSourceSet
  exact (isCompact_closedBall (0, 0) R).image
    (continuous_coreBoundaryLayerPoint t x0)

theorem measurableSet_coreBoundaryLayerSourceSet (t : ℝ) (x0 : ℝ × ℝ) (R : ℝ) :
    MeasurableSet (coreBoundaryLayerSourceSet t x0 R) :=
  (isCompact_coreBoundaryLayerSourceSet t x0 R).measurableSet

/-- Every nonnegative-radius chart is nonempty and contains its base point. -/
theorem base_mem_coreBoundaryLayerSourceSet
    {t R : ℝ} (x0 : ℝ × ℝ) (hR : 0 ≤ R) :
    x0 ∈ coreBoundaryLayerSourceSet t x0 R := by
  refine ⟨(0, 0), ?_, ?_⟩
  · simpa using hR
  · simp [coreBoundaryLayerPoint]

theorem coreBoundaryLayerSourceSet_nonempty
    {t R : ℝ} (x0 : ℝ × ℝ) (hR : 0 ≤ R) :
    (coreBoundaryLayerSourceSet t x0 R).Nonempty :=
  ⟨x0, base_mem_coreBoundaryLayerSourceSet x0 hR⟩

/-- Under the explicit safe-radius budget, the entire measurable local source
chart lies inside the radial core. -/
theorem coreBoundaryLayerSourceSet_subset_radialCore
    {κ α δ t R : ℝ} {x0 : ℝ × ℝ}
    (hδ : 0 < δ)
    (hmargin : radiusSquared x0 ≤ coreThreshold κ α - δ)
    (ht1 : t ≤ 1)
    (hR : 0 ≤ R)
    (hsafe : (1 - t) * R ≤ safeScaledRadius x0 δ) :
    coreBoundaryLayerSourceSet t x0 R ⊆ radialCore κ α := by
  rintro x ⟨ξ, hξ, rfl⟩
  have hξnorm : ‖ξ‖ ≤ R := by
    change dist ξ 0 ≤ R at hξ
    simpa [dist_zero] using hξ
  exact coreBoundaryLayerPoint_mem_radialCore_of_safeRadius
    hδ hmargin ht1 hR hξnorm hsafe

/-- Direct composition with the OU boundary-layer theorem: the interior
margin supplies the formerly external membership assumption. -/
theorem ouContractedInterpolation_boundaryLayer_two_sided_of_interior_margin
    {κ α c t δ R : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hδ : 0 < δ)
    {x0 ξ : ℝ × ℝ}
    (hmargin : radiusSquared x0 ≤ coreThreshold κ α - δ)
    (hR : 0 ≤ R) (hξ : ‖ξ‖ ≤ R)
    (hsafe : (1 - t) * R ≤ safeScaledRadius x0 δ) :
    (((1 - t) * ouRetainedScale c + t - 18 * α * t) *
        (1 - t) * ‖ξ‖ ≤
      ‖ouContractedInterpolation κ c t (coreBoundaryLayerPoint t x0 ξ) -
        ouContractedInterpolation κ c t x0‖) ∧
    (‖ouContractedInterpolation κ c t (coreBoundaryLayerPoint t x0 ξ) -
        ouContractedInterpolation κ c t x0‖ ≤
      ((1 - t) * ouRetainedScale c + t * (1 + 18 * α)) *
        (1 - t) * ‖ξ‖) := by
  have hx0 : x0 ∈ radialCore κ α := by
    change radiusSquared x0 ≤ coreThreshold κ α
    linarith
  have hx := coreBoundaryLayerPoint_mem_radialCore_of_safeRadius
    hδ hmargin ht1 hR hξ hsafe
  exact ouContractedInterpolation_boundaryLayer_two_sided
    hκ hκsmall hc0 hc1 ht0 ht1 hx0 hx

end

end VPSP.RadialTwistCoreInteriorMargin

#print axioms VPSP.RadialTwistCoreInteriorMargin.radiusSquared_add_le
#print axioms VPSP.RadialTwistCoreInteriorMargin.coreBoundaryLayerPoint_mem_radialCore_of_margin
#print axioms VPSP.RadialTwistCoreInteriorMargin.coreBoundaryLayerPoint_mem_radialCore_of_safeRadius
#print axioms VPSP.RadialTwistCoreInteriorMargin.measurableSet_coreBoundaryLayerSourceSet
#print axioms VPSP.RadialTwistCoreInteriorMargin.coreBoundaryLayerSourceSet_subset_radialCore
#print axioms VPSP.RadialTwistCoreInteriorMargin.ouContractedInterpolation_boundaryLayer_two_sided_of_interior_margin
