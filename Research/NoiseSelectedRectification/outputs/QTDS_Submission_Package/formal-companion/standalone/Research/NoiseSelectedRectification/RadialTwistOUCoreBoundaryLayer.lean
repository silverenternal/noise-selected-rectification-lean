import Research.NoiseSelectedRectification.RadialTwistOUContractedInjectivity

/-!
# Core boundary layer for the OU-contracted centre

Let `epsilon = 1-t` and write a source point near a core reference point as

`x = x0 + epsilon xi`.

This file proves the exact centre expansion, two-sided centre-distance budget,
and the `O(epsilon)` numerator cancellation needed before a posterior quotient
argument.  It deliberately stops before claiming a Gaussian-mass asymptotic.
To turn these geometric sandwiches into `mass ~ epsilon^2`, a later measure
module must prove the two-dimensional translated-dilation formula and uniform
upper/lower bounds for the Gaussian density on the selected local core chart.
No such measure lemma is assumed here.
-/

namespace VPSP.RadialTwistOUCoreBoundaryLayer

open Set
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCoreInjectivity
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedInjectivity

noncomputable section

/-- Source chart at the natural endpoint scale `epsilon=1-t`. -/
def coreBoundaryLayerPoint (t : ℝ) (x0 ξ : ℝ × ℝ) : ℝ × ℝ :=
  x0 + (1 - t) • ξ

theorem coreBoundaryLayerPoint_sub_base (t : ℝ) (x0 ξ : ℝ × ℝ) :
    coreBoundaryLayerPoint t x0 ξ - x0 = (1 - t) • ξ := by
  simp [coreBoundaryLayerPoint]

theorem norm_coreBoundaryLayerPoint_sub_base
    {t : ℝ} (ht1 : t ≤ 1) (x0 ξ : ℝ × ℝ) :
    ‖coreBoundaryLayerPoint t x0 ξ - x0‖ = (1 - t) * ‖ξ‖ := by
  rw [coreBoundaryLayerPoint_sub_base, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht1)]

/-- The target twist is upper-Lipschitz on the core.  This is derived from the
actual displacement derivative budget, not from radius preservation. -/
theorem affineRadialTwist_lipschitz_on_core
    {κ α : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    {x y : ℝ × ℝ}
    (hx : x ∈ radialCore κ α) (hy : y ∈ radialCore κ α) :
    ‖affineRadialTwist κ y - affineRadialTwist κ x‖ ≤
      (1 + 18 * α) * ‖y - x‖ := by
  have hdisp := affineDisplacement_lipschitz_on_core hκ hκsmall hx hy
  have hrepr :
      affineRadialTwist κ y - affineRadialTwist κ x =
        (y - x) + (affineDisplacement κ y - affineDisplacement κ x) := by
    ext <;> simp [affineDisplacement] <;> ring
  rw [hrepr]
  calc
    ‖(y - x) + (affineDisplacement κ y - affineDisplacement κ x)‖ ≤
        ‖y - x‖ + ‖affineDisplacement κ y - affineDisplacement κ x‖ :=
      norm_add_le _ _
    _ ≤ ‖y - x‖ + 18 * α * ‖y - x‖ := add_le_add (le_refl _) hdisp
    _ = (1 + 18 * α) * ‖y - x‖ := by ring

/-- Matching upper-Lipschitz budget for the OU-contracted centre. -/
theorem ouContractedInterpolation_upper_lipschitz_on_core
    {κ α c t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {x y : ℝ × ℝ}
    (hx : x ∈ radialCore κ α) (hy : y ∈ radialCore κ α) :
    ‖ouContractedInterpolation κ c t y -
        ouContractedInterpolation κ c t x‖ ≤
      ((1 - t) * ouRetainedScale c + t * (1 + 18 * α)) * ‖y - x‖ := by
  have htwist := affineRadialTwist_lipschitz_on_core hκ hκsmall hx hy
  have hs := ouRetainedScale_mem_Icc hc0 hc1
  have hrepr :
      ouContractedInterpolation κ c t y -
          ouContractedInterpolation κ c t x =
        ((1 - t) * ouRetainedScale c) • (y - x) +
          t • (affineRadialTwist κ y - affineRadialTwist κ x) := by
    ext <;>
      simp [ouContractedInterpolation, smul_eq_mul] <;>
      ring
  rw [hrepr]
  calc
    ‖((1 - t) * ouRetainedScale c) • (y - x) +
        t • (affineRadialTwist κ y - affineRadialTwist κ x)‖ ≤
      ‖((1 - t) * ouRetainedScale c) • (y - x)‖ +
        ‖t • (affineRadialTwist κ y - affineRadialTwist κ x)‖ := norm_add_le _ _
    _ = ((1 - t) * ouRetainedScale c) * ‖y - x‖ +
        t * ‖affineRadialTwist κ y - affineRadialTwist κ x‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ht0,
        abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hs.1)]
    _ ≤ ((1 - t) * ouRetainedScale c) * ‖y - x‖ +
        t * ((1 + 18 * α) * ‖y - x‖) := by
      gcongr
    _ = ((1 - t) * ouRetainedScale c + t * (1 + 18 * α)) * ‖y - x‖ := by
      ring

/-- Exact endpoint drift of the reference centre. -/
theorem ouContractedInterpolation_base_sub_target
    (κ c t : ℝ) (x0 : ℝ × ℝ) :
    ouContractedInterpolation κ c t x0 - affineRadialTwist κ x0 =
      (1 - t) •
        (ouRetainedScale c • x0 - affineRadialTwist κ x0) := by
  ext <;>
    simp [ouContractedInterpolation, smul_eq_mul] <;>
    ring

theorem norm_ouContractedInterpolation_base_sub_target
    {κ c t : ℝ} (ht1 : t ≤ 1) (x0 : ℝ × ℝ) :
    ‖ouContractedInterpolation κ c t x0 - affineRadialTwist κ x0‖ =
      (1 - t) * ‖ouRetainedScale c • x0 - affineRadialTwist κ x0‖ := by
  rw [ouContractedInterpolation_base_sub_target, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht1)]

/-- Exact expansion of the contracted centre around a local root chart. -/
theorem ouContractedInterpolation_boundaryLayer_expansion
    (κ c t : ℝ) (x0 ξ : ℝ × ℝ) :
    ouContractedInterpolation κ c t (coreBoundaryLayerPoint t x0 ξ) -
        affineRadialTwist κ x0 =
      (1 - t) •
          (ouRetainedScale c • x0 - affineRadialTwist κ x0) +
        ((1 - t) ^ 2 * ouRetainedScale c) • ξ +
        t • (affineRadialTwist κ (coreBoundaryLayerPoint t x0 ξ) -
          affineRadialTwist κ x0) := by
  ext <;>
    simp [ouContractedInterpolation, coreBoundaryLayerPoint, smul_eq_mul] <;>
    ring

/-- Exact centre increment within the boundary-layer chart. -/
theorem ouContractedInterpolation_boundaryLayer_sub_base
    (κ c t : ℝ) (x0 ξ : ℝ × ℝ) :
    ouContractedInterpolation κ c t (coreBoundaryLayerPoint t x0 ξ) -
        ouContractedInterpolation κ c t x0 =
      ((1 - t) ^ 2 * ouRetainedScale c) • ξ +
        t • (affineRadialTwist κ (coreBoundaryLayerPoint t x0 ξ) -
          affineRadialTwist κ x0) := by
  ext <;>
    simp [ouContractedInterpolation, coreBoundaryLayerPoint, smul_eq_mul] <;>
    ring

/-- Two-sided centre-distance sandwich at the natural endpoint scale. -/
theorem ouContractedInterpolation_boundaryLayer_two_sided
    {κ α c t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {x0 ξ : ℝ × ℝ}
    (hx0 : x0 ∈ radialCore κ α)
    (hx : coreBoundaryLayerPoint t x0 ξ ∈ radialCore κ α) :
    (((1 - t) * ouRetainedScale c + t - 18 * α * t) *
        (1 - t) * ‖ξ‖ ≤
      ‖ouContractedInterpolation κ c t (coreBoundaryLayerPoint t x0 ξ) -
        ouContractedInterpolation κ c t x0‖) ∧
    (‖ouContractedInterpolation κ c t (coreBoundaryLayerPoint t x0 ξ) -
        ouContractedInterpolation κ c t x0‖ ≤
      ((1 - t) * ouRetainedScale c + t * (1 + 18 * α)) *
        (1 - t) * ‖ξ‖) := by
  have hlower := ouContractedInterpolation_lower_lipschitz_on_core
    hκ hκsmall hc0 hc1 ht0 ht1 hx0 hx
  have hupper := ouContractedInterpolation_upper_lipschitz_on_core
    hκ hκsmall hc0 hc1 ht0 ht1 hx0 hx
  rw [norm_coreBoundaryLayerPoint_sub_base ht1] at hlower hupper
  exact ⟨by simpa [mul_assoc] using hlower, by simpa [mul_assoc] using hupper⟩

/-- Exact numerator identity when the observation is centred at the reference
root `z=G_(c,t)(x0)`. -/
theorem target_sub_rootCenter_boundaryLayer
    (κ c t : ℝ) (x0 ξ : ℝ × ℝ) :
    affineRadialTwist κ (coreBoundaryLayerPoint t x0 ξ) -
        ouContractedInterpolation κ c t x0 =
      (affineRadialTwist κ (coreBoundaryLayerPoint t x0 ξ) -
        affineRadialTwist κ x0) +
      (1 - t) •
        (affineRadialTwist κ x0 - ouRetainedScale c • x0) := by
  ext <;>
    simp [ouContractedInterpolation, smul_eq_mul] <;>
    ring

/-- The unnormalized posterior numerator is `O(1-t)` on a core boundary-layer
chart. -/
theorem norm_target_sub_rootCenter_boundaryLayer_le
    {κ α c t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (_hc0 : 0 ≤ c) (_hc1 : c ≤ 1)
    (_ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {x0 ξ : ℝ × ℝ}
    (hx0 : x0 ∈ radialCore κ α)
    (hx : coreBoundaryLayerPoint t x0 ξ ∈ radialCore κ α) :
    ‖affineRadialTwist κ (coreBoundaryLayerPoint t x0 ξ) -
        ouContractedInterpolation κ c t x0‖ ≤
      (1 - t) * ((1 + 18 * α) * ‖ξ‖ +
        ‖affineRadialTwist κ x0 - ouRetainedScale c • x0‖) := by
  have htwist := affineRadialTwist_lipschitz_on_core hκ hκsmall hx0 hx
  rw [norm_coreBoundaryLayerPoint_sub_base ht1] at htwist
  rw [target_sub_rootCenter_boundaryLayer]
  calc
    ‖(affineRadialTwist κ (coreBoundaryLayerPoint t x0 ξ) -
        affineRadialTwist κ x0) +
        (1 - t) • (affineRadialTwist κ x0 - ouRetainedScale c • x0)‖ ≤
      ‖affineRadialTwist κ (coreBoundaryLayerPoint t x0 ξ) -
        affineRadialTwist κ x0‖ +
      ‖(1 - t) • (affineRadialTwist κ x0 - ouRetainedScale c • x0)‖ :=
        norm_add_le _ _
    _ ≤ (1 + 18 * α) * ((1 - t) * ‖ξ‖) +
        (1 - t) * ‖affineRadialTwist κ x0 - ouRetainedScale c • x0‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht1)]
      gcongr
    _ = (1 - t) * ((1 + 18 * α) * ‖ξ‖ +
        ‖affineRadialTwist κ x0 - ouRetainedScale c • x0‖) := by ring

/-- After the analytic numerator normalization by `(1-t)^{-1}`, the local
boundary-layer numerator remains uniformly bounded. -/
theorem norm_normalized_target_sub_rootCenter_boundaryLayer_le
    {κ α c t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    {x0 ξ : ℝ × ℝ}
    (hx0 : x0 ∈ radialCore κ α)
    (hx : coreBoundaryLayerPoint t x0 ξ ∈ radialCore κ α) :
    ‖(1 - t)⁻¹ •
        (affineRadialTwist κ (coreBoundaryLayerPoint t x0 ξ) -
          ouContractedInterpolation κ c t x0)‖ ≤
      (1 + 18 * α) * ‖ξ‖ +
        ‖affineRadialTwist κ x0 - ouRetainedScale c • x0‖ := by
  have hraw := norm_target_sub_rootCenter_boundaryLayer_le
    hκ hκsmall hc0 hc1 ht0 ht1.le hx0 hx
  have hε : 0 < 1 - t := sub_pos.mpr ht1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
  calc
    (1 - t)⁻¹ *
        ‖affineRadialTwist κ (coreBoundaryLayerPoint t x0 ξ) -
          ouContractedInterpolation κ c t x0‖ ≤
      (1 - t)⁻¹ * ((1 - t) * ((1 + 18 * α) * ‖ξ‖ +
        ‖affineRadialTwist κ x0 - ouRetainedScale c • x0‖)) :=
      mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hε.le)
    _ = (1 + 18 * α) * ‖ξ‖ +
        ‖affineRadialTwist κ x0 - ouRetainedScale c • x0‖ := by
      field_simp [ne_of_gt hε]

/-!
## Remaining measure boundary

The theorems above give a source chart of radius `O(1-t)`, a two-sided centre
image sandwich of radius `O(1-t)`, and a normalized numerator bounded uniformly
for bounded `xi`.  A rigorous statement that its Gaussian source mass is
bounded above and below by constants times `(1-t)^2` still requires:

1. a translated two-dimensional dilation formula for the selected measurable
   chart (ball or box);
2. proof that this chart remains in the core, expressed through an explicit
   interior margin for `x0`; and
3. uniform positive lower and finite upper bounds on the Gaussian density over
   that chart.

These obligations are now discharged in
`TranslatedDilatedGaussianMass.lean`, `RadialTwistCoreInteriorMargin.lean`,
and their composition `RadialTwistLocalCorePosterior.lean`.  They remain
separate from this geometry-only module so the dependency direction stays
acyclic.  Whole-outside domination and the integrated numerator quotient are
still open.
-/

end

end VPSP.RadialTwistOUCoreBoundaryLayer

#print axioms VPSP.RadialTwistOUCoreBoundaryLayer.affineRadialTwist_lipschitz_on_core
#print axioms VPSP.RadialTwistOUCoreBoundaryLayer.ouContractedInterpolation_upper_lipschitz_on_core
#print axioms VPSP.RadialTwistOUCoreBoundaryLayer.ouContractedInterpolation_boundaryLayer_expansion
#print axioms VPSP.RadialTwistOUCoreBoundaryLayer.ouContractedInterpolation_boundaryLayer_two_sided
#print axioms VPSP.RadialTwistOUCoreBoundaryLayer.norm_target_sub_rootCenter_boundaryLayer_le
#print axioms VPSP.RadialTwistOUCoreBoundaryLayer.norm_normalized_target_sub_rootCenter_boundaryLayer_le
