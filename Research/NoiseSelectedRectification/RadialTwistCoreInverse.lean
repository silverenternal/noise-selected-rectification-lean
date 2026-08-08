import Research.NoiseSelectedRectification.RadialTwistCoreInjectivity

/-!
# Inverse of the straight interpolation on its core image

This module turns the LC2 lower-Lipschitz and injectivity estimates into a
quantitative inverse, with the exact domain kept visible.  The inverse is
defined only relative to

`straightInterpolation κ t '' radialCore κ α`.

No statement below claims that the interpolation is surjective on the whole
plane.  For `alpha < 1/18`, the inverse on the core image has Lipschitz factor
`(1 - 18 * alpha)⁻¹`, and the two compositions satisfy `Set.InvOn`.
-/

namespace VPSP.RadialTwistCoreInverse

open Set
open VPSP.RadialTwistCoreJacobian
open VPSP.RadialTwistCoreInjectivity

noncomputable section

/-- Exact image of the Euclidean-radius core under the straight
interpolation. -/
def radialCoreImage (κ α t : ℝ) : Set (ℝ × ℝ) :=
  straightInterpolation κ t '' radialCore κ α

/-- Choice inverse relative to the radial core.  Its useful laws are valid on
`radialCoreImage`; values outside that image carry no mathematical claim. -/
def straightInterpolationCoreInverse (κ α t : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  Function.invFunOn (straightInterpolation κ t) (radialCore κ α)

/-- The inverse and interpolation are mutual inverses between the core and
its exact image. -/
theorem straightInterpolationCoreInverse_invOn
    {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Set.InvOn (straightInterpolationCoreInverse κ α t)
      (straightInterpolation κ t)
      (radialCore κ α) (radialCoreImage κ α t) := by
  have hinj := straightInterpolation_injectiveOn_radialCore
    hκ hκsmall hα ht0 ht1
  exact hinj.bijOn_image.invOn_invFunOn

/-- Explicit `inverse ∘ interpolation = id` law on the core. -/
theorem straightInterpolationCoreInverse_left
    {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {x : ℝ × ℝ} (hx : x ∈ radialCore κ α) :
    straightInterpolationCoreInverse κ α t (straightInterpolation κ t x) = x :=
  (straightInterpolationCoreInverse_invOn hκ hκsmall hα ht0 ht1).1 hx

/-- Explicit `interpolation ∘ inverse = id` law on the core image. -/
theorem straightInterpolationCoreInverse_right
    {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {y : ℝ × ℝ} (hy : y ∈ radialCoreImage κ α t) :
    straightInterpolation κ t (straightInterpolationCoreInverse κ α t y) = y :=
  (straightInterpolationCoreInverse_invOn hκ hκsmall hα ht0 ht1).2 hy

/-- The chosen inverse maps every point of the core image back into the
original core. -/
theorem straightInterpolationCoreInverse_mem_core
    {κ α t : ℝ} {y : ℝ × ℝ}
    (hy : y ∈ radialCoreImage κ α t) :
    straightInterpolationCoreInverse κ α t y ∈ radialCore κ α := by
  exact Function.invFunOn_mem hy

/-- Quantitative inverse Lipschitz estimate on the exact core image. -/
theorem straightInterpolationCoreInverse_lipschitz_on_image
    {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {u v : ℝ × ℝ}
    (hu : u ∈ radialCoreImage κ α t)
    (hv : v ∈ radialCoreImage κ α t) :
    ‖straightInterpolationCoreInverse κ α t v -
        straightInterpolationCoreInverse κ α t u‖ ≤
      (1 - 18 * α)⁻¹ * ‖v - u‖ := by
  let x := straightInterpolationCoreInverse κ α t u
  let y := straightInterpolationCoreInverse κ α t v
  have hx : x ∈ radialCore κ α :=
    straightInterpolationCoreInverse_mem_core hu
  have hy : y ∈ radialCore κ α :=
    straightInterpolationCoreInverse_mem_core hv
  have hlower := straightInterpolation_lower_lipschitz_on_core
    hκ hκsmall ht0 ht1 hx hy
  have hleft := straightInterpolationCoreInverse_right hκ hκsmall hα ht0 ht1 hu
  have hright := straightInterpolationCoreInverse_right hκ hκsmall hα ht0 ht1 hv
  change (1 - 18 * α) * ‖y - x‖ ≤
    ‖straightInterpolation κ t y - straightInterpolation κ t x‖ at hlower
  rw [hleft, hright] at hlower
  have hfactor : 0 < 1 - 18 * α := by nlinarith
  change ‖y - x‖ ≤ (1 - 18 * α)⁻¹ * ‖v - u‖
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ hfactor).2 (by simpa [mul_comm] using hlower)

/-- Stability of inverse composition against any core reference point.  This
is useful when an image point has numerical or analytic perturbation measured
against `F_t(x)`. -/
theorem straightInterpolationCoreInverse_composition_stability
    {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {x y : ℝ × ℝ}
    (hx : x ∈ radialCore κ α)
    (hy : y ∈ radialCoreImage κ α t) :
    ‖straightInterpolationCoreInverse κ α t y - x‖ ≤
      (1 - 18 * α)⁻¹ * ‖y - straightInterpolation κ t x‖ := by
  have hFx : straightInterpolation κ t x ∈ radialCoreImage κ α t :=
    ⟨x, hx, rfl⟩
  have hlip := straightInterpolationCoreInverse_lipschitz_on_image
    hκ hκsmall hα ht0 ht1 hFx hy
  rw [straightInterpolationCoreInverse_left hκ hκsmall hα ht0 ht1 hx] at hlip
  exact hlip

end

end VPSP.RadialTwistCoreInverse

#print axioms VPSP.RadialTwistCoreInverse.straightInterpolationCoreInverse_invOn
#print axioms VPSP.RadialTwistCoreInverse.straightInterpolationCoreInverse_left
#print axioms VPSP.RadialTwistCoreInverse.straightInterpolationCoreInverse_right
#print axioms VPSP.RadialTwistCoreInverse.straightInterpolationCoreInverse_lipschitz_on_image
#print axioms VPSP.RadialTwistCoreInverse.straightInterpolationCoreInverse_composition_stability
