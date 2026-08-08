import Research.NoiseSelectedRectification.RadialTwistCoreJacobian
import Research.NoiseSelectedRectification.PlanarEnergyNormBridge
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Global quantitative injectivity on the radial-twist core

This file completes the finite-dimensional part of LC2.  All operator norms
are Mathlib's genuine operator norms for the product max norm on `ℝ × ℝ`.
The Euclidean radius `x^2+y^2` enters only through the explicit equivalence in
`PlanarEnergyNormBridge`; it is never treated as the square of the product
norm.

The constants are intentionally conservative.  On the Euclidean-radius core,
the derivative of `T_kappa - id` has operator norm at most `18 alpha`.  Hence
the straight interpolation has lower Lipschitz factor `1-18 alpha`, and is
injective on the convex core whenever `alpha < 1/18`.
-/

namespace VPSP.RadialTwistCoreInjectivity

open Set
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCoreBounds
open VPSP.RadialTwistCoreJacobian
open VPSP.PlanarEnergyNormBridge

noncomputable section

/-- A generic entrywise-to-operator-norm estimate for a `2 x 2` matrix acting
between product max-norm planes. -/
theorem finTwo_opNorm_le_of_entrywise
    {a b c d B : ℝ}
    (hB : 0 ≤ B)
    (ha : |a| ≤ B) (hb : |b| ≤ B)
    (hc : |c| ≤ B) (hd : |d| ≤ B) :
    ‖(Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
      !![a, b; c, d]).toContinuousLinearMap‖ ≤ 2 * B := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) hB)
  intro u
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  change max |a * u.1 + b * u.2| |c * u.1 + d * u.2| ≤
    2 * B * max |u.1| |u.2|
  rw [max_le_iff]
  constructor
  · calc
      |a * u.1 + b * u.2| ≤ |a| * |u.1| + |b| * |u.2| := by
        simpa [abs_mul] using abs_add_le (a * u.1) (b * u.2)
      _ ≤ B * max |u.1| |u.2| + B * max |u.1| |u.2| := by
        gcongr <;> simp
      _ = 2 * B * max |u.1| |u.2| := by ring
  · calc
      |c * u.1 + d * u.2| ≤ |c| * |u.1| + |d| * |u.2| := by
        simpa [abs_mul] using abs_add_le (c * u.1) (d * u.2)
      _ ≤ B * max |u.1| |u.2| + B * max |u.1| |u.2| := by
        gcongr <;> simp
      _ = 2 * B * max |u.1| |u.2| := by ring

/-- Both coordinates are bounded by the product max norm. -/
theorem coordinate_abs_le_productNorm (z : ℝ × ℝ) :
    |z.1| ≤ ‖z‖ ∧ |z.2| ≤ ‖z‖ := by
  simp [Prod.norm_def, Real.norm_eq_abs]

/-- Each rotated-coordinate expression is bounded in the product norm, with
the explicit dimension-two constant. -/
theorem rotatedCoordinate_abs_le_two_productNorm (θ : ℝ) (z : ℝ × ℝ) :
    |Real.sin θ * z.1 + Real.cos θ * z.2| ≤ 2 * ‖z‖ ∧
      |Real.cos θ * z.1 - Real.sin θ * z.2| ≤ 2 * ‖z‖ := by
  have hx := (coordinate_abs_le_productNorm z).1
  have hy := (coordinate_abs_le_productNorm z).2
  have hsin := Real.abs_sin_le_one θ
  have hcos := Real.abs_cos_le_one θ
  constructor
  · calc
      |Real.sin θ * z.1 + Real.cos θ * z.2| ≤
          |Real.sin θ| * |z.1| + |Real.cos θ| * |z.2| := by
        simpa [abs_mul] using abs_add_le (Real.sin θ * z.1) (Real.cos θ * z.2)
      _ ≤ 1 * ‖z‖ + 1 * ‖z‖ := by gcongr
      _ = 2 * ‖z‖ := by ring
  · calc
      |Real.cos θ * z.1 - Real.sin θ * z.2| ≤
          |Real.cos θ| * |z.1| + |Real.sin θ| * |z.2| := by
        simpa [abs_mul] using abs_sub (Real.cos θ * z.1) (Real.sin θ * z.2)
      _ ≤ 1 * ‖z‖ + 1 * ‖z‖ := by gcongr
      _ = 2 * ‖z‖ := by ring

/-- The radial part of each Jacobian entry is bounded by `8 alpha` on the
core.  The proof explicitly crosses from the product norm to `radiusSquared`. -/
theorem radialJacobianEntry_abs_le_on_core
    {κ α : ℝ} {z : ℝ × ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hcore : radiusSquared z ≤ 4 + α / |κ|) :
    (∀ q : ℝ, |q| ≤ 2 * ‖z‖ →
      |2 * κ * z.1 * q| ≤ 8 * α) ∧
    (∀ q : ℝ, |q| ≤ 2 * ‖z‖ →
      |2 * κ * z.2 * q| ≤ 8 * α) := by
  have hr0 : 0 ≤ radiusSquared z := by
    unfold radiusSquared
    positivity
  have hradial := radialDerivativeCoefficient_le_on_core hκ hκsmall hcore
  have hnormsq := productNormSq_le_radiusSquared z
  have hx := (coordinate_abs_le_productNorm z).1
  have hy := (coordinate_abs_le_productNorm z).2
  have hα0 : 0 ≤ α := by
    have habsκ : 0 < |κ| := abs_pos.mpr hκ
    linarith [hκsmall]
  constructor
  · intro q hq
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hxq : |z.1| * |q| ≤ 2 * radiusSquared z := by
      calc
        |z.1| * |q| ≤ ‖z‖ * (2 * ‖z‖) :=
          mul_le_mul hx hq (abs_nonneg q) (norm_nonneg z)
        _ = 2 * ‖z‖ ^ 2 := by ring
        _ ≤ 2 * radiusSquared z := by linarith
    calc
      2 * |κ| * |z.1| * |q| = 2 * |κ| * (|z.1| * |q|) := by ring
      _ ≤ 2 * |κ| * (2 * radiusSquared z) := by gcongr
      _ = 2 * (2 * |κ| * radiusSquared z) := by ring
      _ ≤ 8 * α := by linarith
  · intro q hq
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hyq : |z.2| * |q| ≤ 2 * radiusSquared z := by
      calc
        |z.2| * |q| ≤ ‖z‖ * (2 * ‖z‖) :=
          mul_le_mul hy hq (abs_nonneg q) (norm_nonneg z)
        _ = 2 * ‖z‖ ^ 2 := by ring
        _ ≤ 2 * radiusSquared z := by linarith
    calc
      2 * |κ| * |z.2| * |q| = 2 * |κ| * (|z.2| * |q|) := by ring
      _ ≤ 2 * |κ| * (2 * radiusSquared z) := by gcongr
      _ = 2 * (2 * |κ| * radiusSquared z) := by ring
      _ ≤ 8 * α := by linarith

/-- The derivative of `T_kappa-id`, as an actual continuous linear map. -/
def affineDerivativeDeviation (κ : ℝ) (z : ℝ × ℝ) :
    ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  affineRadialTwistDerivative κ z - ContinuousLinearMap.id ℝ (ℝ × ℝ)

/-- Entrywise core estimate for the actual derivative deviation. -/
theorem affineDerivativeDeviation_opNorm_le_on_core
    {κ α : ℝ} {z : ℝ × ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hcore : radiusSquared z ≤ 4 + α / |κ|) :
    ‖affineDerivativeDeviation κ z‖ ≤ 18 * α := by
  have hr0 : 0 ≤ radiusSquared z := by
    unfold radiusSquared
    positivity
  have hangle := affineProfile_abs_le_on_core hκ hκsmall hr0 hcore
  let θ := affineProfile κ (radiusSquared z)
  let q := Real.sin θ * z.1 + Real.cos θ * z.2
  let p := Real.cos θ * z.1 - Real.sin θ * z.2
  have hq : |q| ≤ 2 * ‖z‖ := (rotatedCoordinate_abs_le_two_productNorm θ z).1
  have hp : |p| ≤ 2 * ‖z‖ := (rotatedCoordinate_abs_le_two_productNorm θ z).2
  have hrad := radialJacobianEntry_abs_le_on_core hκ hκsmall hcore
  have hrxq := hrad.1 q hq
  have hryq := hrad.2 q hq
  have hrxp := hrad.1 p hp
  have hryp := hrad.2 p hp
  have hcos : |Real.cos θ - 1| ≤ α := by
    calc
      |Real.cos θ - 1| = |Real.cos θ - Real.cos 0| := by norm_num
      _ ≤ |θ - 0| := Real.abs_cos_sub_cos_le θ 0
      _ = |θ| := by simp
      _ ≤ α := hangle
  have hsin : |Real.sin θ| ≤ α :=
    (Real.abs_sin_le_abs (x := θ)).trans hangle
  have h11 : |Real.cos θ - 1 - 2 * κ * z.1 * q| ≤ 9 * α := by
    calc
      _ ≤ |Real.cos θ - 1| + |2 * κ * z.1 * q| := by
        simpa [sub_eq_add_neg] using
          abs_add_le (Real.cos θ - 1) (-(2 * κ * z.1 * q))
      _ ≤ α + 8 * α := add_le_add hcos hrxq
      _ = 9 * α := by ring
  have h12 : |-Real.sin θ - 2 * κ * z.2 * q| ≤ 9 * α := by
    calc
      _ ≤ |-Real.sin θ| + |2 * κ * z.2 * q| := by
        simpa [sub_eq_add_neg] using
          abs_add_le (-Real.sin θ) (-(2 * κ * z.2 * q))
      _ ≤ α + 8 * α := by simpa using add_le_add hsin hryq
      _ = 9 * α := by ring
  have h21 : |Real.sin θ + 2 * κ * z.1 * p| ≤ 9 * α := by
    calc
      _ ≤ |Real.sin θ| + |2 * κ * z.1 * p| := abs_add_le _ _
      _ ≤ α + 8 * α := add_le_add hsin hrxp
      _ = 9 * α := by ring
  have h22 : |Real.cos θ - 1 + 2 * κ * z.2 * p| ≤ 9 * α := by
    calc
      _ ≤ |Real.cos θ - 1| + |2 * κ * z.2 * p| := abs_add_le _ _
      _ ≤ α + 8 * α := add_le_add hcos hryp
      _ = 9 * α := by ring
  have hα0 : 0 ≤ α := by linarith [hangle, abs_nonneg θ]
  have hmatrix : affineDerivativeDeviation κ z =
      (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
        !![Real.cos θ - 1 - 2 * κ * z.1 * q,
           -Real.sin θ - 2 * κ * z.2 * q;
           Real.sin θ + 2 * κ * z.1 * p,
           Real.cos θ - 1 + 2 * κ * z.2 * p]).toContinuousLinearMap := by
    unfold affineDerivativeDeviation affineRadialTwistDerivative
    rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
    ext <;> simp [θ, q, p] <;> ring
  rw [hmatrix]
  simpa only [show 2 * (9 * α) = 18 * α by ring] using
    finTwo_opNorm_le_of_entrywise (mul_nonneg (by norm_num) hα0) h11 h12 h21 h22

/-- Euclidean-radius core used in LC2. -/
def radialCore (κ α : ℝ) : Set (ℝ × ℝ) :=
  {z | radiusSquared z ≤ 4 + α / |κ|}

/-- The Euclidean-radius core is convex as a subset of the product normed
space.  Convexity is algebraic and does not identify the two norms. -/
theorem convex_radialCore (κ α : ℝ) : Convex ℝ (radialCore κ α) := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  change radiusSquared (a • x + b • y) ≤ 4 + α / |κ|
  change radiusSquared x ≤ 4 + α / |κ| at hx
  change radiusSquared y ≤ 4 + α / |κ| at hy
  have hab0 : 0 ≤ a * b := mul_nonneg ha hb
  have hsq1 : 0 ≤ a * b * (x.1 - y.1) ^ 2 := mul_nonneg hab0 (sq_nonneg _)
  have hsq2 : 0 ≤ a * b * (x.2 - y.2) ^ 2 := mul_nonneg hab0 (sq_nonneg _)
  unfold radiusSquared at hx hy ⊢
  change (a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2 ≤
    4 + α / |κ|
  have hcoord1 :
      (a * x.1 + b * y.1) ^ 2 ≤ a * x.1 ^ 2 + b * y.1 ^ 2 := by
    calc
      (a * x.1 + b * y.1) ^ 2 =
          a * x.1 ^ 2 + b * y.1 ^ 2 - a * b * (x.1 - y.1) ^ 2 := by
        have hb_eq : b = 1 - a := by linarith
        rw [hb_eq]
        ring
      _ ≤ a * x.1 ^ 2 + b * y.1 ^ 2 := sub_le_self _ hsq1
  have hcoord2 :
      (a * x.2 + b * y.2) ^ 2 ≤ a * x.2 ^ 2 + b * y.2 ^ 2 := by
    calc
      (a * x.2 + b * y.2) ^ 2 =
          a * x.2 ^ 2 + b * y.2 ^ 2 - a * b * (x.2 - y.2) ^ 2 := by
        have hb_eq : b = 1 - a := by linarith
        rw [hb_eq]
        ring
      _ ≤ a * x.2 ^ 2 + b * y.2 ^ 2 := sub_le_self _ hsq2
  calc
    (a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2 ≤
        a * (x.1 ^ 2 + x.2 ^ 2) + b * (y.1 ^ 2 + y.2 ^ 2) := by
      linarith
    _ ≤ a * (4 + α / |κ|) + b * (4 + α / |κ|) := by gcongr
    _ = 4 + α / |κ| := by rw [← add_mul, hab, one_mul]

/-- Displacement of the radial twist from the identity. -/
def affineDisplacement (κ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  affineRadialTwist κ z - z

theorem hasFDerivAt_affineDisplacement (κ : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (affineDisplacement κ) (affineDerivativeDeviation κ z) z := by
  exact (hasFDerivAt_affineRadialTwist κ z).sub (hasFDerivAt_id z)

/-- The displacement is globally Lipschitz on the convex core with the genuine
product-norm constant `18 alpha`. -/
theorem affineDisplacement_lipschitz_on_core
    {κ α : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    {x y : ℝ × ℝ}
    (hx : x ∈ radialCore κ α) (hy : y ∈ radialCore κ α) :
    ‖affineDisplacement κ y - affineDisplacement κ x‖ ≤
      18 * α * ‖y - x‖ := by
  apply (convex_radialCore κ α).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := affineDerivativeDeviation κ)
    (fun z _ => (hasFDerivAt_affineDisplacement κ z).hasFDerivWithinAt)
    (fun z hz => affineDerivativeDeviation_opNorm_le_on_core
      hκ hκsmall hz)
    hx hy

/-- Quantitative lower Lipschitz estimate for the straight interpolation on
the convex core. -/
theorem straightInterpolation_lower_lipschitz_on_core
    {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {x y : ℝ × ℝ}
    (hx : x ∈ radialCore κ α) (hy : y ∈ radialCore κ α) :
    (1 - 18 * α) * ‖y - x‖ ≤
      ‖straightInterpolation κ t y - straightInterpolation κ t x‖ := by
  have hlip := affineDisplacement_lipschitz_on_core hκ hκsmall hx hy
  have htrepr :
      straightInterpolation κ t y - straightInterpolation κ t x =
        (y - x) + t • (affineDisplacement κ y - affineDisplacement κ x) := by
    ext <;> simp [straightInterpolation, affineDisplacement] <;> ring
  have hrecover :
      y - x =
        (straightInterpolation κ t y - straightInterpolation κ t x) -
          t • (affineDisplacement κ y - affineDisplacement κ x) := by
    rw [htrepr]
    abel
  have htri :
      ‖y - x‖ ≤ ‖straightInterpolation κ t y - straightInterpolation κ t x‖ +
        ‖t • (affineDisplacement κ y - affineDisplacement κ x)‖ := by
    rw [hrecover]
    exact norm_sub_le _ _
  have hscaled :
      ‖t • (affineDisplacement κ y - affineDisplacement κ x)‖ ≤
        18 * α * ‖y - x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    calc
      t * ‖affineDisplacement κ y - affineDisplacement κ x‖ ≤
          t * (18 * α * ‖y - x‖) := mul_le_mul_of_nonneg_left hlip ht0
      _ ≤ 18 * α * ‖y - x‖ := by
        have hα0 : 0 ≤ α := by
          have := abs_pos.mpr hκ
          linarith [hκsmall]
        exact mul_le_of_le_one_left (mul_nonneg (mul_nonneg (by norm_num) hα0)
          (norm_nonneg (y - x))) ht1
  linarith

/-- The straight interpolation is injective on the whole convex core once the
operator perturbation constant is strictly below one. -/
theorem straightInterpolation_injectiveOn_radialCore
    {κ α t : ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hα : α < 1 / 18)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Set.InjOn (straightInterpolation κ t) (radialCore κ α) := by
  intro x hx y hy heq
  have hlower := straightInterpolation_lower_lipschitz_on_core
    hκ hκsmall ht0 ht1 hx hy
  rw [heq, sub_self, norm_zero] at hlower
  have hfactor : 0 < 1 - 18 * α := by nlinarith
  have hnormzero : ‖y - x‖ = 0 := by
    have hnormnonneg := norm_nonneg (y - x)
    nlinarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnormzero)).symm

end

end VPSP.RadialTwistCoreInjectivity

#print axioms VPSP.RadialTwistCoreInjectivity.finTwo_opNorm_le_of_entrywise
#print axioms VPSP.RadialTwistCoreInjectivity.affineDerivativeDeviation_opNorm_le_on_core
#print axioms VPSP.RadialTwistCoreInjectivity.convex_radialCore
#print axioms VPSP.RadialTwistCoreInjectivity.affineDisplacement_lipschitz_on_core
#print axioms VPSP.RadialTwistCoreInjectivity.straightInterpolation_lower_lipschitz_on_core
#print axioms VPSP.RadialTwistCoreInjectivity.straightInterpolation_injectiveOn_radialCore
