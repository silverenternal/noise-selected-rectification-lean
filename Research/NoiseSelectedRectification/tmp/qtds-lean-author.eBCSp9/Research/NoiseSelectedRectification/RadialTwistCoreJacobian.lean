import Research.NoiseSelectedRectification.RadialTwistCoreBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Quantitative radial-twist core Jacobian

This file advances LC2 from scalar angle/radial budgets to an actual
pointwise Jacobian conclusion for the straight interpolation

`F_t(z) = (1-t) z + t T_kappa(z)`.

The explicit `2 x 2` derivative from
`GaussianRadialTwistDifferential` gives an exact trace and determinant formula.
On the core, the trace is within `6 alpha` of the identity trace.  Consequently
the interpolation Jacobian determinant is within `3 alpha / 2` of one, and is
strictly positive when `alpha < 2/3`.

This is a pointwise derivative-invertibility theorem.  It is deliberately not
promoted to global injectivity on the core: such a promotion additionally
needs an operator-norm/Lipschitz perturbation bound on a convex domain.
-/

namespace VPSP.RadialTwistCoreJacobian

open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCoreBounds

noncomputable section

/-- Straight interpolation between the identity and the affine radial twist. -/
def straightInterpolation (κ t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (1 - t) • z + t • affineRadialTwist κ z

/-- Explicit trace of the affine radial-twist derivative. -/
def affineJacobianTrace (κ : ℝ) (z : ℝ × ℝ) : ℝ :=
  let θ := affineProfile κ (radiusSquared z)
  2 * Real.cos θ - 2 * κ * radiusSquared z * Real.sin θ

/-- The explicit derivative of the straight interpolation. -/
def straightInterpolationDerivative (κ t : ℝ) (z : ℝ × ℝ) :
    ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  let θ := affineProfile κ (radiusSquared z)
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![(1 - t) + t *
          (Real.cos θ - 2 * κ * z.1 * (Real.sin θ * z.1 + Real.cos θ * z.2)),
       t * (-Real.sin θ - 2 * κ * z.2 * (Real.sin θ * z.1 + Real.cos θ * z.2));
       t * (Real.sin θ + 2 * κ * z.1 * (Real.cos θ * z.1 - Real.sin θ * z.2)),
       (1 - t) + t *
          (Real.cos θ + 2 * κ * z.2 * (Real.cos θ * z.1 - Real.sin θ * z.2))]
    ).toContinuousLinearMap

/-- The displayed matrix is the actual Frechet derivative of the straight
interpolation, not merely a candidate Jacobian. -/
theorem hasFDerivAt_straightInterpolation (κ t : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (straightInterpolation κ t)
      (straightInterpolationDerivative κ t z) z := by
  have hid : HasFDerivAt (fun w : ℝ × ℝ => (1 - t) • w)
      ((1 - t) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) z :=
    (hasFDerivAt_id z).const_smul (1 - t)
  have htwist : HasFDerivAt (fun w : ℝ × ℝ => t • affineRadialTwist κ w)
      (t • affineRadialTwistDerivative κ z) z :=
    (hasFDerivAt_affineRadialTwist κ z).const_smul t
  have hsum := hid.add htwist
  unfold straightInterpolation straightInterpolationDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert hsum using 1 <;> try rfl
  ext <;>
    simp [affineRadialTwistDerivative, Matrix.toLin_finTwoProd_toContinuousLinearMap]

/-- Exact determinant formula for the straight-interpolation derivative. -/
theorem straightInterpolationDerivative_det (κ t : ℝ) (z : ℝ × ℝ) :
    (straightInterpolationDerivative κ t z).det =
      1 + t * (1 - t) * (affineJacobianTrace κ z - 2) := by
  let θ := affineProfile κ (radiusSquared z)
  have hdet := radialTwist_candidateJacobian_det_one θ κ z.1 z.2
  unfold straightInterpolationDerivative affineJacobianTrace
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of]
  dsimp only
  dsimp [θ] at hdet
  unfold radiusSquared at hdet ⊢
  linear_combination t ^ 2 * hdet

/-- The explicit affine Jacobian trace stays close to the identity trace on
the core.  This is the matrix-level quantitative input for the determinant
gate below. -/
theorem affineJacobianTrace_sub_two_abs_le_on_core
    {κ α : ℝ} {z : ℝ × ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hcore : radiusSquared z ≤ 4 + α / |κ|)
    (hα : α ≤ 1) :
    |affineJacobianTrace κ z - 2| ≤ 6 * α := by
  have hr0 : 0 ≤ radiusSquared z := by
    unfold radiusSquared
    positivity
  have hαpos : 0 < α := by
    have habsκ : 0 < |κ| := abs_pos.mpr hκ
    have : 0 < 4 * |κ| := mul_pos (by norm_num) habsκ
    exact this.trans_le hκsmall
  have hangle := affineProfile_abs_le_on_core hκ hκsmall hr0 hcore
  have hradial := radialDerivativeCoefficient_le_on_core hκ hκsmall hcore
  let θ := affineProfile κ (radiusSquared z)
  have hcos : |Real.cos θ - 1| ≤ α := by
    calc
      |Real.cos θ - 1| = |Real.cos θ - Real.cos 0| := by norm_num
      _ ≤ |θ - 0| := Real.abs_cos_sub_cos_le θ 0
      _ = |θ| := by simp
      _ ≤ α := hangle
  have hsin : |Real.sin θ| ≤ α :=
    (Real.abs_sin_le_abs (x := θ)).trans hangle
  have hradial_abs : |2 * κ * radiusSquared z| ≤ 4 * α := by
    rw [abs_mul, abs_mul, abs_of_nonneg hr0]
    norm_num
    simpa [mul_assoc] using hradial
  unfold affineJacobianTrace
  change |2 * Real.cos θ - 2 * κ * radiusSquared z * Real.sin θ - 2| ≤ 6 * α
  calc
    |2 * Real.cos θ - 2 * κ * radiusSquared z * Real.sin θ - 2| =
        |2 * (Real.cos θ - 1) -
          (2 * κ * radiusSquared z) * Real.sin θ| := by
      congr 1
      ring
    _ ≤ |2 * (Real.cos θ - 1)| +
        |(2 * κ * radiusSquared z) * Real.sin θ| := by
      simpa using abs_sub_le (2 * (Real.cos θ - 1)) 0
        ((2 * κ * radiusSquared z) * Real.sin θ)
    _ = 2 * |Real.cos θ - 1| +
        |2 * κ * radiusSquared z| * |Real.sin θ| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ 2 * α + (4 * α) * α := by gcongr
    _ ≤ 6 * α := by nlinarith

/-- On `[0,1]`, the determinant of the interpolation derivative stays within
`3 alpha / 2` of the identity determinant. -/
theorem straightInterpolationDerivative_det_sub_one_abs_le_on_core
    {κ α t : ℝ} {z : ℝ × ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hcore : radiusSquared z ≤ 4 + α / |κ|)
    (hα : α ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |(straightInterpolationDerivative κ t z).det - 1| ≤ 3 * α / 2 := by
  have htrace := affineJacobianTrace_sub_two_abs_le_on_core
    hκ hκsmall hcore hα
  have htprod0 : 0 ≤ t * (1 - t) := mul_nonneg ht0 (sub_nonneg.mpr ht1)
  have htprod : t * (1 - t) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (t - 1 / 2)]
  rw [straightInterpolationDerivative_det]
  simp only [add_sub_cancel_left, abs_mul, abs_of_nonneg htprod0]
  calc
    t * (1 - t) * |affineJacobianTrace κ z - 2| ≤
        (1 / 4) * (6 * α) :=
      mul_le_mul htprod htrace (abs_nonneg _) (by norm_num)
    _ = 3 * α / 2 := by ring

/-- For the explicit small-angle threshold `alpha < 2/3`, every pointwise
straight-interpolation derivative on the core has positive determinant. -/
theorem straightInterpolationDerivative_det_pos_on_core
    {κ α t : ℝ} {z : ℝ × ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hcore : radiusSquared z ≤ 4 + α / |κ|)
    (hα : α < 2 / 3)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < (straightInterpolationDerivative κ t z).det := by
  have hαle : α ≤ 1 := by linarith
  have hclose := straightInterpolationDerivative_det_sub_one_abs_le_on_core
    hκ hκsmall hcore hαle ht0 ht1
  have hlower := (abs_le.mp hclose).1
  nlinarith

/-- Pointwise linear invertibility on the core.  No global injectivity claim is
made for `straightInterpolation`. -/
theorem straightInterpolationDerivative_det_ne_zero_on_core
    {κ α t : ℝ} {z : ℝ × ℝ}
    (hκ : κ ≠ 0)
    (hκsmall : 4 * |κ| ≤ α)
    (hcore : radiusSquared z ≤ 4 + α / |κ|)
    (hα : α < 2 / 3)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (straightInterpolationDerivative κ t z).det ≠ 0 :=
  ne_of_gt (straightInterpolationDerivative_det_pos_on_core
    hκ hκsmall hcore hα ht0 ht1)

end


end VPSP.RadialTwistCoreJacobian

#print axioms VPSP.RadialTwistCoreJacobian.hasFDerivAt_straightInterpolation
#print axioms VPSP.RadialTwistCoreJacobian.straightInterpolationDerivative_det
#print axioms VPSP.RadialTwistCoreJacobian.affineJacobianTrace_sub_two_abs_le_on_core
#print axioms VPSP.RadialTwistCoreJacobian.straightInterpolationDerivative_det_sub_one_abs_le_on_core
#print axioms VPSP.RadialTwistCoreJacobian.straightInterpolationDerivative_det_pos_on_core
#print axioms VPSP.RadialTwistCoreJacobian.straightInterpolationDerivative_det_ne_zero_on_core
