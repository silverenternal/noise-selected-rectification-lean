import Research.NoiseSelectedRectification.RadialTwistMidpointCausticRadialRemainder
import Research.NoiseSelectedRectification.RadialTwistOUContractedSurjectivity

/-!
# Circle-uniform pure-normal midpoint caustic remainder

Rotation equivariance transports the axis radial Taylor estimate to every
point of one fixed odd-`π` caustic circle.  Since the ambient product norm is
the max norm rather than the Euclidean norm, planar rotation is not silently
treated as an isometry: an explicit angle-independent factor-two operator
bound is proved and absorbed into the common remainder constant.

The resulting constants depend on the fixed `κ` and signed radius `r`, but not
on the angular location on the circle.  This is only a pure-normal estimate;
no two-dimensional tube integral or Gaussian scaling conclusion is asserted.
-/

namespace VPSP.RadialTwistMidpointCausticCircleNormalRemainder

open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistDissipation
open VPSP.RadialTwistMidpointPosteriorVelocity
open VPSP.RadialTwistMidpointCausticLinearization
open VPSP.RadialTwistMidpointCausticRadialRemainder
open VPSP.RadialTwistOUContractedSurjectivity

noncomputable section

/-- Planar rotation commutes with scalar multiplication. -/
theorem rotate_smul (φ a : ℝ) (x : ℝ × ℝ) :
    rotate φ (a • x) = a • rotate φ x := by
  ext <;> simp [rotate] <;> ring

/-- Planar rotation commutes with addition. -/
theorem rotate_add_point (φ : ℝ) (x y : ℝ × ℝ) :
    rotate φ (x + y) = rotate φ x + rotate φ y := by
  ext <;> simp [rotate] <;> ring

/-- Planar rotation commutes with subtraction. -/
theorem rotate_sub_point (φ : ℝ) (x y : ℝ × ℝ) :
    rotate φ (x - y) = rotate φ x - rotate φ y := by
  ext <;> simp [rotate] <;> ring

/-- The complete zero-noise midpoint interpolation is rotation-equivariant. -/
theorem midpointInterpolation_rotate (κ φ : ℝ) (x : ℝ × ℝ) :
    midpointInterpolation κ (rotate φ x) =
      rotate φ (midpointInterpolation κ x) := by
  unfold midpointInterpolation affineRadialTwist radialTwist
  rw [radiusSquared_rotate]
  ext <;>
    simp [rotate] <;>
    ring

/-- The concrete Euclidean dot product is rotation-invariant. -/
theorem dot_rotate (φ : ℝ) (x h : ℝ × ℝ) :
    dot (rotate φ x) (rotate φ h) = dot x h := by
  unfold dot rotate
  dsimp
  ring_nf
  linear_combination
    (x.1 * h.1 + x.2 * h.2) * (Real.sin_sq_add_cos_sq φ)

/-- Quarter-turn commutes with every planar rotation. -/
theorem quarterTurn_rotate (φ : ℝ) (x : ℝ × ℝ) :
    quarterTurn (rotate φ x) = rotate φ (quarterTurn x) := by
  ext <;> simp [quarterTurn, rotate] <;> ring

/-- The exact caustic rank-one linearization is itself rotation-equivariant. -/
theorem causticLinearization_rotate (κ φ : ℝ) (x h : ℝ × ℝ) :
    causticLinearization κ (rotate φ x) (rotate φ h) =
      rotate φ (causticLinearization κ x h) := by
  rw [causticLinearization_apply, causticLinearization_apply, dot_rotate,
    quarterTurn_rotate, rotate_smul]

/-- A uniform operator bound for rotation in the actual product max norm.
The factor two is intentionally explicit; arbitrary rotations are not
isometries for this norm. -/
theorem norm_rotate_le_two_mul_norm (φ : ℝ) (x : ℝ × ℝ) :
    ‖rotate φ x‖ ≤ 2 * ‖x‖ := by
  have hx1 : |x.1| ≤ ‖x‖ := by
    simp [Prod.norm_def, Real.norm_eq_abs]
  have hx2 : |x.2| ≤ ‖x‖ := by
    simp [Prod.norm_def, Real.norm_eq_abs]
  have hcos : |Real.cos φ| ≤ 1 :=
    abs_le.2 ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩
  have hsin : |Real.sin φ| ≤ 1 :=
    abs_le.2 ⟨Real.neg_one_le_sin φ, Real.sin_le_one φ⟩
  have hfirst :
      |Real.cos φ * x.1 - Real.sin φ * x.2| ≤ 2 * ‖x‖ := by
    calc
      |Real.cos φ * x.1 - Real.sin φ * x.2| ≤
          |Real.cos φ * x.1| + |Real.sin φ * x.2| := abs_sub _ _
      _ = |Real.cos φ| * |x.1| + |Real.sin φ| * |x.2| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * ‖x‖ + 1 * ‖x‖ := by
        exact add_le_add
          (mul_le_mul hcos hx1 (abs_nonneg x.1) zero_le_one)
          (mul_le_mul hsin hx2 (abs_nonneg x.2) zero_le_one)
      _ = 2 * ‖x‖ := by ring
  have hsecond :
      |Real.sin φ * x.1 + Real.cos φ * x.2| ≤ 2 * ‖x‖ := by
    calc
      |Real.sin φ * x.1 + Real.cos φ * x.2| ≤
          |Real.sin φ * x.1| + |Real.cos φ * x.2| := abs_add_le _ _
      _ = |Real.sin φ| * |x.1| + |Real.cos φ| * |x.2| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * ‖x‖ + 1 * ‖x‖ := by
        exact add_le_add
          (mul_le_mul hsin hx1 (abs_nonneg x.1) zero_le_one)
          (mul_le_mul hcos hx2 (abs_nonneg x.2) zero_le_one)
      _ = 2 * ‖x‖ := by ring
  simpa [rotate, Prod.norm_def, Real.norm_eq_abs, max_le_iff] using ⟨hfirst, hsecond⟩

/-- Rotation transports the full midpoint remainder exactly, before taking
norms. -/
theorem midpoint_remainder_rotate (κ φ : ℝ) (x h : ℝ × ℝ) :
    midpointInterpolation κ (rotate φ (x + h)) -
        midpointInterpolation κ (rotate φ x) -
        causticLinearization κ (rotate φ x) (rotate φ h) =
      rotate φ
        (midpointInterpolation κ (x + h) - midpointInterpolation κ x -
          causticLinearization κ x h) := by
  rw [midpointInterpolation_rotate, midpointInterpolation_rotate,
    causticLinearization_rotate]
  rw [← rotate_sub_point, ← rotate_sub_point]

/-- One pair of constants controls the pure radial remainder at every angular
point of the fixed caustic circle.  The normal perturbation at
`rotate φ (r,0)` is the rotated vector `rotate φ (h,0)`. -/
theorem exists_circleUniform_rotatedNormal_quadratic_remainder
    {κ r : ℝ} (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ) :
    ∃ C > 0, ∃ ρ > 0, ∀ (φ h : ℝ), |h| ≤ ρ →
      ‖midpointInterpolation κ (rotate φ (r + h, 0)) -
          midpointInterpolation κ (rotate φ (r, 0)) -
          causticLinearization κ (rotate φ (r, 0)) (rotate φ (h, 0))‖ ≤
        C * |h| ^ 2 := by
  obtain ⟨C, hC, ρ, hρ, haxis⟩ :=
    exists_midpointAxisMap_caustic_quadratic_remainder hradius
  refine ⟨2 * C, by positivity, ρ, hρ, ?_⟩
  intro φ h hh
  have hsum : ((r + h, 0) : ℝ × ℝ) = (r, 0) + (h, 0) := by
    ext <;> simp
  rw [hsum, midpoint_remainder_rotate]
  calc
    ‖rotate φ
        (midpointInterpolation κ ((r, 0) + (h, 0)) -
          midpointInterpolation κ (r, 0) -
          causticLinearization κ (r, 0) (h, 0))‖ ≤
        2 * ‖midpointInterpolation κ ((r, 0) + (h, 0)) -
          midpointInterpolation κ (r, 0) -
          causticLinearization κ (r, 0) (h, 0)‖ :=
      norm_rotate_le_two_mul_norm φ _
    _ ≤ 2 * (C * |h| ^ 2) := by
      gcongr
      simpa using haxis h hh
    _ = (2 * C) * |h| ^ 2 := by ring

/-- Intrinsic circle-uniform version.  For `r ≠ 0`, the point
`((r+h)/r) • x` is the pure normal displacement of size `h` from a point `x`
on the signed-radius circle, and `(h/r) • x` is its tangent-space increment. -/
theorem exists_circleUniform_intrinsicNormal_quadratic_remainder
    {κ r : ℝ} (hr : r ≠ 0)
    (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ) :
    ∃ C > 0, ∃ ρ > 0, ∀ (x : ℝ × ℝ), radiusSquared x = r ^ 2 →
      ∀ h : ℝ, |h| ≤ ρ →
        ‖midpointInterpolation κ (((r + h) / r) • x) -
            midpointInterpolation κ x -
            causticLinearization κ x ((h / r) • x)‖ ≤
          C * |h| ^ 2 := by
  obtain ⟨C, hC, ρ, hρ, huniform⟩ :=
    exists_circleUniform_rotatedNormal_quadratic_remainder hradius
  refine ⟨C, hC, ρ, hρ, ?_⟩
  intro x hx h hh
  have haxis_radius : radiusSquared (r, 0) = radiusSquared x := by
    simpa [radiusSquared] using hx.symm
  obtain ⟨φ, hφ⟩ := exists_rotate_eq_of_radiusSquared_eq haxis_radius
  have hpoint : ((r + h) / r) • x = rotate φ (r + h, 0) := by
    rw [← hφ, ← rotate_smul]
    ext <;> simp [hr]
  have hincrement : (h / r) • x = rotate φ (h, 0) := by
    rw [← hφ, ← rotate_smul]
    ext <;> simp [hr]
  rw [hpoint, hincrement, ← hφ]
  exact huniform φ h hh

end

end VPSP.RadialTwistMidpointCausticCircleNormalRemainder

#print axioms VPSP.RadialTwistMidpointCausticCircleNormalRemainder.midpointInterpolation_rotate
#print axioms VPSP.RadialTwistMidpointCausticCircleNormalRemainder.causticLinearization_rotate
#print axioms VPSP.RadialTwistMidpointCausticCircleNormalRemainder.norm_rotate_le_two_mul_norm
#print axioms VPSP.RadialTwistMidpointCausticCircleNormalRemainder.exists_circleUniform_rotatedNormal_quadratic_remainder
#print axioms VPSP.RadialTwistMidpointCausticCircleNormalRemainder.exists_circleUniform_intrinsicNormal_quadratic_remainder
