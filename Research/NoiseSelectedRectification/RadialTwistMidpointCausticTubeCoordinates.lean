import Research.NoiseSelectedRectification.RadialTwistMidpointCausticCircleNormalRemainder

/-!
# Two-dimensional coordinates near a fixed midpoint caustic circle

This file supplies two local ingredients for a later normal Gaussian
integration argument.  First, the polar tube chart

`Ψᵣ(φ,h) = ((r+h) cos φ, (r+h) sin φ)`

is given its actual Fréchet derivative and exact area factor `|r+h|`, together
with explicit small-tube bounds.  Second, the circle-uniform quadratic normal
remainder is converted into two-sided bounds for the norm of the actual
midpoint output.  The product max norm is handled explicitly.

There is no integration, change-of-variables theorem, or `c⁻¹ᐟ²` asymptotic in
this file.
-/

namespace VPSP.RadialTwistMidpointCausticTubeCoordinates

open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistDissipation
open VPSP.RadialTwistMidpointPosteriorVelocity
open VPSP.RadialTwistMidpointCausticLinearization
open VPSP.RadialTwistMidpointCausticCircleNormalRemainder

noncomputable section

/-- Polar coordinates centred on the circle of signed radius `r`, with `h`
the normal displacement. -/
def causticTubeCoordinate (r : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((r + z.2) * Real.cos z.1, (r + z.2) * Real.sin z.1)

/-- Explicit derivative of the caustic tube chart.  The first column is the
angular tangent and the second column is the radial normal. -/
def causticTubeCoordinateDerivative (r : ℝ) (z : ℝ × ℝ) :
    ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![-(r + z.2) * Real.sin z.1, Real.cos z.1;
       (r + z.2) * Real.cos z.1, Real.sin z.1]).toContinuousLinearMap

/-- The displayed tube matrix is the actual Fréchet derivative. -/
theorem hasFDerivAt_causticTubeCoordinate (r : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (causticTubeCoordinate r)
      (causticTubeCoordinateDerivative r z) z := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hradius : HasFDerivAt (fun w : ℝ × ℝ => r + w.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    simpa using hsnd.const_add r
  have hcos := (Real.hasDerivAt_cos z.1).comp_hasFDerivAt z hfst
  have hsin := (Real.hasDerivAt_sin z.1).comp_hasFDerivAt z hfst
  have hfirst := hradius.mul hcos
  have hsecond := hradius.mul hsin
  unfold causticTubeCoordinate causticTubeCoordinateDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert HasFDerivAt.prodMk hfirst hsecond using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro w
  apply Prod.ext
  · simp
    ring
  · simp
    ring

/-- The oriented Jacobian determinant is `-(r+h)` for the coordinate order
`(φ,h)`. -/
theorem causticTubeCoordinateDerivative_det (r : ℝ) (z : ℝ × ℝ) :
    (causticTubeCoordinateDerivative r z).det = -(r + z.2) := by
  unfold causticTubeCoordinateDerivative
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of]
  ring_nf
  linear_combination -(r + z.2) * (Real.sin_sq_add_cos_sq z.1)

/-- Hence the unsigned area factor of the true derivative is exactly
`|r+h|`. -/
theorem abs_causticTubeCoordinateDerivative_det (r : ℝ) (z : ℝ × ℝ) :
    |(causticTubeCoordinateDerivative r z).det| = |r + z.2| := by
  rw [causticTubeCoordinateDerivative_det, abs_neg]

/-- On a tube of half-width `r/2` around a positive-radius circle, the area
factor is bounded above and below uniformly in the angle. -/
theorem causticTube_areaFactor_bounds
    {r h : ℝ} (hr : 0 < r) (hh : |h| ≤ r / 2) :
    r / 2 ≤ |r + h| ∧ |r + h| ≤ 3 * r / 2 := by
  rcases abs_le.mp hh with ⟨hhneg, hhpos⟩
  have hrh : 0 ≤ r + h := by linarith
  rw [abs_of_nonneg hrh]
  constructor <;> linarith

/-- The max norm of a point on the positive-radius circle is uniformly
comparable with its Euclidean radius.  The coarse factor `2` avoids inserting
square-root constants into downstream estimates. -/
theorem circle_product_norm_bounds
    {r : ℝ} (hr : 0 < r) (x : ℝ × ℝ)
    (hx : radiusSquared x = r ^ 2) :
    r / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ r := by
  have hx1 : |x.1| ≤ ‖x‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
  have hx2 : |x.2| ≤ ‖x‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
  have hx1sq : x.1 ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg x.1) (norm_nonneg x)).2 hx1
  have hx2sq : x.2 ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg x.2) (norm_nonneg x)).2 hx2
  have hr_sq_le : r ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
    rw [← hx]
    unfold radiusSquared
    nlinarith [norm_nonneg x]
  have hlower : r / 2 ≤ ‖x‖ := by
    have hr_le : r ≤ 2 * ‖x‖ :=
      (sq_le_sq₀ (le_of_lt hr) (by positivity)).1 hr_sq_le
    linarith
  have hx1r : |x.1| ≤ r := by
    apply abs_le_of_sq_le_sq _ (le_of_lt hr)
    rw [← hx]
    unfold radiusSquared
    nlinarith [sq_nonneg x.2]
  have hx2r : |x.2| ≤ r := by
    apply abs_le_of_sq_le_sq _ (le_of_lt hr)
    rw [← hx]
    unfold radiusSquared
    nlinarith [sq_nonneg x.1]
  refine ⟨hlower, ?_⟩
  simpa [Prod.norm_def, Real.norm_eq_abs, max_le_iff] using ⟨hx1r, hx2r⟩

theorem norm_quarterTurn (x : ℝ × ℝ) :
    ‖quarterTurn x‖ = ‖x‖ := by
  simp [quarterTurn, Prod.norm_def, max_comm]

/-- Exact norm of the caustic linear term for an intrinsic pure-normal
increment. -/
theorem norm_causticLinearization_intrinsicNormal
    {κ r h : ℝ} (hr : 0 < r) (x : ℝ × ℝ)
    (hx : radiusSquared x = r ^ 2) :
    ‖causticLinearization κ x ((h / r) • x)‖ =
      |κ| * |h| * r * ‖x‖ := by
  have hrne : r ≠ 0 := ne_of_gt hr
  have hdot : dot x ((h / r) • x) = h * r := by
    unfold dot
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    calc
      x.1 * (h / r * x.1) + x.2 * (h / r * x.2) =
          (h / r) * (x.1 ^ 2 + x.2 ^ 2) := by ring
      _ = (h / r) * radiusSquared x := by rfl
      _ = (h / r) * r ^ 2 := by rw [hx]
      _ = h * r := by field_simp [hrne]
  rw [causticLinearization_apply, hdot, norm_smul, norm_quarterTurn,
    Real.norm_eq_abs]
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos hr]
  ring

/-- Uniform angular bounds for the linear normal coefficient in the actual
product max norm. -/
theorem norm_causticLinearization_intrinsicNormal_bounds
    {κ r h : ℝ} (hr : 0 < r) (x : ℝ × ℝ)
    (hx : radiusSquared x = r ^ 2) :
    |κ| * r ^ 2 * |h| / 2 ≤
        ‖causticLinearization κ x ((h / r) • x)‖ ∧
      ‖causticLinearization κ x ((h / r) • x)‖ ≤
        |κ| * r ^ 2 * |h| := by
  rw [norm_causticLinearization_intrinsicNormal hr x hx]
  obtain ⟨hxlow, hxhigh⟩ := circle_product_norm_bounds hr x hx
  constructor
  · have hnonneg : 0 ≤ |κ| * |h| * r := by positivity
    calc
      |κ| * r ^ 2 * |h| / 2 = (|κ| * |h| * r) * (r / 2) := by ring
      _ ≤ (|κ| * |h| * r) * ‖x‖ := mul_le_mul_of_nonneg_left hxlow hnonneg
  · have hnonneg : 0 ≤ |κ| * |h| * r := by positivity
    calc
      (|κ| * |h| * r) * ‖x‖ ≤ (|κ| * |h| * r) * r :=
        mul_le_mul_of_nonneg_left hxhigh hnonneg
      _ = |κ| * r ^ 2 * |h| := by ring

/-- Uniform two-sided comparison between the actual midpoint output distance
and its linear caustic normal coefficient, with the genuine quadratic
remainder retained on both sides. -/
theorem exists_circleUniform_midpointOutput_twoSided_normal_estimate
    {κ r : ℝ} (hr : 0 < r)
    (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ) :
    ∃ C > 0, ∃ ρ > 0, ∀ (x : ℝ × ℝ), radiusSquared x = r ^ 2 →
      ∀ h : ℝ, |h| ≤ ρ →
        |κ| * r ^ 2 * |h| / 2 - C * |h| ^ 2 ≤
            ‖midpointInterpolation κ (((r + h) / r) • x)‖ ∧
          ‖midpointInterpolation κ (((r + h) / r) • x)‖ ≤
            |κ| * r ^ 2 * |h| + C * |h| ^ 2 := by
  obtain ⟨C, hC, ρ, hρ, hrem⟩ :=
    exists_circleUniform_intrinsicNormal_quadratic_remainder
      (ne_of_gt hr) hradius
  refine ⟨C, hC, ρ, hρ, ?_⟩
  intro x hx h hh
  let y := midpointInterpolation κ (((r + h) / r) • x)
  let L := causticLinearization κ x ((h / r) • x)
  have hcollapse : midpointInterpolation κ x = 0 :=
    midpointInterpolation_eq_zero_of_radiusSq_mem hradius x hx
  have hR : ‖y - L‖ ≤ C * |h| ^ 2 := by
    have := hrem x hx h hh
    simpa only [y, L, hcollapse, sub_zero] using this
  obtain ⟨hLlower, hLupper⟩ :=
    norm_causticLinearization_intrinsicNormal_bounds
      (κ := κ) (r := r) (h := h) hr x hx
  have hy_upper : ‖y‖ ≤ ‖L‖ + C * |h| ^ 2 := by
    calc
      ‖y‖ = ‖(y - L) + L‖ := by congr 1; abel
      _ ≤ ‖y - L‖ + ‖L‖ := norm_add_le _ _
      _ ≤ C * |h| ^ 2 + ‖L‖ := add_le_add hR (le_refl _)
      _ = ‖L‖ + C * |h| ^ 2 := by ring
  have hy_lower : ‖L‖ - C * |h| ^ 2 ≤ ‖y‖ := by
    have htri : ‖L‖ ≤ ‖y‖ + ‖y - L‖ := by
      calc
        ‖L‖ = ‖y - (y - L)‖ := by congr 1; abel
        _ ≤ ‖y‖ + ‖y - L‖ := norm_sub_le _ _
    linarith
  constructor
  · change |κ| * r ^ 2 * |h| / 2 - C * |h| ^ 2 ≤ ‖y‖
    exact (sub_le_sub_right hLlower _).trans hy_lower
  · change ‖y‖ ≤ |κ| * r ^ 2 * |h| + C * |h| ^ 2
    exact hy_upper.trans (add_le_add hLupper (le_refl _))

/-- After shrinking the normal window using the proved remainder constant,
the actual midpoint output is uniformly comparable to `|h|` on the entire
circle.  This is an integration-ready local comparison, but it is not itself
an integral or an asymptotic evaluation. -/
theorem exists_circleUniform_midpointOutput_linear_normal_comparison
    {κ r : ℝ} (hκ : κ ≠ 0) (hr : 0 < r)
    (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ) :
    ∃ ρ > 0, ∀ (x : ℝ × ℝ), radiusSquared x = r ^ 2 →
      ∀ h : ℝ, |h| ≤ ρ →
        |κ| * r ^ 2 * |h| / 4 ≤
            ‖midpointInterpolation κ (((r + h) / r) • x)‖ ∧
          ‖midpointInterpolation κ (((r + h) / r) • x)‖ ≤
            2 * (|κ| * r ^ 2 * |h|) := by
  obtain ⟨C, hC, ρ, hρ, htwo⟩ :=
    exists_circleUniform_midpointOutput_twoSided_normal_estimate hr hradius
  let A : ℝ := |κ| * r ^ 2
  have hA : 0 < A := by
    unfold A
    positivity
  refine ⟨min ρ (A / (4 * C)), by positivity, ?_⟩
  intro x hx h hh
  have hhρ : |h| ≤ ρ := hh.trans (min_le_left _ _)
  have hhbudget : |h| ≤ A / (4 * C) := hh.trans (min_le_right _ _)
  have hfactor : 0 ≤ C * |h| := mul_nonneg (le_of_lt hC) (abs_nonneg h)
  have herror : C * |h| ^ 2 ≤ A * |h| / 4 := by
    calc
      C * |h| ^ 2 = (C * |h|) * |h| := by ring
      _ ≤ (C * |h|) * (A / (4 * C)) :=
        mul_le_mul_of_nonneg_left hhbudget hfactor
      _ = A * |h| / 4 := by
        field_simp [ne_of_gt hC]
  obtain ⟨hlower, hupper⟩ := htwo x hx h hhρ
  change A * |h| / 4 ≤ ‖midpointInterpolation κ (((r + h) / r) • x)‖ ∧
    ‖midpointInterpolation κ (((r + h) / r) • x)‖ ≤ 2 * (A * |h|)
  constructor <;> linarith

end

end VPSP.RadialTwistMidpointCausticTubeCoordinates

#print axioms VPSP.RadialTwistMidpointCausticTubeCoordinates.hasFDerivAt_causticTubeCoordinate
#print axioms VPSP.RadialTwistMidpointCausticTubeCoordinates.abs_causticTubeCoordinateDerivative_det
#print axioms VPSP.RadialTwistMidpointCausticTubeCoordinates.causticTube_areaFactor_bounds
#print axioms VPSP.RadialTwistMidpointCausticTubeCoordinates.norm_causticLinearization_intrinsicNormal_bounds
#print axioms VPSP.RadialTwistMidpointCausticTubeCoordinates.exists_circleUniform_midpointOutput_twoSided_normal_estimate
#print axioms VPSP.RadialTwistMidpointCausticTubeCoordinates.exists_circleUniform_midpointOutput_linear_normal_comparison
