import Mathlib

/-!
# Algebraic boundary for the coupled-quartic Brenier stationarity test

This file certifies only the polynomial identities needed by the handwritten
OU-refresh calculation.  It does not define the rectification endpoint, assume
its differentiability, or assert Brenier stationarity.
-/

namespace VPSP.QuarticBrenierStationarity

open MeasureTheory
open scoped Interval

noncomputable section

/-- A positive-definite, genuinely coupled quadratic form. -/
def coupledQuadratic (x y : ℝ) : ℝ := x ^ 2 + x * y + 2 * y ^ 2

/-- The coupled quartic correction `Q²/4`. -/
def coupledQuartic (x y : ℝ) : ℝ := coupledQuadratic x y ^ 2 / 4

/-- Gaussian density potential plus a nonnegative coupled quartic. -/
def quarticTargetPotential (η x y : ℝ) : ℝ :=
  (x ^ 2 + y ^ 2) / 2 + η * coupledQuartic x y

theorem coupledQuadratic_nonneg (x y : ℝ) : 0 ≤ coupledQuadratic x y := by
  have h₁ := sq_nonneg (2 * x + y)
  have h₂ := sq_nonneg y
  unfold coupledQuadratic
  nlinarith

theorem directionQuadratic_nonneg (a b : ℝ) :
    0 ≤ a ^ 2 + a * b + 2 * b ^ 2 := by
  have h₁ := sq_nonneg (2 * a + b)
  have h₂ := sq_nonneg b
  nlinarith

/-- The directional Hessian of `coupledQuartic`, written in manifestly
nonnegative form.  The derivative identity is derived in the companion note. -/
def coupledQuarticDirectionalHessian (x y a b : ℝ) : ℝ :=
  (((2 * x + y) * a + (x + 4 * y) * b) ^ 2) / 2 +
    coupledQuadratic x y * (a ^ 2 + a * b + 2 * b ^ 2)

theorem coupledQuarticDirectionalHessian_nonneg (x y a b : ℝ) :
    0 ≤ coupledQuarticDirectionalHessian x y a b := by
  have hsquare := sq_nonneg ((2 * x + y) * a + (x + 4 * y) * b)
  have hproduct := mul_nonneg (coupledQuadratic_nonneg x y)
    (directionQuadratic_nonneg a b)
  unfold coupledQuarticDirectionalHessian
  nlinarith

def quarticTargetDirectionalHessian (η x y a b : ℝ) : ℝ :=
  a ^ 2 + b ^ 2 + η * coupledQuarticDirectionalHessian x y a b

/-- The explicit Hessian quadratic form is bounded below by the Euclidean
quadratic form, uniformly in space. -/
theorem quarticTarget_uniformHessianLowerBound {η : ℝ} (hη : 0 ≤ η)
    (x y a b : ℝ) :
    a ^ 2 + b ^ 2 ≤ quarticTargetDirectionalHessian η x y a b := by
  have hcorrection := coupledQuarticDirectionalHessian_nonneg x y a b
  unfold quarticTargetDirectionalHessian
  nlinarith [mul_nonneg hη hcorrection]

theorem quarticTarget_strictDirectionalConvexity {η : ℝ} (hη : 0 ≤ η)
    (x y a b : ℝ) (nonzero : a ≠ 0 ∨ b ≠ 0) :
    0 < quarticTargetDirectionalHessian η x y a b := by
  have hlower := quarticTarget_uniformHessianLowerBound hη x y a b
  rcases nonzero with ha | hb
  · have hpos : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    nlinarith [sq_nonneg b]
  · have hpos : 0 < b ^ 2 := sq_pos_of_ne_zero hb
    nlinarith [sq_nonneg a]

/-- A rectangular mixed increment witnesses that the quartic is not a sum of
one-variable functions. -/
theorem coupledQuartic_nonseparable_witness :
    coupledQuartic 1 1 - coupledQuartic 1 0 - coupledQuartic 0 1 +
      coupledQuartic 0 0 ≠ 0 := by
  norm_num [coupledQuartic, coupledQuadratic]

/-! ## Density-potential perturbation and its unavoidable tail obstruction -/

/-- Centered quartic forcing: its standard two-dimensional Gaussian mean is
`5`, as recorded analytically in the companion note. -/
def centeredQuarticForcing (x y : ℝ) : ℝ := coupledQuartic x y - 5

/-- Polynomial solution of `L ψ = coupledQuartic - 5` for
`L = Δ - x·∇`, with the irrelevant additive constant fixed to zero. -/
def quarticOUCorrector (x y : ℝ) : ℝ :=
  -(x ^ 4) / 16 - x ^ 3 * y / 8 - 5 * x ^ 2 * y ^ 2 / 16 -
    11 * x ^ 2 / 16 - x * y ^ 3 / 4 - 9 * x * y / 8 -
    y ^ 4 / 4 - 29 * y ^ 2 / 16

/-- The explicit polynomial obtained by applying the Gaussian OU generator to
`quarticOUCorrector`. -/
def quarticOUCorrectorGenerator (x y : ℝ) : ℝ :=
  (-3 * x ^ 2 / 4 - 3 * x * y / 4 - 5 * y ^ 2 / 8 - 11 / 8) +
  (-5 * x ^ 2 / 8 - 3 * x * y / 2 - 3 * y ^ 2 - 29 / 8) -
  x * (-x ^ 3 / 4 - 3 * x ^ 2 * y / 8 - 5 * x * y ^ 2 / 8 -
    11 * x / 8 - y ^ 3 / 4 - 9 * y / 8) -
  y * (-x ^ 3 / 8 - 5 * x ^ 2 * y / 8 - 3 * x * y ^ 2 / 4 -
    9 * x / 8 - y ^ 3 - 29 * y / 8)

theorem quarticOUCorrector_solves_centered_equation (x y : ℝ) :
    quarticOUCorrectorGenerator x y = centeredQuarticForcing x y := by
  unfold quarticOUCorrectorGenerator centeredQuarticForcing coupledQuartic
    coupledQuadratic
  ring

/-- The `xx` Hessian entry of the formal first-order Brenier potential along
the `x` axis. -/
def formalLinearizedBrenierHessianXX (η x : ℝ) : ℝ :=
  1 + η * (-3 * x ^ 2 / 4 - 11 / 8)

/-- For every positive quartic strength, the polynomial first-order corrector
destroys global convexity in the tails.  Thus it cannot be substituted for the
actual Brenier map without a weighted remainder/tail argument. -/
theorem formalLinearizedBrenierPotential_not_globally_convex {η : ℝ}
    (hη : 0 < η) :
    formalLinearizedBrenierHessianXX η (2 / η) < 0 := by
  have hsq := sq_nonneg (11 * η - 4)
  have hηne : η ≠ 0 := ne_of_gt hη
  unfold formalLinearizedBrenierHessianXX
  field_simp [hηne]
  nlinarith

/-! ## First map-amplitude coefficient of the candidate endpoint drift -/

def firstAmplitudeTimeKernel (t : ℝ) : ℝ := (1 - t) * (3 * t - 1)

def firstAmplitudePrimitive (t : ℝ) : ℝ := -t * (t - 1) ^ 2

theorem firstAmplitudePrimitive_hasDerivAt (t : ℝ) :
    HasDerivAt firstAmplitudePrimitive (firstAmplitudeTimeKernel t) t := by
  unfold firstAmplitudePrimitive firstAmplitudeTimeKernel
  have h := (hasDerivAt_id t).neg.mul
    ((hasDerivAt_id t).sub_const 1 |>.pow 2)
  convert h using 1 <;> try rfl
  simp only [Function.id_def, Nat.cast_ofNat, Pi.neg_apply, Pi.pow_apply]
  ring

theorem firstAmplitudeTimeKernel_integral_zero :
    (∫ t : ℝ in (0 : ℝ)..1, firstAmplitudeTimeKernel t) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => firstAmplitudePrimitive_hasDerivAt t)
    (Continuous.intervalIntegrable (by
      unfold firstAmplitudeTimeKernel
      fun_prop) 0 1)]
  norm_num [firstAmplitudePrimitive]

theorem firstAmplitudeCandidateDrift_cancels (spatialCoefficient : ℝ) :
    (∫ t : ℝ in (0 : ℝ)..1,
      firstAmplitudeTimeKernel t * spatialCoefficient) = 0 := by
  rw [intervalIntegral.integral_mul_const,
    firstAmplitudeTimeKernel_integral_zero]
  simp

/-- First spatial coefficient for the explicit coupled quartic, component one. -/
def quarticFirstAmplitudeSpatialX (x y : ℝ) : ℝ :=
  (6 * x ^ 3 + 9 * x ^ 2 * y + 15 * x * y ^ 2 - 11 * x +
    6 * y ^ 3 - 9 * y) / 2

/-- First spatial coefficient for the explicit coupled quartic, component two. -/
def quarticFirstAmplitudeSpatialY (x y : ℝ) : ℝ :=
  (3 * x ^ 3 + 15 * x ^ 2 * y + 18 * x * y ^ 2 - 9 * x +
    24 * y ^ 3 - 29 * y) / 2

theorem quarticFirstAmplitudeCandidateDriftX_cancels (x y : ℝ) :
    (∫ t : ℝ in (0 : ℝ)..1,
      firstAmplitudeTimeKernel t * quarticFirstAmplitudeSpatialX x y) = 0 :=
  firstAmplitudeCandidateDrift_cancels _

theorem quarticFirstAmplitudeCandidateDriftY_cancels (x y : ℝ) :
    (∫ t : ℝ in (0 : ℝ)..1,
      firstAmplitudeTimeKernel t * quarticFirstAmplitudeSpatialY x y) = 0 :=
  firstAmplitudeCandidateDrift_cancels _

end

end VPSP.QuarticBrenierStationarity

#print axioms VPSP.QuarticBrenierStationarity.quarticTarget_uniformHessianLowerBound
#print axioms VPSP.QuarticBrenierStationarity.coupledQuartic_nonseparable_witness
#print axioms VPSP.QuarticBrenierStationarity.quarticOUCorrector_solves_centered_equation
#print axioms VPSP.QuarticBrenierStationarity.formalLinearizedBrenierPotential_not_globally_convex
#print axioms VPSP.QuarticBrenierStationarity.firstAmplitudeTimeKernel_integral_zero
#print axioms VPSP.QuarticBrenierStationarity.quarticFirstAmplitudeCandidateDriftX_cancels
#print axioms VPSP.QuarticBrenierStationarity.quarticFirstAmplitudeCandidateDriftY_cancels
