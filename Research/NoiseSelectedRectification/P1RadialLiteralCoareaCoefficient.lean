import Research.NoiseSelectedRectification.P1RadialFixedAtlasIntrinsicGq
import Research.NoiseSelectedRectification.RadialTwistMidpointCausticRadialRemainder

/-!
# Literal `pi / J` coefficient for a radial midpoint caustic circle

The radial witness previously compared a candidate coefficient to the
source-chart budget.  This file isolates the missing geometric identity:
for a radius-`r` circle in the midpoint map, the rank-one normal Gram factor
is `κ r²`; standard-Gaussian density times the circle's Hausdorff length,
divided by that factor, is exactly the candidate
`exp (-r² / 2) / (κ r)`.

The actual caustic-axis derivative is reduced to its unit radial mode and its
Euclidean normal factor is certified below.  The coarea-weight algebra then
retains every geometric factor rather than calling the candidate a `pi/J`
term by convention.
-/

namespace VPSP.P1RadialLiteralCoareaCoefficient

open VPSP.RadialTwistCausticRadiusSummability
open VPSP.P1RadialIntrinsicGeometry
open VPSP.GaussianRadialTwist
open VPSP.RadialTwistMidpointPosteriorVelocity
open VPSP.RadialTwistMidpointCausticRadialRemainder
open VPSP.RadialTwistMidpointCausticLinearization

noncomputable section

/-- Standard two-dimensional Gaussian density evaluated on a radius-`r`
circle. -/
def radialStandardGaussianDensity (r : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.exp (-(r ^ 2) / 2)

/-- The one-dimensional Hausdorff length of a Euclidean radius-`r` circle.
The radial witness obtains this same factor by the angular COV calculation. -/
def radialCircleHausdorffLength (r : ℝ) : ℝ := 2 * Real.pi * r

/-- The rank-one normal Gram factor of the midpoint map on a caustic circle:
the derivative maps a unit radial normal vector to a vector of norm `κ r²`.
The positive-radius/positive-twist hypotheses are carried by the theorem
below, not hidden in this definition. -/
def radialMidpointNormalGram (κ r : ℝ) : ℝ := κ * r ^ 2

/-- The literal Gaussian fibre coefficient `density * H¹(circle) / J`.
This is the scalar π/J dH contribution before a sum over circles. -/
def radialPiOverJCircleCoefficient (κ r : ℝ) : ℝ :=
  radialStandardGaussianDensity r * radialCircleHausdorffLength r /
    radialMidpointNormalGram κ r

/-- On the unit horizontal radial normal, the *actual* caustic derivative has
Euclidean squared length `(κ r²)²`.  The product type used elsewhere in the
development has a max norm, so this statement deliberately uses the explicit
Euclidean energy `radiusSquared`; it is the metric relevant to the circle's
Hausdorff length and to the coarea factor. -/
theorem midpointAxisDerivative_euclidean_normalGram_sq
    {κ r : ℝ} (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ) :
    radiusSquared (midpointAxisDerivative κ r) = (κ * r ^ 2) ^ 2 := by
  rw [midpointAxisDerivative_eq_causticLinearization_unitRadial hradius]
  simp [causticLinearization_apply, dot, quarterTurn, radiusSquared, smul_eq_mul]
  ring

/-- With positive twist, the Euclidean normal Jacobian of the actual midpoint
derivative on the unit radial direction is exactly `κ r²`. -/
theorem midpointAxisDerivative_euclidean_normalGram
    {κ r : ℝ} (hκ : 0 < κ) (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ) :
    Real.sqrt (radiusSquared (midpointAxisDerivative κ r)) = κ * r ^ 2 := by
  rw [midpointAxisDerivative_euclidean_normalGram_sq hradius,
    Real.sqrt_sq_eq_abs, abs_of_nonneg]
  exact mul_nonneg hκ.le (sq_nonneg r)

/-- The literal radius-one-stratum coarea coefficient is exactly the
previously used candidate.  This turns the candidate into a displayed
`pi/J dH` calculation, without asserting a general nonlinear coarea theorem.
-/
theorem radialPiOverJCircleCoefficient_eq_candidate
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    radialPiOverJCircleCoefficient κ r =
      Real.exp (-(r ^ 2) / 2) / (κ * r) := by
  unfold radialPiOverJCircleCoefficient radialStandardGaussianDensity
    radialCircleHausdorffLength radialMidpointNormalGram
  field_simp [Real.pi_ne_zero, ne_of_gt hκ, ne_of_gt hr]

/-- On the positive midpoint caustic family the literal coarea coefficient
is the existing `positiveCausticGaussianCoefficient`, rather than merely
being bounded by it. -/
theorem radialPiOverJCircleCoefficient_eq_positiveCausticGaussianCoefficient
    (n : ℕ) :
    radialPiOverJCircleCoefficient Real.pi (positiveCausticRadius Real.pi n) =
      positiveCausticGaussianCoefficient Real.pi n := by
  rw [radialPiOverJCircleCoefficient_eq_candidate Real.pi_pos
    (positiveCausticRadius_pos Real.pi_pos n)]
  unfold positiveCausticGaussianCoefficient
  change Real.exp (-(Real.sqrt (positiveCausticRadiusSq Real.pi n)) ^ 2 / 2) /
      (Real.pi * Real.sqrt (positiveCausticRadiusSq Real.pi n)) =
    Real.exp (-(positiveCausticRadiusSq Real.pi n) / 2) /
      (Real.pi * Real.sqrt (positiveCausticRadiusSq Real.pi n))
  rw [Real.sq_sqrt (by linarith [positiveCausticRadiusSq_ge_four Real.pi_pos n])]

end

end VPSP.P1RadialLiteralCoareaCoefficient

#print axioms
  VPSP.P1RadialLiteralCoareaCoefficient.midpointAxisDerivative_euclidean_normalGram_sq
#print axioms
  VPSP.P1RadialLiteralCoareaCoefficient.midpointAxisDerivative_euclidean_normalGram
#print axioms
  VPSP.P1RadialLiteralCoareaCoefficient.radialPiOverJCircleCoefficient_eq_candidate
#print axioms
  VPSP.P1RadialLiteralCoareaCoefficient.radialPiOverJCircleCoefficient_eq_positiveCausticGaussianCoefficient
