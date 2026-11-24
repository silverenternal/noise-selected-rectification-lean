import Research.NoiseSelectedRectification.R7SquareSignJointLawTransport20260923
import Mathlib.Analysis.MellinTransform

/-!
# Concrete scalar square-coordinate Gaussian atom

This module proves the one-positive-branch change-of-variables identity behind
`square/sign` coordinates.  It uses the library's certified substitution
`x ↦ x²` on `Ioi 0`; the density `(2 √t)⁻¹` is therefore explicit.  Combining
this with the Gaussian half-line integral proves the exact mass of each sign
branch.  It deliberately does not assert a whole-line map-measure equality,
as the origin and the two branch tags still require a product-measure
formulation for the full R7 model.
-/

namespace VPSP.R7ScalarSquareGaussianCoordinate20260923

open MeasureTheory Set
noncomputable section

/-- The positive-branch square-coordinate Jacobian density. -/
def squareCoordinateJacobian (t : ℝ) : ℝ := (2 * Real.sqrt t)⁻¹

/-- On the positive branch, `x ↦ x²` transports every scalar integral to its
explicit square-coordinate density.  This is a genuine COV identity, with no
unweighted-square-map shortcut. -/
theorem integral_Ioi_comp_square_eq_squareCoordinate
    (h : ℝ → ℝ) :
    (∫ x in Ioi (0 : ℝ), h (x ^ 2)) =
      ∫ t in Ioi (0 : ℝ), squareCoordinateJacobian t * h t := by
  have hcov := MeasureTheory.integral_comp_rpow_Ioi
    (fun t : ℝ => squareCoordinateJacobian t * h t) (show (2 : ℝ) ≠ 0 by norm_num)
  rw [← hcov]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hxpos : 0 < x := hx
  have hsqrt : Real.sqrt (x ^ 2) = x := by
    rw [Real.sqrt_sq_eq_abs, abs_of_pos hxpos]
  simp only [squareCoordinateJacobian, Real.rpow_two, smul_eq_mul]
  rw [hsqrt]
  norm_num
  field_simp [ne_of_gt hxpos]

/-- A scalar Gaussian pulled through the positive square branch has its exact
Jacobian-weighted coordinate mass. -/
theorem integral_Ioi_gaussian_comp_square_eq_squareCoordinate (b : ℝ) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-b * x ^ 2)) =
      ∫ t in Ioi (0 : ℝ),
        squareCoordinateJacobian t * Real.exp (-b * t) := by
  simpa using
    (integral_Ioi_comp_square_eq_squareCoordinate (fun t => Real.exp (-b * t)))

/-- For positive precision the concrete positive sign branch has the standard
half-Gaussian normalizer. -/
theorem positive_branch_gaussian_mass (b : ℝ) (_hb : 0 < b) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-b * x ^ 2)) =
      Real.sqrt (Real.pi / b) / 2 := by
  exact integral_gaussian_Ioi b

/-- The same positive-branch mass written in the literal square coordinate.
This joins an actual Jacobian COV to an exact Gaussian normalizer. -/
theorem squareCoordinate_gaussian_mass (b : ℝ) (hb : 0 < b) :
    (∫ t in Ioi (0 : ℝ),
      squareCoordinateJacobian t * Real.exp (-b * t)) =
      Real.sqrt (Real.pi / b) / 2 := by
  rw [← integral_Ioi_gaussian_comp_square_eq_squareCoordinate]
  exact positive_branch_gaussian_mass b hb

/-- The negative branch has the same Gaussian mass.  It is an equality of
branch integrals, rather than an identification of the two branch labels. -/
theorem negative_branch_gaussian_mass (b : ℝ) (hb : 0 < b) :
    (∫ x in Iio (0 : ℝ), Real.exp (-b * x ^ 2)) =
      Real.sqrt (Real.pi / b) / 2 := by
  have hneg := integral_comp_neg_Ioi (0 : ℝ) (fun x : ℝ => Real.exp (-b * x ^ 2))
  have hrewrite : (∫ x in Ioi (0 : ℝ), Real.exp (-b * (-x) ^ 2)) =
      ∫ x in Iic (0 : ℝ), Real.exp (-b * x ^ 2) := by
    simpa using hneg
  have heven : (∫ x in Ioi (0 : ℝ), Real.exp (-b * (-x) ^ 2)) =
      ∫ x in Ioi (0 : ℝ), Real.exp (-b * x ^ 2) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp
  rw [heven, positive_branch_gaussian_mass b hb] at hrewrite
  rw [integral_Iic_eq_integral_Iio] at hrewrite
  exact hrewrite.symm

end
end VPSP.R7ScalarSquareGaussianCoordinate20260923

#print axioms VPSP.R7ScalarSquareGaussianCoordinate20260923.integral_Ioi_comp_square_eq_squareCoordinate
#print axioms VPSP.R7ScalarSquareGaussianCoordinate20260923.integral_Ioi_gaussian_comp_square_eq_squareCoordinate
#print axioms VPSP.R7ScalarSquareGaussianCoordinate20260923.positive_branch_gaussian_mass
#print axioms VPSP.R7ScalarSquareGaussianCoordinate20260923.squareCoordinate_gaussian_mass
#print axioms VPSP.R7ScalarSquareGaussianCoordinate20260923.negative_branch_gaussian_mass
