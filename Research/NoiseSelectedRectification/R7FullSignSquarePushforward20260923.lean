import Research.NoiseSelectedRectification.R7ScalarSquareGaussianCoordinate20260923

/-!
# Scalar square/sign two-branch Lebesgue transport

This is the full nonzero-line, sign-labelled *integral* change of variables for
`x ↦ (x², sign x)`.  Each inverse branch is retained, and the target reference
has the literal density `(2√t)⁻¹ dt` on `t > 0`.  The theorem is deliberately
an integral identity: the currently imported Mathlib COV API certifies the
Bochner integral substitution on `Ioi 0`, but does not directly expose the
corresponding `ENNReal` `Measure.map` equality for arbitrary Borel sets.
Thus it is sufficient for Gaussian branch normalizers and integrable R7
errors, but it is not silently promoted to a general map-measure identity.
-/

namespace VPSP.R7FullSignSquarePushforward20260923

open MeasureTheory Set
open VPSP.R7ScalarSquareGaussianCoordinate20260923
noncomputable section

/-- The negative inverse branch of the square/sign map has the same square
Jacobian, but carries the literal tag `-1`. -/
theorem integral_Iio_squareSign_eq_squareCoordinate
    (h : ℝ × ℝ → ℝ) :
    (∫ x in Iio (0 : ℝ), h (x ^ 2, Real.sign x)) =
      ∫ t in Ioi (0 : ℝ), squareCoordinateJacobian t * h (t, -1) := by
  have hneg := integral_comp_neg_Ioi (0 : ℝ)
    (fun x : ℝ => h (x ^ 2, Real.sign x))
  have hrewrite :
      (∫ x in Ioi (0 : ℝ), h ((-x) ^ 2, Real.sign (-x))) =
        ∫ x in Iic (0 : ℝ), h (x ^ 2, Real.sign x) := by
    simpa using hneg
  have hnegbranch :
      (∫ x in Ioi (0 : ℝ), h ((-x) ^ 2, Real.sign (-x))) =
        ∫ x in Ioi (0 : ℝ), h (x ^ 2, -1) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hxpos : 0 < x := hx
    change h ((-x) ^ 2, Real.sign (-x)) = h (x ^ 2, -1)
    rw [show (-x) ^ 2 = x ^ 2 by ring]
    rw [Real.sign_of_neg (neg_lt_zero.mpr hxpos)]
  rw [integral_Iic_eq_integral_Iio] at hrewrite
  calc
    (∫ x in Iio (0 : ℝ), h (x ^ 2, Real.sign x)) =
        ∫ x in Ioi (0 : ℝ), h ((-x) ^ 2, Real.sign (-x)) := hrewrite.symm
    _ = ∫ x in Ioi (0 : ℝ), h (x ^ 2, -1) := hnegbranch
    _ = _ := integral_Ioi_comp_square_eq_squareCoordinate (fun t => h (t, -1))

/-- Both nonzero inverse branches of `x ↦ (x², sign x)` push integrals to the
positive square coordinate.  The left side makes the two branches explicit;
the right side is precisely their common reference density
`(2√t)⁻¹ dt`, with their distinct sign tags. -/
theorem integral_twoBranch_squareSign_eq_squareCoordinate
    (h : ℝ × ℝ → ℝ) :
    (∫ x in Ioi (0 : ℝ), h (x ^ 2, Real.sign x)) +
      (∫ x in Iio (0 : ℝ), h (x ^ 2, Real.sign x)) =
      (∫ t in Ioi (0 : ℝ), squareCoordinateJacobian t * h (t, 1)) +
        ∫ t in Ioi (0 : ℝ), squareCoordinateJacobian t * h (t, -1) := by
  have hpos :
      (∫ x in Ioi (0 : ℝ), h (x ^ 2, Real.sign x)) =
        ∫ t in Ioi (0 : ℝ), squareCoordinateJacobian t * h (t, 1) := by
    calc
      (∫ x in Ioi (0 : ℝ), h (x ^ 2, Real.sign x)) =
          ∫ x in Ioi (0 : ℝ), h (x ^ 2, 1) := by
            apply setIntegral_congr_fun measurableSet_Ioi
            intro x hx
            exact congrArg (fun z => h (x ^ 2, z)) (Real.sign_of_pos hx)
      _ = _ := integral_Ioi_comp_square_eq_squareCoordinate (fun t => h (t, 1))
  rw [hpos, integral_Iio_squareSign_eq_squareCoordinate]

/-- Gaussian weights are even, so the full sign-labelled square-coordinate
normalizer is the sum of two equal Jacobian-weighted branch integrals. -/
theorem twoBranch_squareCoordinate_gaussian_mass (b : ℝ) (hb : 0 < b) :
    (∫ t in Ioi (0 : ℝ),
      squareCoordinateJacobian t * Real.exp (-b * t)) +
      (∫ t in Ioi (0 : ℝ),
        squareCoordinateJacobian t * Real.exp (-b * t)) =
      Real.sqrt (Real.pi / b) := by
  rw [squareCoordinate_gaussian_mass b hb]
  ring

/-- The Gaussian mass of the two sign-labelled nonzero branches is the usual
whole-line normalizer. -/
theorem twoBranch_squareSign_gaussian_mass (b : ℝ) (hb : 0 < b) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-b * x ^ 2)) +
      (∫ x in Iio (0 : ℝ), Real.exp (-b * x ^ 2)) =
      Real.sqrt (Real.pi / b) := by
  rw [positive_branch_gaussian_mass b hb, negative_branch_gaussian_mass b hb]
  ring

end
end VPSP.R7FullSignSquarePushforward20260923

#print axioms VPSP.R7FullSignSquarePushforward20260923.integral_Iio_squareSign_eq_squareCoordinate
#print axioms VPSP.R7FullSignSquarePushforward20260923.integral_twoBranch_squareSign_eq_squareCoordinate
#print axioms VPSP.R7FullSignSquarePushforward20260923.twoBranch_squareCoordinate_gaussian_mass
#print axioms VPSP.R7FullSignSquarePushforward20260923.twoBranch_squareSign_gaussian_mass
