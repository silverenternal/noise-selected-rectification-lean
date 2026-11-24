import Research.NoiseSelectedRectification.R7FixedMatrixJacobianCompensatedComposition20260919

/-!
# Exact precision transport for the Jacobian-compensated fixed-matrix normalizer (R7)

For one fixed invertible normal map, a nonzero scalar change in precision has
an exactly prescribed Jacobian-compensated mass.  This closes the fixed-map
transport square: scaling the map and changing its precision can be compared
without leaving an unproved determinant factor.  It is finite dimensional and
fixed scale; it makes no claim about a moving matrix field or nonlinear NSR-S.
-/

namespace VPSP.R7FixedMatrixJacobianCompensatedPrecisionTransport20260921

open MeasureTheory Matrix
open VPSP.R7AffineBranchFixedMatrixPhaseBridge
open VPSP.R7FixedMatrixJacobianCompensatedNormalizer20260919
open VPSP.R7FixedMatrixJacobianCompensatedComposition20260919

noncomputable section

/-- Exact precision transport for a fixed compensated branch: replacing `s` by
`s*r^2` divides its total mass by `|r|^q`. -/
theorem abs_pow_mul_integral_jacobianCompensatedKernel_precision_transport
    {q : ℕ} (r : ℝ) (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ}
    (hs : 0 < s) (hr : r ≠ 0) (hdet : A.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) :
    |r| ^ q *
        (∫ x : EuclideanSpace ℝ (Fin q),
          jacobianCompensatedKernel A (s * r ^ 2) c x) =
      ∫ x : EuclideanSpace ℝ (Fin q),
        jacobianCompensatedKernel A s c x := by
  rw [integral_jacobianCompensatedKernel_eq_commonNormalizer A
        (mul_pos hs (sq_pos_of_ne_zero hr)) hdet c,
    integral_jacobianCompensatedKernel_eq_commonNormalizer A hs hdet c]
  unfold commonPrecisionNormalizer
  have hsqrt : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hs)
  have habs : |r| ≠ 0 := abs_ne_zero.mpr hr
  have hsqrtr : Real.sqrt (s * r ^ 2) = Real.sqrt s * |r| := by
    rw [Real.sqrt_mul hs.le, Real.sqrt_sq_eq_abs]
  rw [hsqrtr, mul_pow]
  field_simp [hsqrt, habs]

/-- Equivalently, the precision-scaled compensated mass is identical at `s`
and at `s*r^2` for one fixed invertible branch. -/
theorem scaled_integral_jacobianCompensatedKernel_precision_transport
    {q : ℕ} (r : ℝ) (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ}
    (hs : 0 < s) (hr : r ≠ 0) (hdet : A.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) :
    (Real.sqrt (s * r ^ 2)) ^ q *
        (∫ x : EuclideanSpace ℝ (Fin q),
          jacobianCompensatedKernel A (s * r ^ 2) c x) =
      (Real.sqrt s) ^ q *
        (∫ x : EuclideanSpace ℝ (Fin q),
          jacobianCompensatedKernel A s c x) := by
  rw [scaled_integral_jacobianCompensatedKernel_eq_pi_power A
        (mul_pos hs (sq_pos_of_ne_zero hr)) hdet c,
    scaled_integral_jacobianCompensatedKernel_eq_pi_power A hs hdet c]

end
end VPSP.R7FixedMatrixJacobianCompensatedPrecisionTransport20260921

#print axioms VPSP.R7FixedMatrixJacobianCompensatedPrecisionTransport20260921.abs_pow_mul_integral_jacobianCompensatedKernel_precision_transport
#print axioms VPSP.R7FixedMatrixJacobianCompensatedPrecisionTransport20260921.scaled_integral_jacobianCompensatedKernel_precision_transport
