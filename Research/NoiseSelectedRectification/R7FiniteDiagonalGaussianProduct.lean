import Mathlib.MeasureTheory.Integral.Pi
import Research.NoiseSelectedRectification.R7DiagonalGaussianIntegral

/-!
# Finite explicit diagonal Gaussian products for R7

This is the finite-coordinate product extension of the scalar diagonal
normalization.  It treats only kernels which already factor in the literal
coordinates of `Fin q -> R`; it does not diagonalize an arbitrary matrix.
-/

namespace VPSP.R7FiniteDiagonalGaussianProduct

open MeasureTheory
open scoped BigOperators
open VPSP.R7DiagonalGaussianIntegral

noncomputable section

/-- The explicitly factorized finite diagonal Gaussian kernel. -/
def finiteDiagonalGaussianKernel {q : ℕ} (b : Fin q -> ℝ)
    (z : Fin q -> ℝ) : ℝ :=
  ∏ i, Real.exp (-(b i ^ 2 * z i ^ 2) / 2)

/-- The literal coordinate product is the exponential of the corresponding
diagonal quadratic energy. -/
theorem finiteDiagonalGaussianKernel_eq_exp_neg_sum {q : ℕ} (b : Fin q -> ℝ)
    (z : Fin q -> ℝ) :
    finiteDiagonalGaussianKernel b z =
      Real.exp (-(∑ i, b i ^ 2 * z i ^ 2) / 2) := by
  unfold finiteDiagonalGaussianKernel
  rw [← Real.exp_sum]
  congr 1
  calc
    (∑ i, -(b i ^ 2 * z i ^ 2) / 2) =
        ∑ i, -((b i ^ 2 * z i ^ 2) / 2) := by
      simp only [neg_div]
    _ = -(∑ i, (b i ^ 2 * z i ^ 2) / 2) := by
      rw [Finset.sum_neg_distrib]
    _ = -((∑ i, b i ^ 2 * z i ^ 2) / 2) := by
      rw [Finset.sum_div]
    _ = _ := by ring

/-- Exact volume mass of an explicitly factorized finite diagonal Gaussian.
Every diagonal channel must be nonzero.  This is a finite Fubini product of
the proved scalar formula and makes no claim for a non-diagonal quadratic
form. -/
theorem integral_finiteDiagonalGaussianKernel {q : ℕ} (b : Fin q -> ℝ)
    (hb : ∀ i, b i ≠ 0) :
    (∫ z : Fin q -> ℝ, finiteDiagonalGaussianKernel b z) =
      ∏ i, (2 * Real.pi) ^ ((1 : ℝ) / 2) / |b i| := by
  change (∫ z : Fin q -> ℝ, ∏ i, Real.exp (-(b i ^ 2 * z i ^ 2) / 2)) = _
  rw [volume_pi]
  calc
    (∫ z : Fin q -> ℝ, ∏ i, Real.exp (-(b i ^ 2 * z i ^ 2) / 2)
        ∂Measure.pi (fun _ : Fin q => volume)) =
        ∏ i, ∫ x : ℝ, Real.exp (-(b i ^ 2 * x ^ 2) / 2) := by
      exact integral_fintype_prod_eq_prod (μ := fun _ : Fin q => volume)
        (fun i : Fin q => fun x : ℝ => Real.exp (-(b i ^ 2 * x ^ 2) / 2))
    _ = ∏ i, (2 * Real.pi) ^ ((1 : ℝ) / 2) / |b i| := by
      apply Finset.prod_congr rfl
      intro i _
      exact integral_scalarDiagonalGaussian (hb i)

/-- Exact finite-dimensional mass in diagonal quadratic-energy notation.
This remains a literal-coordinate theorem for `Fin q -> R`. -/
theorem integral_exp_neg_sum_sq_mul_sq {q : ℕ} (b : Fin q -> ℝ)
    (hb : ∀ i, b i ≠ 0) :
    (∫ z : Fin q -> ℝ,
      Real.exp (-(∑ i, b i ^ 2 * z i ^ 2) / 2)) =
      ∏ i, (2 * Real.pi) ^ ((1 : ℝ) / 2) / |b i| := by
  calc
    (∫ z : Fin q -> ℝ, Real.exp (-(∑ i, b i ^ 2 * z i ^ 2) / 2)) =
        ∫ z : Fin q -> ℝ, finiteDiagonalGaussianKernel b z := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [finiteDiagonalGaussianKernel_eq_exp_neg_sum]
    _ = _ := integral_finiteDiagonalGaussianKernel b hb

end

end VPSP.R7FiniteDiagonalGaussianProduct

#print axioms VPSP.R7FiniteDiagonalGaussianProduct.finiteDiagonalGaussianKernel_eq_exp_neg_sum
#print axioms VPSP.R7FiniteDiagonalGaussianProduct.integral_finiteDiagonalGaussianKernel
#print axioms VPSP.R7FiniteDiagonalGaussianProduct.integral_exp_neg_sum_sq_mul_sq
