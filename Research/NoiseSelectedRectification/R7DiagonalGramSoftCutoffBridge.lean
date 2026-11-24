import Research.NoiseSelectedRectification.R7MatrixGaussianKernelReduction
import Research.NoiseSelectedRectification.R7MatrixSoftCutoffProductLeanAtom

/-!
# Explicit diagonal Gram soft-cutoff bridge for R7

This module identifies the finite soft-cutoff product with a determinant
factor only for an explicitly diagonal real Gram model.  It does not assert a
spectral decomposition or determinant formula for an arbitrary matrix.
-/

namespace VPSP.R7DiagonalGramSoftCutoffBridge

noncomputable section

open Matrix
open VPSP.R7MatrixGaussianKernelReduction
open VPSP.R7MatrixSoftCutoffLeanAtom
open VPSP.R7MatrixSoftCutoffProductLeanAtom

variable {ι : Type*} [DecidableEq ι]

/-- Adding the identity to an explicitly diagonal Gram matrix remains
explicitly diagonal. -/
theorem one_add_exp_smul_diagonal_eq_diagonal (s : ℝ) (a : ι → ℝ) :
    1 + Real.exp s • diagonal a = diagonal (fun i => 1 + Real.exp s * a i) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Matrix.diagonal_apply_eq]
  · simp [hij]

variable [Fintype ι]

/-- The determinant factor of the explicitly diagonal Gram model with
diagonal entries `a i`. -/
def diagonalGramSoftCutoffFactor (s : ℝ) (a : ι → ℝ) : ℝ :=
  (Real.sqrt ((1 + Real.exp s • diagonal a).det))⁻¹

/-- For an explicitly diagonal nonnegative Gram model, its determinant
soft-cutoff factor is exactly the supplied finite spectral product. -/
theorem diagonalGramSoftCutoffFactor_eq_spectralSoftCutoffProduct
    {s : ℝ} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    diagonalGramSoftCutoffFactor s a = spectralSoftCutoffProduct Finset.univ s a := by
  unfold diagonalGramSoftCutoffFactor
  rw [one_add_exp_smul_diagonal_eq_diagonal, det_diagonal]
  rw [Real.sqrt_prod Finset.univ]
  · rw [← Finset.prod_inv_distrib]
    rfl
  · intro i _
    exact add_nonneg zero_le_one (mul_nonneg (Real.exp_pos s).le (ha i))

/-- The explicit diagonal determinant factor lies in the unit interval. -/
theorem diagonalGramSoftCutoffFactor_nonneg {s : ℝ} {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    0 ≤ diagonalGramSoftCutoffFactor s a := by
  rw [diagonalGramSoftCutoffFactor_eq_spectralSoftCutoffProduct ha]
  exact spectralSoftCutoffProduct_nonneg (fun i _ => ha i)

/-- The explicit diagonal determinant factor does not exceed one. -/
theorem diagonalGramSoftCutoffFactor_le_one {s : ℝ} {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    diagonalGramSoftCutoffFactor s a ≤ 1 := by
  rw [diagonalGramSoftCutoffFactor_eq_spectralSoftCutoffProduct ha]
  exact spectralSoftCutoffProduct_le_one (fun i _ => ha i)

/-- The loss of the explicit diagonal determinant factor is controlled by
the sum of its diagonal Gram channels. -/
theorem one_sub_diagonalGramSoftCutoffFactor_le_exp_mul_sum {s : ℝ} {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    1 - diagonalGramSoftCutoffFactor s a ≤ Real.exp s * (∑ i, a i) / 2 := by
  rw [diagonalGramSoftCutoffFactor_eq_spectralSoftCutoffProduct ha]
  exact one_sub_spectralSoftCutoffProduct_le_exp_mul_sum (fun i _ => ha i)

/-- A positive diagonal channel gives the denominator-cleared positive-side
bound for the whole explicit diagonal determinant factor. -/
theorem diagonalGramSoftCutoffFactor_sq_mul_exp_mul_le_one {s : ℝ} {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) {j : ι} (haj : 0 < a j) :
    (diagonalGramSoftCutoffFactor s a) ^ 2 * (Real.exp s * a j) ≤ 1 := by
  rw [diagonalGramSoftCutoffFactor_eq_spectralSoftCutoffProduct ha]
  exact spectralSoftCutoffProduct_sq_mul_exp_mul_le_one
    (fun i _ => ha i) (Finset.mem_univ j) haj

/-- The same explicitly supplied diagonal entries control both R7 objects:
the determinant soft-cutoff for the diagonal Gram matrix with entries
`b i ^ 2`, and the coordinate form of the Gaussian kernel for `diagonal b`.
This links the two formulas without diagonalizing an arbitrary matrix. -/
theorem diagonalGramSoftCutoffFactor_and_gaussianKernel_eq_coordinate_forms
    (s : ℝ) (b x : ι → ℝ) :
    diagonalGramSoftCutoffFactor s (fun i => b i ^ 2) =
        spectralSoftCutoffProduct Finset.univ s (fun i => b i ^ 2) ∧
      Real.exp (-s * gramEnergy (diagonal b) x) =
        Real.exp (-s * (∑ i, b i ^ 2 * x i ^ 2)) := by
  constructor
  · exact diagonalGramSoftCutoffFactor_eq_spectralSoftCutoffProduct
      (fun i => sq_nonneg (b i))
  · rw [gramEnergy_diagonal_eq_sum_sq_mul_sq]

end

end VPSP.R7DiagonalGramSoftCutoffBridge

#print axioms VPSP.R7DiagonalGramSoftCutoffBridge.diagonalGramSoftCutoffFactor_eq_spectralSoftCutoffProduct
#print axioms VPSP.R7DiagonalGramSoftCutoffBridge.one_sub_diagonalGramSoftCutoffFactor_le_exp_mul_sum
#print axioms VPSP.R7DiagonalGramSoftCutoffBridge.diagonalGramSoftCutoffFactor_sq_mul_exp_mul_le_one
#print axioms VPSP.R7DiagonalGramSoftCutoffBridge.diagonalGramSoftCutoffFactor_and_gaussianKernel_eq_coordinate_forms
