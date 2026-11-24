import Mathlib.Analysis.Matrix.Order
import Research.NoiseSelectedRectification.R7MatrixSoftCutoffProductLeanAtom

/-!
# General fixed-matrix soft cutoff through the real spectral theorem

For an arbitrary real positive-semidefinite matrix, this module identifies
`det (I + exp(s) M)^(-1/2)` with the finite product of its actual spectral
channels.  Consequently the two pointwise soft-cutoff estimates are available
without assuming that the coordinates in which the fixed matrix is presented
are diagonal.  The positive-side statement is deliberately expressed per
positive eigenvalue; converting it to the manuscript's determinant constant
requires the separate inverse-Gram algebra.
-/

namespace VPSP.R7GeneralMatrixSoftCutoffSpectral

open Matrix Unitary
open VPSP.R7MatrixSoftCutoffLeanAtom
open VPSP.R7MatrixSoftCutoffProductLeanAtom

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The literal determinant soft cutoff for a fixed positive Gram inverse. -/
def matrixSoftCutoff (s : ℝ) (M : Matrix n n ℝ) : ℝ :=
  (Real.sqrt ((1 + Real.exp s • M).det))⁻¹

/-- The determinant of an affine scalar perturbation of a Hermitian matrix is
exactly the product of its affine spectral channels. -/
theorem det_one_add_smul_eq_prod_spectralChannels
    (M : Matrix n n ℝ) (h : M.IsHermitian) (r : ℝ) :
    (1 + r • M).det = ∏ i, (1 + r * h.eigenvalues i) := by
  let U : Matrix n n ℝ := h.eigenvectorUnitary
  let D : Matrix n n ℝ := diagonal (fun i => 1 + r * h.eigenvalues i)
  have hU : (U : Matrix n n ℝ) * star U = 1 := by
    exact Unitary.coe_mul_star_self h.eigenvectorUnitary
  have hdiag : 1 + r • M = U * D * star U := by
    dsimp [U, D] at hU ⊢
    conv_lhs => rw [h.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply]
    have hD : diagonal (fun i => 1 + r * h.eigenvalues i) =
        1 + r • diagonal (RCLike.ofReal ∘ h.eigenvalues) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hD]
    conv_lhs => rw [← hU]
    noncomm_ring
  rw [hdiag, det_mul, det_mul, det_diagonal]
  have hdetU : U.det * (star U).det = 1 := by
    have hdet := congrArg Matrix.det hU
    simpa only [Matrix.det_mul, Matrix.det_one] using hdet
  calc
    (U.det * ∏ i, (1 + r * h.eigenvalues i)) * (star U).det =
        (U.det * (star U).det) * ∏ i, (1 + r * h.eigenvalues i) := by ring
    _ = _ := by rw [hdetU, one_mul]

/-- A positive-semidefinite matrix's determinant cutoff is exactly the finite
product of all its nonnegative spectral soft-cutoff channels. -/
theorem matrixSoftCutoff_eq_spectralSoftCutoffProduct
    (M : Matrix n n ℝ) (hM : M.PosSemidef) (s : ℝ) :
    matrixSoftCutoff s M =
      spectralSoftCutoffProduct Finset.univ s hM.isHermitian.eigenvalues := by
  unfold matrixSoftCutoff
  rw [det_one_add_smul_eq_prod_spectralChannels M hM.isHermitian (Real.exp s)]
  rw [Real.sqrt_prod Finset.univ]
  · rw [← Finset.prod_inv_distrib]
    rfl
  · intro i _
    exact add_nonneg zero_le_one
      (mul_nonneg (Real.exp_pos s).le (hM.eigenvalues_nonneg i))

/-- The general non-diagonal determinant cutoff is in the unit interval. -/
theorem matrixSoftCutoff_nonneg
    (M : Matrix n n ℝ) (hM : M.PosSemidef) (s : ℝ) :
    0 ≤ matrixSoftCutoff s M := by
  rw [matrixSoftCutoff_eq_spectralSoftCutoffProduct M hM s]
  exact spectralSoftCutoffProduct_nonneg
    (fun i _ => hM.eigenvalues_nonneg i)

theorem matrixSoftCutoff_le_one
    (M : Matrix n n ℝ) (hM : M.PosSemidef) (s : ℝ) :
    matrixSoftCutoff s M ≤ 1 := by
  rw [matrixSoftCutoff_eq_spectralSoftCutoffProduct M hM s]
  exact spectralSoftCutoffProduct_le_one
    (fun i _ => hM.eigenvalues_nonneg i)

/-- The determinant cutoff loss has the exact trace/eigenvalue first-order
bound, in arbitrary coordinates. -/
theorem one_sub_matrixSoftCutoff_le_exp_mul_sum_eigenvalues
    (M : Matrix n n ℝ) (hM : M.PosSemidef) (s : ℝ) :
    1 - matrixSoftCutoff s M ≤
      Real.exp s * (∑ i, hM.isHermitian.eigenvalues i) / 2 := by
  rw [matrixSoftCutoff_eq_spectralSoftCutoffProduct M hM s]
  exact one_sub_spectralSoftCutoffProduct_le_exp_mul_sum
    (fun i _ => hM.eigenvalues_nonneg i)

/-- The spectral sum in the arbitrary-coordinate loss bound is literally the
matrix trace. -/
theorem one_sub_matrixSoftCutoff_le_exp_mul_trace
    (M : Matrix n n ℝ) (hM : M.PosSemidef) (s : ℝ) :
    1 - matrixSoftCutoff s M ≤ Real.exp s * M.trace / 2 := by
  rw [hM.isHermitian.trace_eq_sum_eigenvalues]
  exact one_sub_matrixSoftCutoff_le_exp_mul_sum_eigenvalues M hM s

/-- The inverse Gram matrix attached to a fixed square normal map. -/
def inverseGram (A : Matrix n n ℝ) : Matrix n n ℝ :=
  (A.transpose * A)⁻¹

/-- Invertibility of the fixed normal map makes its inverse Gram matrix
positive definite, without choosing diagonal coordinates. -/
theorem inverseGram_posDef (A : Matrix n n ℝ) (hA : A.det ≠ 0) :
    (inverseGram A).PosDef := by
  unfold inverseGram
  apply Matrix.PosDef.inv
  have hpsd : (A.transpose * A).PosSemidef := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.posSemidef_conjTranspose_mul_self A)
  apply hpsd.posDef_iff_det_ne_zero.mpr
  rw [Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero hA hA

/-- The equation-(50) negative-side loss estimate is therefore valid for the
literal inverse Gram of every fixed invertible, possibly non-diagonal matrix. -/
theorem one_sub_matrixSoftCutoff_inverseGram_le_exp_mul_trace
    (A : Matrix n n ℝ) (hA : A.det ≠ 0) (s : ℝ) :
    1 - matrixSoftCutoff s (inverseGram A) ≤
      Real.exp s * (inverseGram A).trace / 2 := by
  exact one_sub_matrixSoftCutoff_le_exp_mul_trace _
    (inverseGram_posDef A hA).posSemidef s

/-- Every positive eigenchannel supplies a denominator-cleared positive-side
bound for the whole arbitrary-coordinate determinant cutoff. -/
theorem matrixSoftCutoff_sq_mul_exp_mul_eigenvalue_le_one
    (M : Matrix n n ℝ) (hM : M.PosSemidef) (s : ℝ)
    {j : n} (hj : 0 < hM.isHermitian.eigenvalues j) :
    (matrixSoftCutoff s M) ^ 2 *
        (Real.exp s * hM.isHermitian.eigenvalues j) ≤ 1 := by
  rw [matrixSoftCutoff_eq_spectralSoftCutoffProduct M hM s]
  exact spectralSoftCutoffProduct_sq_mul_exp_mul_le_one
    (fun i _ => hM.eigenvalues_nonneg i) (Finset.mem_univ j) hj

/-- Multiplying all positive spectral-channel inequalities gives the sharp
coordinate-free determinant version of the positive-side soft-cutoff bound. -/
theorem matrixSoftCutoff_sq_mul_exp_card_mul_det_le_one
    (M : Matrix n n ℝ) (hM : M.PosDef) (s : ℝ) :
    (matrixSoftCutoff s M) ^ 2 *
      ((Real.exp s) ^ Fintype.card n * M.det) ≤ 1 := by
  rw [matrixSoftCutoff_eq_spectralSoftCutoffProduct M hM.posSemidef s,
    hM.isHermitian.det_eq_prod_eigenvalues]
  have hchan : ∀ i ∈ Finset.univ,
      (spectralSoftCutoff s (hM.isHermitian.eigenvalues i)) ^ 2 *
          (Real.exp s * hM.isHermitian.eigenvalues i) ≤ 1 := by
    intro i _
    exact spectralSoftCutoff_sq_mul_exp_mul_le_one (hM.eigenvalues_pos i)
  have hnonneg : ∀ i ∈ Finset.univ,
      0 ≤ (spectralSoftCutoff s (hM.isHermitian.eigenvalues i)) ^ 2 *
          (Real.exp s * hM.isHermitian.eigenvalues i) := by
    intro i _
    exact mul_nonneg (sq_nonneg _)
      (mul_nonneg (Real.exp_pos s).le (hM.eigenvalues_pos i).le)
  have hprod := Finset.prod_le_one hnonneg hchan
  rw [show (∏ i ∈ Finset.univ,
      (spectralSoftCutoff s (hM.isHermitian.eigenvalues i)) ^ 2 *
        (Real.exp s * hM.isHermitian.eigenvalues i)) =
      (spectralSoftCutoffProduct Finset.univ s hM.isHermitian.eigenvalues) ^ 2 *
        ((Real.exp s) ^ Fintype.card n *
          ∏ i, hM.isHermitian.eigenvalues i) by
    simp only [spectralSoftCutoffProduct, Finset.prod_mul_distrib, ← Finset.prod_pow]
    rw [Finset.prod_const, Finset.card_univ]] at hprod
  exact hprod

/-- Specialization of the coordinate-free positive-side inequality to the
literal inverse Gram appearing in manuscript equation (50). -/
theorem matrixSoftCutoff_inverseGram_sq_mul_exp_card_mul_det_le_one
    (A : Matrix n n ℝ) (hA : A.det ≠ 0) (s : ℝ) :
    (matrixSoftCutoff s (inverseGram A)) ^ 2 *
      ((Real.exp s) ^ Fintype.card n * (inverseGram A).det) ≤ 1 := by
  exact matrixSoftCutoff_sq_mul_exp_card_mul_det_le_one _
    (inverseGram_posDef A hA) s

/-- Positive definiteness makes every spectral channel strictly positive, so
any fixed coordinate index yields the positive-side decay certificate. -/
theorem matrixSoftCutoff_sq_mul_exp_mul_eigenvalue_le_one_of_posDef
    (M : Matrix n n ℝ) (hM : M.PosDef) (s : ℝ) (j : n) :
    (matrixSoftCutoff s M) ^ 2 *
        (Real.exp s * hM.isHermitian.eigenvalues j) ≤ 1 := by
  exact matrixSoftCutoff_sq_mul_exp_mul_eigenvalue_le_one M hM.posSemidef s
    (hM.eigenvalues_pos j)

end
end VPSP.R7GeneralMatrixSoftCutoffSpectral

#print axioms VPSP.R7GeneralMatrixSoftCutoffSpectral.det_one_add_smul_eq_prod_spectralChannels
#print axioms VPSP.R7GeneralMatrixSoftCutoffSpectral.matrixSoftCutoff_eq_spectralSoftCutoffProduct
#print axioms VPSP.R7GeneralMatrixSoftCutoffSpectral.one_sub_matrixSoftCutoff_le_exp_mul_sum_eigenvalues
#print axioms VPSP.R7GeneralMatrixSoftCutoffSpectral.matrixSoftCutoff_sq_mul_exp_card_mul_det_le_one
#print axioms VPSP.R7GeneralMatrixSoftCutoffSpectral.matrixSoftCutoff_inverseGram_sq_mul_exp_card_mul_det_le_one
#print axioms VPSP.R7GeneralMatrixSoftCutoffSpectral.matrixSoftCutoff_sq_mul_exp_mul_eigenvalue_le_one_of_posDef
