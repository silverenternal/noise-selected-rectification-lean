import Research.NoiseSelectedRectification.R7GeneralMatrixSoftCutoffQuantitativeBound20260919

/-!
# Conditional finite-matrix soft-cutoff tail vanishing (R7)

For a fixed positive-definite matrix, the quantitative channel bound implies
vanishing of the squared determinant soft cutoff along any precision sequence
tending to infinity.  The statement is deliberately finite and conditional on
that precision divergence; it does not address moving or nonlinear matrices.
-/

namespace VPSP.R7GeneralMatrixSoftCutoffTailVanishing20260919

open Filter Topology Matrix
open VPSP.R7GeneralMatrixSoftCutoffSpectral
open VPSP.R7GeneralMatrixSoftCutoffQuantitativeBound20260919

noncomputable section

/-- Along any divergent precision sequence, the squared fixed-matrix soft
cutoff vanishes. -/
theorem tendsto_matrixSoftCutoff_sq_zero_of_precision_atTop
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (hM : M.PosDef) (s : ℕ → ℝ)
    (hs_atTop : Tendsto s atTop atTop) {j : n} :
    Tendsto (fun k => (matrixSoftCutoff (s k) M) ^ 2) atTop (𝓝 0) := by
  have hj : 0 < hM.isHermitian.eigenvalues j := hM.eigenvalues_pos j
  have hexp : Tendsto (fun k => Real.exp (s k)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hs_atTop
  have hprod : Tendsto
      (fun k => Real.exp (s k) * hM.isHermitian.eigenvalues j) atTop atTop :=
    hexp.atTop_mul_const hj
  have hinv : Tendsto
      (fun k => (Real.exp (s k) * hM.isHermitian.eigenvalues j)⁻¹)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp hprod
  apply squeeze_zero'
  · exact Filter.Eventually.of_forall (fun k => sq_nonneg _)
  · filter_upwards [] with k
    exact matrixSoftCutoff_sq_le_reciprocal_exp_channel M hM (s k) (j := j)
  · exact hinv

/-- Inverse-Gram specialization for every fixed invertible matrix. -/
theorem tendsto_matrixSoftCutoff_inverseGram_sq_zero_of_precision_atTop
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.det ≠ 0) (s : ℕ → ℝ)
    (hs_atTop : Tendsto s atTop atTop) {j : n} :
    Tendsto (fun k => (matrixSoftCutoff (s k) (inverseGram A)) ^ 2)
      atTop (𝓝 0) := by
  exact tendsto_matrixSoftCutoff_sq_zero_of_precision_atTop
    (inverseGram A) (inverseGram_posDef A hA) s hs_atTop (j := j)

end
end VPSP.R7GeneralMatrixSoftCutoffTailVanishing20260919

#print axioms VPSP.R7GeneralMatrixSoftCutoffTailVanishing20260919.tendsto_matrixSoftCutoff_sq_zero_of_precision_atTop
#print axioms VPSP.R7GeneralMatrixSoftCutoffTailVanishing20260919.tendsto_matrixSoftCutoff_inverseGram_sq_zero_of_precision_atTop
