import Research.NoiseSelectedRectification.R7MatrixPositiveSideRearrangement

/-!
# Direct fixed-matrix soft-cutoff limit (R7)

The positive-side square-root rearrangement gives a direct (unsquared)
cutoff-vanishing theorem for any nonzero finite dimension and divergent
precision sequence.  This is still a fixed positive-definite matrix result.
-/

namespace VPSP.R7GeneralMatrixSoftCutoffDirectLimit20260919

open Filter Topology Matrix
open VPSP.R7GeneralMatrixSoftCutoffSpectral
open VPSP.R7MatrixPositiveSideRearrangement

noncomputable section

/-- The determinant soft cutoff itself tends to zero along any precision
sequence tending to infinity, provided the finite matrix dimension is
positive. -/
theorem tendsto_matrixSoftCutoff_zero_of_precision_atTop
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (hM : M.PosDef)
    (hn : 0 < Fintype.card n) (s : ℕ → ℝ)
    (hs_atTop : Tendsto s atTop atTop) :
    Tendsto (fun k => matrixSoftCutoff (s k) M) atTop (𝓝 0) := by
  have hcard : 0 < (Fintype.card n : ℝ) := by exact_mod_cast hn
  have hmul : Tendsto (fun k => (Fintype.card n : ℝ) * s k) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hcard hs_atTop
  have hhalf : Tendsto
      (fun k => (1 / 2 : ℝ) * ((Fintype.card n : ℝ) * s k)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) hmul
  have harg : Tendsto
      (fun k => -(((Fintype.card n : ℝ) * s k) / 2)) atTop atBot := by
    convert (Filter.tendsto_neg_atTop_atBot.comp hhalf) using 1 <;>
      simp [Function.comp_def, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  have hexp : Tendsto
      (fun k => Real.exp (-(((Fintype.card n : ℝ) * s k) / 2)))
      atTop (𝓝 0) := Real.tendsto_exp_atBot.comp harg
  have hbound : Tendsto
      (fun k => (Real.sqrt M.det)⁻¹ *
        Real.exp (-(((Fintype.card n : ℝ) * s k) / 2)))
      atTop (𝓝 0) := by
    convert (tendsto_const_nhds.mul hexp) using 1 <;>
      simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  apply squeeze_zero'
  · exact Filter.Eventually.of_forall (fun k =>
      matrixSoftCutoff_nonneg M hM.posSemidef (s k))
  · filter_upwards [] with k
    exact matrixSoftCutoff_le_det_inv_sqrt_mul_exp_neg_card M hM (s k)
  · simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hbound

/-- Inverse-Gram specialization for every fixed invertible matrix. -/
theorem tendsto_matrixSoftCutoff_inverseGram_zero_of_precision_atTop
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.det ≠ 0)
    (hn : 0 < Fintype.card n) (s : ℕ → ℝ)
    (hs_atTop : Tendsto s atTop atTop) :
    Tendsto (fun k => matrixSoftCutoff (s k) (inverseGram A))
      atTop (𝓝 0) := by
  exact tendsto_matrixSoftCutoff_zero_of_precision_atTop
    (inverseGram A) (inverseGram_posDef A hA) hn s hs_atTop

end
end VPSP.R7GeneralMatrixSoftCutoffDirectLimit20260919

#print axioms VPSP.R7GeneralMatrixSoftCutoffDirectLimit20260919.tendsto_matrixSoftCutoff_zero_of_precision_atTop
#print axioms VPSP.R7GeneralMatrixSoftCutoffDirectLimit20260919.tendsto_matrixSoftCutoff_inverseGram_zero_of_precision_atTop
