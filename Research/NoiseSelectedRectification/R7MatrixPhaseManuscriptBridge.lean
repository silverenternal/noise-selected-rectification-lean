import Research.NoiseSelectedRectification.R7LogTailScalarPhaseRootAtoms
import Research.NoiseSelectedRectification.R7MatrixPositiveSideRearrangement

/-!
# Literal matrix-phase notation bridge for R7 equations (49)--(50)

This module gives names to the fixed-matrix cutoff and phase used in the
active R7 manuscript, and transports the already proved finite-dimensional
matrix inequalities to those names.  It is only a pointwise algebraic bridge:
it contains neither the `t`-integral in (49), nor cutoff asymptotics, nor a
probability/TV conclusion.
-/

namespace VPSP.R7MatrixPhaseManuscriptBridge

open Matrix
open VPSP.R7GeneralMatrixSoftCutoffSpectral
open VPSP.R7MatrixPositiveSideRearrangement
open VPSP.R7LogTailScalarPhaseRootAtoms

noncomputable section

variable {d : ℕ}

/-- The manuscript's fixed-matrix soft cutoff
`D_A(s) = det(I + exp(s) (Aᵀ A)⁻¹)^(-1/2)`. -/
def manuscriptMatrixSoftCutoff (A : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) : ℝ :=
  matrixSoftCutoff s (inverseGram A)

/-- The literal phase `S_L(t)` used inside `D_A(S_L(t))` in equation (49). -/
def manuscriptMatrixPhase (d L beta t : ℝ) : ℝ :=
  scalarLogTailPhase d L beta t

/-- The local equation-(49) matrix factor is exactly the arbitrary-coordinate
inverse-Gram cutoff at the manuscript phase. -/
theorem equation49_matrix_factor_eq
    (A : Matrix (Fin d) (Fin d) ℝ) (L beta t : ℝ) :
    manuscriptMatrixSoftCutoff A (manuscriptMatrixPhase (d : ℝ) L beta t) =
      matrixSoftCutoff (scalarLogTailPhase (d : ℝ) L beta t) (inverseGram A) := by
  rfl

/-- The named manuscript phase is definitionally the existing log-tail phase. -/
theorem manuscriptMatrixPhase_eq_scalarLogTailPhase (d L beta t : ℝ) :
    manuscriptMatrixPhase d L beta t = scalarLogTailPhase d L beta t := rfl

/-- Equation-(50)'s negative-side loss estimate, evaluated at the literal
phase in equation (49), for every fixed invertible real matrix. -/
theorem equation50_negative_side_at_phase
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0) (L beta t : ℝ)
    (hs : manuscriptMatrixPhase (d : ℝ) L beta t ≤ 0) :
    0 ≤ 1 - manuscriptMatrixSoftCutoff A (manuscriptMatrixPhase (d : ℝ) L beta t) ∧
      1 - manuscriptMatrixSoftCutoff A (manuscriptMatrixPhase (d : ℝ) L beta t) ≤
        Real.exp (manuscriptMatrixPhase (d : ℝ) L beta t) *
          (inverseGram A).trace / 2 := by
  constructor
  · exact sub_nonneg.mpr (matrixSoftCutoff_le_one _
      (inverseGram_posDef A hA).posSemidef _)
  · exact one_sub_matrixSoftCutoff_inverseGram_le_exp_mul_trace A hA _

/-- Determinant of the inverse Gram is the reciprocal square determinant of
an invertible fixed matrix. -/
theorem det_inverseGram_eq_inv_sq_det
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0) :
    (inverseGram A).det = (A.det ^ 2)⁻¹ := by
  unfold inverseGram
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Matrix.det_mul,
    Matrix.det_transpose]
  simp only [pow_two]

/-- The inverse square-root determinant coefficient in the spectral bound is
literally `|det A|`, the coefficient displayed in equation (50). -/
theorem inv_sqrt_det_inverseGram_eq_abs_det
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0) :
    (Real.sqrt ((inverseGram A).det))⁻¹ = |A.det| := by
  rw [det_inverseGram_eq_inv_sq_det A hA, Real.sqrt_inv, Real.sqrt_sq_eq_abs,
    inv_inv]

/-- Equation-(50)'s positive-side decay estimate, evaluated at the literal
phase in equation (49).  This is a pointwise fixed-matrix statement only. -/
theorem equation50_positive_side_at_phase
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0) (L beta t : ℝ)
    (_hs : 0 ≤ manuscriptMatrixPhase (d : ℝ) L beta t) :
    manuscriptMatrixSoftCutoff A (manuscriptMatrixPhase (d : ℝ) L beta t) ≤
      |A.det| * Real.exp (-((d : ℝ) * manuscriptMatrixPhase (d : ℝ) L beta t) / 2) := by
  rw [show manuscriptMatrixSoftCutoff A (manuscriptMatrixPhase (d : ℝ) L beta t) =
      matrixSoftCutoff (manuscriptMatrixPhase (d : ℝ) L beta t) (inverseGram A) by rfl]
  rw [← inv_sqrt_det_inverseGram_eq_abs_det A hA]
  simpa using (matrixSoftCutoff_le_det_inv_sqrt_mul_exp_neg_card (inverseGram A)
    (inverseGram_posDef A hA) (manuscriptMatrixPhase (d : ℝ) L beta t))

end

end VPSP.R7MatrixPhaseManuscriptBridge

#print axioms VPSP.R7MatrixPhaseManuscriptBridge.equation49_matrix_factor_eq
#print axioms VPSP.R7MatrixPhaseManuscriptBridge.equation50_negative_side_at_phase
#print axioms VPSP.R7MatrixPhaseManuscriptBridge.equation50_positive_side_at_phase
