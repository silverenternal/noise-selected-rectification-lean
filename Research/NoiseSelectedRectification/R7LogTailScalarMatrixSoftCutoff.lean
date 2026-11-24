import Research.NoiseSelectedRectification.R7MatrixSoftCutoffLeanAtom

/-!
# Literal scalar-matrix soft cutoff for the R7 log-tail manuscript

This file formalizes equation (50) of
`manuscript/r2_beta_phase/log_tail_fixed_matrix_polynomial_phase_extension.tex`
in the exact one-dimensional fixed-matrix specialization.  For the matrix
`A = [b]`, its Gram matrix is `C = Aᵀ A = [b²]`, and the definition below is
literally `D_A(s) = det(I + exp(s) C⁻¹)^(-1/2)`.

The file proves the negative-side loss bound and the positive-side decay
bound with `d = 1`.  It does **not** assert a spectral theorem or extend the
result to arbitrary non-diagonal matrices; that bridge remains a separate
matrix-analysis obligation.
-/

namespace VPSP.R7LogTailScalarMatrixSoftCutoff

noncomputable section

open Matrix
open VPSP.R7MatrixSoftCutoffLeanAtom

/-- The one-dimensional fixed matrix `A = [b]`. -/
def scalarMatrix (b : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  diagonal (fun _ => b)

/-- The literal manuscript soft cutoff `D_A(s)` for `A = [b]` and
`C = Aᵀ A`. -/
def manuscriptSoftCutoff (b s : ℝ) : ℝ :=
  (Real.sqrt ((1 + Real.exp s •
    ((scalarMatrix b).transpose * scalarMatrix b)⁻¹).det))⁻¹

/-- In dimension one, the literal determinant expression is the scalar
spectral channel with the Gram-inverse eigenvalue `b⁻²`. -/
theorem manuscriptSoftCutoff_eq_spectralSoftCutoff (b s : ℝ) :
    manuscriptSoftCutoff b s = spectralSoftCutoff s ((b ^ 2)⁻¹) := by
  unfold manuscriptSoftCutoff scalarMatrix spectralSoftCutoff
  simp
  congr 3
  rw [← inv_pow]
  ring

/-- The `s ≤ 0` line of manuscript equation (50), for the literal scalar
matrix cutoff.  The proof actually gives this pointwise inequality for every
real `s`; the displayed hypothesis records its manuscript use. -/
theorem scalar_negative_side_loss {b s : ℝ} (_hs : s ≤ 0) :
    0 ≤ 1 - manuscriptSoftCutoff b s ∧
      1 - manuscriptSoftCutoff b s ≤ Real.exp s * ((b ^ 2)⁻¹) / 2 := by
  rw [manuscriptSoftCutoff_eq_spectralSoftCutoff]
  exact spectralSoftCutoff_loss_sandwich (inv_nonneg.mpr (sq_nonneg b))

/-- The `d = 1`, `s ≥ 0` line of manuscript equation (50), for an invertible
one-dimensional fixed matrix.  Since `|det [b]| = |b|`, it is exactly
`D_A(s) ≤ |det A| exp(-d s / 2)`. -/
theorem scalar_positive_side_decay {b s : ℝ} (hb : b ≠ 0) (_hs : 0 ≤ s) :
    manuscriptSoftCutoff b s ≤ |b| * Real.exp (-s / 2) := by
  rw [manuscriptSoftCutoff_eq_spectralSoftCutoff]
  have hinvSq : b⁻¹ ^ 2 = (b ^ 2)⁻¹ := by rw [← inv_pow]
  have hpos : 0 < (b ^ 2)⁻¹ := by
    rw [← hinvSq]
    exact sq_pos_of_ne_zero (inv_ne_zero hb)
  have h := spectralSoftCutoff_sq_mul_exp_mul_le_one (s := s) hpos
  have hbsq : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hexp : Real.exp s * Real.exp (-s) = 1 := by
    calc
      Real.exp s * Real.exp (-s) = Real.exp (s + -s) := by rw [← Real.exp_add]
      _ = Real.exp 0 := by congr 1; ring
      _ = 1 := Real.exp_zero
  have hsquared : (spectralSoftCutoff s ((b ^ 2)⁻¹)) ^ 2 * Real.exp s ≤ b ^ 2 := by
    change (spectralSoftCutoff s ((b ^ 2)⁻¹)) ^ 2 *
      (Real.exp s * (b ^ 2)⁻¹) ≤ 1 at h
    have hdiv : (spectralSoftCutoff s ((b ^ 2)⁻¹)) ^ 2 * Real.exp s / b ^ 2 ≤ 1 := by
      convert h using 1; field_simp [hbsq]
    simpa using (div_le_iff₀ (sq_pos_of_ne_zero hb)).mp hdiv
  have hmain : (spectralSoftCutoff s ((b ^ 2)⁻¹)) ^ 2 ≤
      b ^ 2 * Real.exp (-s) := by
    calc
      (spectralSoftCutoff s ((b ^ 2)⁻¹)) ^ 2 =
          (spectralSoftCutoff s ((b ^ 2)⁻¹)) ^ 2 *
            (Real.exp s * Real.exp (-s)) := by rw [hexp, mul_one]
      _ = ((spectralSoftCutoff s ((b ^ 2)⁻¹)) ^ 2 * Real.exp s) *
            Real.exp (-s) := by ring
      _ ≤ b ^ 2 * Real.exp (-s) :=
        mul_le_mul_of_nonneg_right hsquared (Real.exp_pos _).le
  have hrhs : (|b| * Real.exp (-s / 2)) ^ 2 = b ^ 2 * Real.exp (-s) := by
    rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [← hrhs] at hmain
  have hleft : 0 ≤ spectralSoftCutoff s ((b ^ 2)⁻¹) :=
    spectralSoftCutoff_nonneg hpos.le
  have hright : 0 ≤ |b| * Real.exp (-s / 2) :=
    mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  nlinarith

end

end VPSP.R7LogTailScalarMatrixSoftCutoff

#print axioms VPSP.R7LogTailScalarMatrixSoftCutoff.manuscriptSoftCutoff_eq_spectralSoftCutoff
#print axioms VPSP.R7LogTailScalarMatrixSoftCutoff.scalar_negative_side_loss
#print axioms VPSP.R7LogTailScalarMatrixSoftCutoff.scalar_positive_side_decay
