import Research.NoiseSelectedRectification.R7AffineBranchFixedMatrixPhaseBridge

/-!
# Exact fibre normalizer for the active R7 static-matrix polynomial phase

For the manuscript family
`F(x,y) = a(x) A (y - c)`, this file proves the exact normal-coordinate
Gaussian integral at a fixed tangential coordinate where `a(x) > 0` and
`epsilon > 0`.  It is the fibre-normalizer part of equation (49) in
`log_tail_fixed_matrix_polynomial_phase_extension.tex`: the remaining
one-dimensional `x` integral and its asymptotics are not asserted here.
-/

namespace VPSP.R7StaticMatrixPolynomialPhaseNormalizerAtom

open Matrix MeasureTheory
open VPSP.R7MatrixGaussianKernelReduction
open VPSP.R7AffineBranchFixedMatrixPhaseBridge

noncomputable section

/-- The literal fixed-fibre likelihood kernel for `F = a * A (y-c)` at noise
level `ε`, written in the manuscript's normal-coordinate variables. -/
def staticMatrixFibreLikelihood {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) (a ε : ℝ)
    (c y : EuclideanSpace ℝ (Fin q)) : ℝ :=
  Real.exp (-(((a / ε) ^ 2) * gramEnergy A (WithLp.ofLp (y - c))) / 2)

/-- Exact Gaussian fibre integration for a positive scalar tangential
coefficient and an invertible fixed normal matrix.  In particular, the
matrix enters only through `|det A|⁻¹`, while scalar normal scaling contributes
`(a / ε)⁻q`. -/
theorem integral_staticMatrixFibreLikelihood_eq
    {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) {a ε : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hdet : A.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) :
    (∫ y : EuclideanSpace ℝ (Fin q), staticMatrixFibreLikelihood A a ε c y) =
      (2 * Real.pi) ^ ((q : ℝ) / 2) / ((a / ε) ^ q * |A.det|) := by
  have hratio : 0 < a / ε := div_pos ha hε
  have hs : 0 < (a / ε) ^ 2 := sq_pos_of_pos hratio
  rw [show staticMatrixFibreLikelihood A a ε c =
      affinePrecisionKernel A ((a / ε) ^ 2) c by
        rfl,
    integral_affinePrecisionKernel_eq_commonNormalizer_mul_inverseDeterminantWeight
      A hs hdet c]
  unfold commonPrecisionNormalizer inverseDeterminantWeight
  rw [Real.sqrt_sq_eq_abs, abs_of_pos hratio]
  field_simp

/-- The same exact identity displayed with the normal scale as `ε / a`.
This is the form that produces the `ε^q a(x)^(-q)` factor in the active
polynomial-tail reduction. -/
theorem integral_staticMatrixFibreLikelihood_eq_epsilon_div
    {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) {a ε : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hdet : A.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin q)) :
    (∫ y : EuclideanSpace ℝ (Fin q), staticMatrixFibreLikelihood A a ε c y) =
      (2 * Real.pi) ^ ((q : ℝ) / 2) * (ε / a) ^ q / |A.det| := by
  rw [integral_staticMatrixFibreLikelihood_eq A ha hε hdet c]
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hε0 : ε ≠ 0 := ne_of_gt hε
  have hdet0 : |A.det| ≠ 0 := abs_ne_zero.mpr hdet
  rw [div_pow]
  field_simp [pow_ne_zero q ha0, pow_ne_zero q hε0, hdet0]
  symm
  rw [← mul_pow]
  congr 1
  field_simp

end

end VPSP.R7StaticMatrixPolynomialPhaseNormalizerAtom

#print axioms VPSP.R7StaticMatrixPolynomialPhaseNormalizerAtom.integral_staticMatrixFibreLikelihood_eq
#print axioms VPSP.R7StaticMatrixPolynomialPhaseNormalizerAtom.integral_staticMatrixFibreLikelihood_eq_epsilon_div
