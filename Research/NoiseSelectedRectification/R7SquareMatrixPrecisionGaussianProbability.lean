import Research.NoiseSelectedRectification.R7SquareMatrixPrecisionGaussianIntegral

/-!
# Normalized positive-precision R7 Gaussian kernel

The exact Euclidean mass formula yields a literal probability density for
every finite nondegenerate square real matrix and positive precision.
-/

namespace VPSP.R7SquareMatrixPrecisionGaussianProbability

open Matrix MeasureTheory
open VPSP.P2LinearNormalGaussianMass
open VPSP.R7MatrixGaussianKernelReduction
open VPSP.R7SquareMatrixGaussianIntegral
open VPSP.R7SquareMatrixPrecisionGaussianIntegral

noncomputable section

/-- The explicitly normalized positive-precision square-matrix R7 Gaussian
density on Euclidean coordinate space. -/
def squareMatrixPrecisionGaussianDensity {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin q)) : ℝ :=
  (((Real.sqrt s) ^ q * |A.det|) /
      (2 * Real.pi) ^ ((q : ℝ) / 2)) *
    Real.exp (-(s * gramEnergy A (WithLp.ofLp x)) / 2)

/-- The normalized density is integrable; this is inherited from the
injective scaled linear Gaussian rather than inferred only from its value. -/
theorem integrable_squareMatrixPrecisionGaussianDensity {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ} (hs : 0 < s) (hdet : A.det ≠ 0) :
    Integrable (squareMatrixPrecisionGaussianDensity A s) := by
  unfold squareMatrixPrecisionGaussianDensity
  apply Integrable.const_mul
  have h := integrable_gaussian_injective (Real.sqrt s • euclideanMatrixMap A)
    (sqrt_smul_euclideanMatrixMap_injective hs hdet)
  convert h using 1
  ext x
  rw [norm_sq_sqrt_smul_euclideanMatrixMap_eq_precision_gramEnergy A hs]

/-- The explicit R7 square-matrix positive-precision density has total mass
one under Euclidean volume. -/
theorem integral_squareMatrixPrecisionGaussianDensity_eq_one {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) {s : ℝ} (hs : 0 < s) (hdet : A.det ≠ 0) :
    (∫ x : EuclideanSpace ℝ (Fin q), squareMatrixPrecisionGaussianDensity A s x) = 1 := by
  unfold squareMatrixPrecisionGaussianDensity
  rw [integral_const_mul,
    integral_exp_neg_precision_half_gramEnergy_euclidean A hs hdet]
  have hsqrtpow : 0 < (Real.sqrt s) ^ q := pow_pos (Real.sqrt_pos.2 hs) _
  have hdetabs : 0 < |A.det| := abs_pos.mpr hdet
  have hpi : 0 < (2 * Real.pi) ^ ((q : ℝ) / 2) :=
    Real.rpow_pos_of_pos (mul_pos (by norm_num) Real.pi_pos) _
  field_simp

end

end VPSP.R7SquareMatrixPrecisionGaussianProbability

#print axioms VPSP.R7SquareMatrixPrecisionGaussianProbability.integral_squareMatrixPrecisionGaussianDensity_eq_one
#print axioms VPSP.R7SquareMatrixPrecisionGaussianProbability.integrable_squareMatrixPrecisionGaussianDensity
