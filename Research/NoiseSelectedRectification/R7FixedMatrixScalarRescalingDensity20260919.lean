import Research.NoiseSelectedRectification.R7FixedMatrixTransformedDensityIdentity20260919

/-!
# Exact scalar-rescaling law for a fixed R7 matrix density

Scaling a fixed normal matrix by a real scalar is exactly equivalent, at the
pointwise density level, to scaling the precision by the square of that
scalar.  This is a finite algebraic atom: it carries no invertibility,
integration, moving-matrix, or asymptotic hypothesis.
-/

namespace VPSP.R7FixedMatrixScalarRescalingDensity20260919

open Matrix
open VPSP.R7MatrixGaussianKernelReduction
open VPSP.R7FixedMatrixTransformedDensityIdentity20260919

noncomputable section

variable {q : ℕ}

/-- Gram energy is quadratic under scalar rescaling of the matrix. -/
theorem gramEnergy_smul_matrix_eq (r : ℝ)
    (A : Matrix (Fin q) (Fin q) ℝ) (x : Fin q → ℝ) :
    gramEnergy (r • A) x = r ^ 2 * gramEnergy A x := by
  rw [← pushedNormalEnergy_eq_gramEnergy, ← pushedNormalEnergy_eq_gramEnergy]
  unfold pushedNormalEnergy
  rw [Matrix.smul_mulVec]
  unfold normalEnergy
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Exact pointwise precision/matrix scaling identity for the transformed
Gaussian density. -/
theorem transformedGaussianDensity_smul_matrix_eq (r : ℝ)
    (A : Matrix (Fin q) (Fin q) ℝ) (s : ℝ) (x : Fin q → ℝ) :
    transformedGaussianDensity (r • A) s x =
      transformedGaussianDensity A (s * r ^ 2) x := by
  unfold transformedGaussianDensity
  rw [gramEnergy_smul_matrix_eq]
  ring_nf

end
end VPSP.R7FixedMatrixScalarRescalingDensity20260919

#print axioms VPSP.R7FixedMatrixScalarRescalingDensity20260919.gramEnergy_smul_matrix_eq
#print axioms VPSP.R7FixedMatrixScalarRescalingDensity20260919.transformedGaussianDensity_smul_matrix_eq
