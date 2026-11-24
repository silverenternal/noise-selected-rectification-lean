import Research.NoiseSelectedRectification.R7FixedMatrixDeterminantWeightComposition20260919

/-!
# Exact transformed-density identity for composed fixed R7 matrices

This is a pointwise change-of-coordinates atom.  The quadratic density built
from a composed normal map `A * B` is exactly the density for `A` evaluated
at the `B`-transformed point.  The statement is deliberately finite and
pointwise: it does not assert a measure change-of-variables theorem or any
moving-matrix asymptotic.
-/

namespace VPSP.R7FixedMatrixTransformedDensityIdentity20260919

open Matrix
open VPSP.R7MatrixGaussianKernelReduction
open VPSP.R7AffineBranchFixedMatrixPhaseBridge

noncomputable section

variable {q : ℕ}

/-- The unnormalised fixed-matrix Gaussian density in vector coordinates. -/
def transformedGaussianDensity (A : Matrix (Fin q) (Fin q) ℝ) (s : ℝ)
    (x : Fin q → ℝ) : ℝ :=
  Real.exp (-(s * gramEnergy A x) / 2)

/-- Gram energy transforms exactly through composition of the underlying
linear maps.  This is the algebraic Jacobian-free part of the density
change-of-coordinates calculation. -/
theorem gramEnergy_mul_eq (A B : Matrix (Fin q) (Fin q) ℝ)
    (x : Fin q → ℝ) :
    gramEnergy (A * B) x = gramEnergy A (B.mulVec x) := by
  rw [← pushedNormalEnergy_eq_gramEnergy]
  unfold pushedNormalEnergy
  rw [← Matrix.mulVec_mulVec]
  rw [← pushedNormalEnergy_eq_gramEnergy]
  rfl

/-- Exact transformed-density identity for a composed fixed matrix. -/
theorem transformedGaussianDensity_mul_eq (A B : Matrix (Fin q) (Fin q) ℝ)
    (s : ℝ) (x : Fin q → ℝ) :
    transformedGaussianDensity (A * B) s x =
      transformedGaussianDensity A s (B.mulVec x) := by
  unfold transformedGaussianDensity
  rw [gramEnergy_mul_eq]

/-- The determinant coefficient and the pointwise transformed density can be
combined into a single exact composition formula. -/
theorem weightedTransformedGaussianDensity_mul_eq
    (A B : Matrix (Fin q) (Fin q) ℝ) (s : ℝ) (x : Fin q → ℝ)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    inverseDeterminantWeight (A * B) *
        transformedGaussianDensity (A * B) s x =
      (inverseDeterminantWeight A * inverseDeterminantWeight B) *
        transformedGaussianDensity A s (B.mulVec x) := by
  rw [transformedGaussianDensity_mul_eq,
    VPSP.R7FixedMatrixDeterminantWeightComposition20260919.inverseDeterminantWeight_mul
      A B hA hB]

end
end VPSP.R7FixedMatrixTransformedDensityIdentity20260919

#print axioms VPSP.R7FixedMatrixTransformedDensityIdentity20260919.gramEnergy_mul_eq
#print axioms VPSP.R7FixedMatrixTransformedDensityIdentity20260919.transformedGaussianDensity_mul_eq
#print axioms VPSP.R7FixedMatrixTransformedDensityIdentity20260919.weightedTransformedGaussianDensity_mul_eq
