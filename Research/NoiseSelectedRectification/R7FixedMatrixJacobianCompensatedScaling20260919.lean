import Research.NoiseSelectedRectification.R7FixedMatrixJacobianCompensatedNormalizer20260919
import Research.NoiseSelectedRectification.R7FixedMatrixScalarRescalingDensity20260919

/-!
# Exact scalar-rescaling law for the Jacobian-compensated fixed-matrix kernel (R7)

The determinant compensation transforms covariantly under a scalar rescaling of a
fixed normal map.  Rescaling `A` by `r` changes precision to `s*r^2` and produces
exactly the geometric Jacobian factor `|r|^q`.  This is a finite fixed-matrix
identity; it does not assert a moving-matrix or nonlinear NSR-S statement.
-/

namespace VPSP.R7FixedMatrixJacobianCompensatedScaling20260919

open Matrix
open VPSP.R7AffineBranchFixedMatrixPhaseBridge
open VPSP.R7FixedMatrixJacobianCompensatedNormalizer20260919
open VPSP.R7FixedMatrixScalarRescalingDensity20260919

noncomputable section

/-- Pointwise covariance of the Jacobian-compensated affine kernel under
scalar rescaling of the normal matrix. -/
theorem jacobianCompensatedKernel_smul_matrix_eq
    {q : ℕ} (r : ℝ) (A : Matrix (Fin q) (Fin q) ℝ) (s : ℝ)
    (c x : EuclideanSpace ℝ (Fin q)) :
    jacobianCompensatedKernel (r • A) s c x =
      |r| ^ q * jacobianCompensatedKernel A (s * r ^ 2) c x := by
  unfold jacobianCompensatedKernel affinePrecisionKernel
  rw [Matrix.det_smul]
  simp only [Fintype.card_fin]
  rw [abs_mul, abs_pow]
  rw [gramEnergy_smul_matrix_eq]
  ring_nf

end
end VPSP.R7FixedMatrixJacobianCompensatedScaling20260919

#print axioms VPSP.R7FixedMatrixJacobianCompensatedScaling20260919.jacobianCompensatedKernel_smul_matrix_eq
