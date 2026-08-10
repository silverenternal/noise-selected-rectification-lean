import Research.NoiseSelectedRectification.P2NSRSEuclideanProductCoordinate

/-!
# Unit-volume shears in Euclidean NSR-S product coordinates

The C3 inverse-Jacobian calculation separates an intrinsic normal inverse
from a tangent equivalence.  The unprojected normal block can still contain a
tangent component.  This file isolates the exact finite-dimensional fact
needed to remove it: a lower product shear has determinant and metric
Jacobian one.  The proof deliberately goes through a block-matrix
calculation, rather than treating a `WithLp 2` transport as definitionally a
raw product norm.
-/

namespace VPSP.P2NSRSEuclideanProductShear

open Module

noncomputable section

/-- The raw lower product shear `(a,k) ↦ (a, S a + k)`. -/
noncomputable def rawProductShear
    (A K : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (S : A →L[ℝ] K) : (A × K) →L[ℝ] (A × K) :=
  (ContinuousLinearMap.inl ℝ A K).comp (ContinuousLinearMap.fst ℝ A K) +
    (ContinuousLinearMap.inr ℝ A K).comp
      (S.comp (ContinuousLinearMap.fst ℝ A K) + ContinuousLinearMap.snd ℝ A K)

/-- Literal action of the raw shear. -/
theorem rawProductShear_apply
    (A K : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (S : A →L[ℝ] K) (a : A) (k : K) :
    rawProductShear A K S (a, k) = (a, S a + k) := by
  simp [rawProductShear, ContinuousLinearMap.comp_apply]

/-- The same shear in the actual `WithLp 2` Euclidean product used by NSR-S.
It is defined by explicit conjugacy, retaining the metric transport rather
than rewriting it as a max-norm product. -/
noncomputable def euclideanProductShear
    (A K : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
  (S : A →L[ℝ] K) :
    WithLp 2 (A × K) →L[ℝ] WithLp 2 (A × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ A K).symm.toContinuousLinearMap.comp
    ((rawProductShear A K S).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ A K).toContinuousLinearMap)

/-- Literal `WithLp 2` action of the Euclidean shear. -/
theorem euclideanProductShear_apply
    (A K : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (S : A →L[ℝ] K) (a : A) (k : K) :
    euclideanProductShear A K S (WithLp.toLp 2 (a, k)) =
      WithLp.toLp 2 (a, S a + k) := by
  change WithLp.toLp 2 (rawProductShear A K S (a, k)) = _
  rw [rawProductShear_apply]

/-- The raw product shear is unipotent, hence has determinant one.  This is
proved in arbitrary finite-dimensional real factors by the explicit
lower-block determinant formula. -/
theorem det_rawProductShear_eq_one
    (A K : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    (S : A →L[ℝ] K) :
    (rawProductShear A K S).toLinearMap.det = 1 := by
  let bA := Module.finBasis ℝ A
  let bK := Module.finBasis ℝ K
  let b := bA.prod bK
  have hmatrix : LinearMap.toMatrix b b (rawProductShear A K S).toLinearMap =
      Matrix.fromBlocks 1 0 (LinearMap.toMatrix bA bK S.toLinearMap) 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [b, bA, bK, rawProductShear,
        LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [← LinearMap.det_toMatrix b, hmatrix, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul]
  exact Matrix.det_one

/-- Conjugating the raw shear through the `WithLp 2` coordinate does not
change its algebraic determinant. -/
theorem det_euclideanProductShear_eq_one
    (A K : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    (S : A →L[ℝ] K) :
    (euclideanProductShear A K S).toLinearMap.det = 1 := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ A K).toLinearEquiv
  change (e.symm.toLinearMap ∘ₗ ((rawProductShear A K S).toLinearMap ∘ₗ e.toLinearMap)).det = 1
  rw [← LinearMap.comp_assoc]
  exact (LinearMap.det_conj (rawProductShear A K S).toLinearMap e.symm).trans
    (det_rawProductShear_eq_one A K S)

/-- The Euclidean product shear has unit metric Jacobian. -/
theorem normDet_euclideanProductShear_eq_one
    (A K : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    (S : A →L[ℝ] K) :
    (euclideanProductShear A K S).toLinearMap.normDet = 1 := by
  rw [LinearMap.normDet_eq_abs_det, det_euclideanProductShear_eq_one, abs_one]

end

end VPSP.P2NSRSEuclideanProductShear

#print axioms VPSP.P2NSRSEuclideanProductShear.det_rawProductShear_eq_one
#print axioms VPSP.P2NSRSEuclideanProductShear.euclideanProductShear_apply
#print axioms VPSP.P2NSRSEuclideanProductShear.det_euclideanProductShear_eq_one
#print axioms VPSP.P2NSRSEuclideanProductShear.normDet_euclideanProductShear_eq_one
