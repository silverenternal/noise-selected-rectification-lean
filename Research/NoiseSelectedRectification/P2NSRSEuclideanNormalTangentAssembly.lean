import Research.NoiseSelectedRectification.P2NSRSEuclideanProductCoordinate

/-!
# Euclidean normal--tangent assembly for NSR-S rank-selected coordinates

The Euclidean `WithLp 2` coordinate used by NSR-S has to be tied to an
*actual* orthogonal decomposition of the ambient space before a joint
Jacobian can be discussed.  Earlier files supplied pointwise normal/tangent
block formulae.  This file packages their geometric source: the derivative
normal space and the true derivative kernel assemble by a surjective linear
isometry.  It introduces neither a frame nor a chart datum.

This is deliberately an input to the later J3 determinant calculation, not
that calculation itself: the normal derivative is generally not an isometry.
-/

namespace VPSP.P2NSRSEuclideanNormalTangentAssembly

open VPSP.P1FiniteDimensionalSubmersionNormal

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The genuine Euclidean orthogonal assembly of the derivative-defined
normal space and the true derivative kernel.  The order is `normal ×
tangent`, whereas `Submodule.orthogonalDecomposition` naturally supplies
`kernel × normal`; the explicit `WithLp` commutor records this order change.
-/
noncomputable def euclideanNormalTangentAssembly
    (f : E → F) (x : E) :
    WithLp 2 (submersionNormalSpace f x × (fderiv ℝ f x).toLinearMap.ker) ≃ₗᵢ[ℝ] E :=
  let K : Submodule ℝ E := (fderiv ℝ f x).toLinearMap.ker
  (LinearIsometryEquiv.withLpProdComm 2 ℝ Kᗮ K).trans K.orthogonalDecomposition.symm

/-- On explicit normal and tangent vectors the assembly is literal addition
in the ambient space.  This is the kernel-checked replacement for treating a
raw product coordinate as an orthogonal Euclidean product. -/
theorem euclideanNormalTangentAssembly_apply
    (f : E → F) (x : E)
    (n : submersionNormalSpace f x)
    (k : (fderiv ℝ f x).toLinearMap.ker) :
    euclideanNormalTangentAssembly f x (WithLp.toLp 2 (n, k)) = (n : E) + k := by
  change ((LinearIsometryEquiv.withLpProdComm 2 ℝ
    ((fderiv ℝ f x).toLinearMap.ker)ᗮ
    ((fderiv ℝ f x).toLinearMap.ker)).trans
      ((fderiv ℝ f x).toLinearMap.ker).orthogonalDecomposition.symm)
      (WithLp.toLp 2 (n, k)) = _
  change ((fderiv ℝ f x).toLinearMap.ker).orthogonalDecomposition.symm
    (WithLp.toLp 2 (k, n)) = _
  simp [add_comm, Submodule.orthogonalDecomposition_symm_apply]

/-- The assembly has unit metric Jacobian.  Consequently every nontrivial
base-volume coefficient in the later rank-selected product chart is forced
to come from the normal derivative block, not from normal/tangent assembly.
-/
theorem normDet_euclideanNormalTangentAssembly_eq_one
    (f : E → F) (x : E) :
    (euclideanNormalTangentAssembly f x).toContinuousLinearEquiv.toContinuousLinearMap.toLinearMap.normDet = 1 := by
  change (euclideanNormalTangentAssembly f x).toLinearIsometry.toLinearMap.normDet = 1
  exact (euclideanNormalTangentAssembly f x).toLinearIsometry.normDet_eq_one

end

end VPSP.P2NSRSEuclideanNormalTangentAssembly

#print axioms VPSP.P2NSRSEuclideanNormalTangentAssembly.euclideanNormalTangentAssembly
#print axioms VPSP.P2NSRSEuclideanNormalTangentAssembly.euclideanNormalTangentAssembly_apply
#print axioms VPSP.P2NSRSEuclideanNormalTangentAssembly.normDet_euclideanNormalTangentAssembly_eq_one
