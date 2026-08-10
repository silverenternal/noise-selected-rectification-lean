import Research.NoiseSelectedRectification.P2NSRSEuclideanProductShear

/-!
# Canonical residual normal--kernel assembly for NSR-S

For a live residual derivative `B`, the C3 volume calculation needs the
actual orthogonal decomposition `E = (ker B)ᗮ ⊕ ker B`.  This file supplies
that decomposition in the project-wide `WithLp 2` metric and records its unit
metric Jacobian.  It is deliberately generic in `B`; the local inverse-chart
module later supplies the two nontrivial normal and tangent equivalences.
-/

namespace VPSP.P2NSRSResidualNormalTangentAssembly

open VPSP.P1FiniteDimensionalSubmersionNormal

noncomputable section

/-- The genuine Euclidean orthogonal assembly of the canonical residual
normal space and the residual kernel. -/
noncomputable def canonicalResidualNormalKernelAssembly
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (B : E →L[ℝ] G) :
    WithLp 2 (canonicalNormalSpace B × B.toLinearMap.ker) ≃ₗᵢ[ℝ] E :=
  let K : Submodule ℝ E := B.toLinearMap.ker
  (LinearIsometryEquiv.withLpProdComm 2 ℝ Kᗮ K).trans K.orthogonalDecomposition.symm

/-- The canonical residual normal--kernel assembly is literal ambient
addition on normal and kernel vectors. -/
theorem canonicalResidualNormalKernelAssembly_apply
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (B : E →L[ℝ] G)
    (n : canonicalNormalSpace B) (k : B.toLinearMap.ker) :
    canonicalResidualNormalKernelAssembly B (WithLp.toLp 2 (n, k)) = (n : E) + k := by
  change ((LinearIsometryEquiv.withLpProdComm 2 ℝ
    B.toLinearMap.kerᗮ B.toLinearMap.ker).trans
      B.toLinearMap.ker.orthogonalDecomposition.symm)
        (WithLp.toLp 2 (n, k)) = _
  change B.toLinearMap.ker.orthogonalDecomposition.symm
    (WithLp.toLp 2 (k, n)) = _
  simp [add_comm, Submodule.orthogonalDecomposition_symm_apply]

/-- Orthogonal normal--kernel assembly contributes no volume factor. -/
theorem normDet_canonicalResidualNormalKernelAssembly_eq_one
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (B : E →L[ℝ] G) :
    (canonicalResidualNormalKernelAssembly B).toContinuousLinearEquiv.toContinuousLinearMap.toLinearMap.normDet = 1 := by
  change (canonicalResidualNormalKernelAssembly B).toLinearIsometry.toLinearMap.normDet = 1
  exact (canonicalResidualNormalKernelAssembly B).toLinearIsometry.normDet_eq_one

end

end VPSP.P2NSRSResidualNormalTangentAssembly

#print axioms VPSP.P2NSRSResidualNormalTangentAssembly.canonicalResidualNormalKernelAssembly_apply
#print axioms VPSP.P2NSRSResidualNormalTangentAssembly.normDet_canonicalResidualNormalKernelAssembly_eq_one
