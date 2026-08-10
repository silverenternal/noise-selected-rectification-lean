import Research.NoiseSelectedRectification.P2NSRSResidualNormalTangentAssembly
import Research.NoiseSelectedRectification.P2NSRSFrozenGramProjection

/-!
# Exact normal--tangent--shear factorisation of a local inverse derivative

This is the algebraic C3 atom for NSR-S.  It makes no posterior or coarea
claim.  Given the two checked C6 blocks of a local inverse, it factors the
whole inverse derivative through the intrinsic normal inverse, the true
tangent equivalence, and a unit-volume Euclidean shear.
-/

namespace VPSP.P2NSRSInverseVolumeFactorisation

open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSEuclideanProductShear
open VPSP.P2NSRSFrozenGramProjection
open VPSP.P2NSRSResidualNormalTangentAssembly

noncomputable section

/-- The product of the intrinsic residual normal inverse and a selected true
tangent equivalence, written in the project's actual `WithLp 2` geometry. -/
noncomputable def normalTangentBlockEquiv
    {E G K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    (B : E →L[ℝ] G) (hsubmersion : B.toLinearMap.range = ⊤)
    (tangentEquiv : K ≃L[ℝ] B.toLinearMap.ker) :
    WithLp 2 (G × K) ≃L[ℝ]
      WithLp 2 (canonicalNormalSpace B × B.toLinearMap.ker) := by
  let normalEquiv : G ≃L[ℝ] canonicalNormalSpace B :=
    (canonicalNormalRestrictionEquiv B hsubmersion).symm.toContinuousLinearEquiv
  let rawBlock : (G × K) ≃L[ℝ] (canonicalNormalSpace B × B.toLinearMap.ker) :=
    normalEquiv.prodCongr tangentEquiv
  exact ((WithLp.prodContinuousLinearEquiv 2 ℝ G K).trans rawBlock).trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ (canonicalNormalSpace B)
      B.toLinearMap.ker).symm

/-- Ambient action of the normal/tangent block equivalence. -/
theorem canonicalResidualNormalKernelAssembly_normalTangentBlockEquiv_apply
    {E G K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    (B : E →L[ℝ] G) (hsubmersion : B.toLinearMap.range = ⊤)
    (tangentEquiv : K ≃L[ℝ] B.toLinearMap.ker) (g : G) (k : K) :
    canonicalResidualNormalKernelAssembly B
      (normalTangentBlockEquiv B hsubmersion tangentEquiv (WithLp.toLp 2 (g, k))) =
        ((canonicalNormalRestrictionEquiv B hsubmersion).symm g : E) +
          (tangentEquiv k : E) := by
  rw [canonicalResidualNormalKernelAssembly_apply]
  simp [normalTangentBlockEquiv, ContinuousLinearEquiv.prodCongr_apply]

/-- Exact C3 factorisation.  The hypotheses are precisely the live C6 normal
and tangent block identities for a local inverse derivative. -/
theorem inverseDerivative_eq_normalTangentShear
    {E G K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    (B : E →L[ℝ] G) (L : G →L[ℝ] E)
    (hsubmersion : B.toLinearMap.range = ⊤)
    (hright : B.comp L = ContinuousLinearMap.id ℝ G)
    (tangentEquiv : K ≃L[ℝ] B.toLinearMap.ker)
    (D : WithLp 2 (G × K) →L[ℝ] E)
    (hnormal : D.comp (euclideanProductInl G K) = L)
    (htangent : D.comp (euclideanProductInr G K) =
      B.toLinearMap.ker.subtypeL.comp tangentEquiv.toContinuousLinearMap) :
    D = (canonicalResidualNormalKernelAssembly B).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((normalTangentBlockEquiv B hsubmersion tangentEquiv).toContinuousLinearMap.comp
        (euclideanProductShear G K
          (rightInverseShearParameter B L hsubmersion hright tangentEquiv))) := by
  apply ContinuousLinearMap.ext
  rintro ⟨⟨g, k⟩⟩
  have hnormal_apply := congrArg (fun M : G →L[ℝ] E => M g) hnormal
  have htangent_apply := congrArg (fun M : K →L[ℝ] E => M k) htangent
  have hD : D (WithLp.toLp 2 (g, k)) = L g + (tangentEquiv k : E) := by
    rw [← euclideanProduct_inl_fst_add_inr_snd G K (WithLp.toLp 2 (g, k)), map_add]
    change (D.comp (euclideanProductInl G K)) g +
      (D.comp (euclideanProductInr G K)) k = _
    rw [hnormal, htangent]
    rfl
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hD]
  rw [euclideanProductShear_apply]
  have hassembly := canonicalResidualNormalKernelAssembly_normalTangentBlockEquiv_apply
    B hsubmersion tangentEquiv g
      (rightInverseShearParameter B L hsubmersion hright tangentEquiv g + k)
  change L g + (tangentEquiv k : E) =
    canonicalResidualNormalKernelAssembly B
      (normalTangentBlockEquiv B hsubmersion tangentEquiv
        (WithLp.toLp 2
          (g, rightInverseShearParameter B L hsubmersion hright tangentEquiv g + k)))
  rw [hassembly]
  have hsplit := rightInverse_eq_normalInverse_add_tangentShear B L hsubmersion hright tangentEquiv g
  have hnormalIntrinsic :
      ((frozenResidualNormalRightInverse B L hsubmersion g : canonicalNormalSpace B) : E) =
        ((canonicalNormalRestrictionEquiv B hsubmersion).symm g : E) := by
    have hmaps := frozenResidualNormalRightInverse_eq_canonicalNormalRestrictionEquiv_symm
      B L hsubmersion hright
    exact congrArg (fun M : G →ₗ[ℝ] canonicalNormalSpace B => ((M g : canonicalNormalSpace B) : E)) hmaps
  change L g + (tangentEquiv k : E) =
    ((canonicalNormalRestrictionEquiv B hsubmersion).symm g : E) +
      (tangentEquiv (rightInverseShearParameter B L hsubmersion hright tangentEquiv g + k) : E)
  rw [← hnormalIntrinsic]
  rw [hsplit]
  rw [map_add, Submodule.coe_add]
  exact add_assoc _ _ _

end

end VPSP.P2NSRSInverseVolumeFactorisation

#print axioms VPSP.P2NSRSInverseVolumeFactorisation.canonicalResidualNormalKernelAssembly_normalTangentBlockEquiv_apply
#print axioms VPSP.P2NSRSInverseVolumeFactorisation.inverseDerivative_eq_normalTangentShear
