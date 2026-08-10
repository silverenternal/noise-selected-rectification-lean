import Research.NoiseSelectedRectification.P2NSRSInverseVolumeFactorisation

/-!
# Metric volume of the NSR-S inverse normal--tangent block

The exact C3 derivative factorisation is already checked.  This file isolates
the one remaining finite-dimensional calculation: after closing source and
target by explicit unit-volume isometries, the normal/tangent product has the
product of its intrinsic normal-inverse and tangent metric Jacobians.
-/

namespace VPSP.P2NSRSInverseBlockVolume

open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P2NSRSInverseVolumeFactorisation
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSEuclideanProductShear
open VPSP.P2NSRSResidualNormalTangentAssembly
open VPSP.P2NSRSFrozenGramProjection

noncomputable section

/-- A visible auxiliary isometry closing the residual codomain back to its
canonical normal space.  It is built from standard orthonormal bases and
contributes unit metric Jacobian. -/
noncomputable def normalToResidualIsometry
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (B : E →L[ℝ] G) (hsubmersion : B.toLinearMap.range = ⊤) :
    canonicalNormalSpace B ≃ₗᵢ[ℝ] G :=
  let hdim : Module.finrank ℝ (canonicalNormalSpace B) = Module.finrank ℝ G :=
    (canonicalNormalRestrictionEquiv B hsubmersion).finrank_eq
  (stdOrthonormalBasis ℝ (canonicalNormalSpace B)).equiv
    (stdOrthonormalBasis ℝ G) (Fin.castOrderIso hdim).toEquiv

/-- A visible auxiliary isometry closing the live residual kernel back to
the chosen tangent coordinate. -/
noncomputable def kernelToTangentIsometry
    {E G K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    (B : E →L[ℝ] G) (tangentEquiv : K ≃L[ℝ] B.toLinearMap.ker) :
    B.toLinearMap.ker ≃ₗᵢ[ℝ] K :=
  let hdim : Module.finrank ℝ B.toLinearMap.ker = Module.finrank ℝ K :=
    tangentEquiv.toLinearEquiv.finrank_eq.symm
  (stdOrthonormalBasis ℝ B.toLinearMap.ker).equiv
    (stdOrthonormalBasis ℝ K) (Fin.castOrderIso hdim).toEquiv

/-- The product closing isometry for the normal/tangent block. -/
noncomputable def normalTangentBlockClosingIsometry
    {E G K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    (B : E →L[ℝ] G) (hsubmersion : B.toLinearMap.range = ⊤)
    (tangentEquiv : K ≃L[ℝ] B.toLinearMap.ker) :
    WithLp 2 (canonicalNormalSpace B × B.toLinearMap.ker) ≃ₗᵢ[ℝ]
      WithLp 2 (G × K) :=
  LinearIsometryEquiv.withLpProdCongr 2
    (normalToResidualIsometry B hsubmersion)
    (kernelToTangentIsometry B tangentEquiv)

/-- Unit metric Jacobian of the product closing isometry. -/
theorem normDet_normalTangentBlockClosingIsometry_eq_one
    {E G K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    (B : E →L[ℝ] G) (hsubmersion : B.toLinearMap.range = ⊤)
    (tangentEquiv : K ≃L[ℝ] B.toLinearMap.ker) :
    (normalTangentBlockClosingIsometry B hsubmersion tangentEquiv).toLinearIsometry.toLinearMap.normDet = 1 := by
  exact (normalTangentBlockClosingIsometry B hsubmersion tangentEquiv).toLinearIsometry.normDet_eq_one

/-- The normal factor after closing its codomain by an isometry. -/
noncomputable def closedNormalInverseBlock
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (B : E →L[ℝ] G) (hsubmersion : B.toLinearMap.range = ⊤) :
    Module.End ℝ G :=
  LinearMap.comp (normalToResidualIsometry B hsubmersion).toLinearIsometry.toLinearMap
    (canonicalNormalRestrictionEquiv B hsubmersion).symm.toLinearMap

/-- The tangent factor after closing its codomain by an isometry. -/
noncomputable def closedTangentBlock
    {E G K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    (B : E →L[ℝ] G) (tangentEquiv : K ≃L[ℝ] B.toLinearMap.ker) :
    Module.End ℝ K :=
  LinearMap.comp (kernelToTangentIsometry B tangentEquiv).toLinearIsometry.toLinearMap
    tangentEquiv.toContinuousLinearMap.toLinearMap

/-- The closed normal/tangent product as an actual Euclidean endomorphism. -/
noncomputable def closedNormalTangentBlockEndomorphism
    {E G K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    (B : E →L[ℝ] G) (hsubmersion : B.toLinearMap.range = ⊤)
    (tangentEquiv : K ≃L[ℝ] B.toLinearMap.ker) :
    Module.End ℝ (WithLp 2 (G × K)) :=
  ((closedNormalInverseBlock B hsubmersion).prodMap
    (closedTangentBlock B tangentEquiv)).withLpMap 2

/-- Closing the output of the normal/tangent block is exactly the lifted
raw product endomorphism. -/
theorem normalTangentBlockClosing_comp_normalTangentBlockEquiv
    {E G K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    (B : E →L[ℝ] G) (hsubmersion : B.toLinearMap.range = ⊤)
    (tangentEquiv : K ≃L[ℝ] B.toLinearMap.ker) :
    LinearMap.comp
      (normalTangentBlockClosingIsometry B hsubmersion tangentEquiv).toLinearIsometry.toLinearMap
      (normalTangentBlockEquiv B hsubmersion tangentEquiv).toContinuousLinearMap.toLinearMap =
        closedNormalTangentBlockEndomorphism B hsubmersion tangentEquiv := by
  rfl

/-- The unit-volume output closing does not change the metric Jacobian of the
rectangular normal/tangent block. -/
theorem normDet_closedNormalTangentBlockEndomorphism_eq_normalTangentBlockEquiv
    {E G K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    (B : E →L[ℝ] G) (hsubmersion : B.toLinearMap.range = ⊤)
    (tangentEquiv : K ≃L[ℝ] B.toLinearMap.ker) :
    (closedNormalTangentBlockEndomorphism B hsubmersion tangentEquiv).normDet =
      (normalTangentBlockEquiv B hsubmersion tangentEquiv).toContinuousLinearMap.toLinearMap.normDet := by
  rw [← normalTangentBlockClosing_comp_normalTangentBlockEquiv]
  have hdim : Module.finrank ℝ (WithLp 2 (G × K)) =
      Module.finrank ℝ (WithLp 2 (canonicalNormalSpace B × B.toLinearMap.ker)) :=
    (normalTangentBlockEquiv B hsubmersion tangentEquiv).toLinearEquiv.finrank_eq
  rw [LinearMap.normDet_comp_of_finrank_eq _ _ hdim]
  have hclose :
      (normalTangentBlockClosingIsometry B hsubmersion tangentEquiv).toLinearIsometry.toLinearMap.normDet = 1 := by
    exact normDet_normalTangentBlockClosingIsometry_eq_one B hsubmersion tangentEquiv
  rw [hclose, one_mul]

/-- The `WithLp` lift of the closed product is an explicit linear conjugacy,
so ordinary determinant algebra may be carried out on the raw product. -/
theorem det_closedNormalTangentBlockEndomorphism
    {E G K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    (B : E →L[ℝ] G) (hsubmersion : B.toLinearMap.range = ⊤)
    (tangentEquiv : K ≃L[ℝ] B.toLinearMap.ker) :
    (closedNormalTangentBlockEndomorphism B hsubmersion tangentEquiv).det =
      ((closedNormalInverseBlock B hsubmersion).prodMap
        (closedTangentBlock B tangentEquiv)).det := by
  exact LinearMap.det_conj
    ((closedNormalInverseBlock B hsubmersion).prodMap
      (closedTangentBlock B tangentEquiv))
    (WithLp.linearEquiv 2 ℝ (G × K)).symm

/-- The closed product determinant is the product of its normal and tangent
determinants. -/
theorem det_closedNormalTangentBlockEndomorphism_eq_product
    {E G K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    (B : E →L[ℝ] G) (hsubmersion : B.toLinearMap.range = ⊤)
    (tangentEquiv : K ≃L[ℝ] B.toLinearMap.ker) :
    (closedNormalTangentBlockEndomorphism B hsubmersion tangentEquiv).det =
      (closedNormalInverseBlock B hsubmersion).det *
        (closedTangentBlock B tangentEquiv).det := by
  rw [det_closedNormalTangentBlockEndomorphism, LinearMap.det_prodMap]

/-- Closing the intrinsic normal inverse by an isometry preserves its metric
Jacobian. -/
theorem normDet_closedNormalInverseBlock_eq_normalInverse
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (B : E →L[ℝ] G) (hsubmersion : B.toLinearMap.range = ⊤) :
    (closedNormalInverseBlock B hsubmersion).normDet =
      (canonicalNormalRestrictionEquiv B hsubmersion).symm.toLinearMap.normDet := by
  unfold closedNormalInverseBlock
  have hdim : Module.finrank ℝ G = Module.finrank ℝ (canonicalNormalSpace B) :=
    (canonicalNormalRestrictionEquiv B hsubmersion).finrank_eq.symm
  rw [LinearMap.normDet_comp_of_finrank_eq _ _ hdim]
  have hclose :
      (normalToResidualIsometry B hsubmersion).toLinearIsometry.toLinearMap.normDet = 1 := by
    exact (normalToResidualIsometry B hsubmersion).toLinearIsometry.normDet_eq_one
  rw [hclose, one_mul]

/-- Closing the tangent equivalence by an isometry preserves its metric
Jacobian. -/
theorem normDet_closedTangentBlock_eq_tangent
    {E G K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    (B : E →L[ℝ] G) (tangentEquiv : K ≃L[ℝ] B.toLinearMap.ker) :
    (closedTangentBlock B tangentEquiv).normDet =
      tangentEquiv.toContinuousLinearMap.toLinearMap.normDet := by
  unfold closedTangentBlock
  have hdim : Module.finrank ℝ K = Module.finrank ℝ B.toLinearMap.ker :=
    tangentEquiv.toLinearEquiv.finrank_eq
  rw [LinearMap.normDet_comp_of_finrank_eq _ _ hdim]
  have hclose :
      (kernelToTangentIsometry B tangentEquiv).toLinearIsometry.toLinearMap.normDet = 1 := by
    exact (kernelToTangentIsometry B tangentEquiv).toLinearIsometry.normDet_eq_one
  rw [hclose, one_mul]

/-- The metric Jacobian of the closed product is the product of the two
closed block metric Jacobians. -/
theorem normDet_closedNormalTangentBlockEndomorphism_eq_product
    {E G K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    (B : E →L[ℝ] G) (hsubmersion : B.toLinearMap.range = ⊤)
    (tangentEquiv : K ≃L[ℝ] B.toLinearMap.ker) :
    (closedNormalTangentBlockEndomorphism B hsubmersion tangentEquiv).normDet =
      (closedNormalInverseBlock B hsubmersion).normDet *
        (closedTangentBlock B tangentEquiv).normDet := by
  rw [LinearMap.normDet_eq_abs_det,
    det_closedNormalTangentBlockEndomorphism_eq_product]
  rw [abs_mul,
    ← LinearMap.normDet_eq_abs_det (closedNormalInverseBlock B hsubmersion),
    ← LinearMap.normDet_eq_abs_det (closedTangentBlock B tangentEquiv)]

/-- The exact C3 product-volume identity. -/
theorem normDet_normalTangentBlockEquiv_eq_product
    {E G K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    (B : E →L[ℝ] G) (hsubmersion : B.toLinearMap.range = ⊤)
    (tangentEquiv : K ≃L[ℝ] B.toLinearMap.ker) :
    (normalTangentBlockEquiv B hsubmersion tangentEquiv).toContinuousLinearMap.toLinearMap.normDet =
      (canonicalNormalRestrictionEquiv B hsubmersion).symm.toLinearMap.normDet *
        tangentEquiv.toContinuousLinearMap.toLinearMap.normDet := by
  rw [← normDet_closedNormalTangentBlockEndomorphism_eq_normalTangentBlockEquiv]
  rw [normDet_closedNormalTangentBlockEndomorphism_eq_product,
    normDet_closedNormalInverseBlock_eq_normalInverse,
    normDet_closedTangentBlock_eq_tangent]

/-- Once the two C6 blocks are supplied, the exact inverse derivative has
the product of the intrinsic normal-inverse and tangent metric Jacobians.
The orthogonal assembly and the derived shear contribute exactly one. -/
theorem normDet_inverseDerivative_eq_normalInverse_mul_tangent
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
    D.toLinearMap.normDet =
      (canonicalNormalRestrictionEquiv B hsubmersion).symm.toLinearMap.normDet *
        tangentEquiv.toContinuousLinearMap.toLinearMap.normDet := by
  rw [inverseDerivative_eq_normalTangentShear B L hsubmersion hright tangentEquiv D hnormal htangent]
  change
    ((canonicalResidualNormalKernelAssembly B).toContinuousLinearEquiv.toContinuousLinearMap.toLinearMap ∘ₗ
      ((normalTangentBlockEquiv B hsubmersion tangentEquiv).toContinuousLinearMap.toLinearMap ∘ₗ
        (euclideanProductShear G K
          (rightInverseShearParameter B L hsubmersion hright tangentEquiv)).toLinearMap)).normDet = _
  have hdim : Module.finrank ℝ (WithLp 2 (G × K)) =
      Module.finrank ℝ (WithLp 2 (canonicalNormalSpace B × B.toLinearMap.ker)) :=
    (normalTangentBlockEquiv B hsubmersion tangentEquiv).toLinearEquiv.finrank_eq
  rw [LinearMap.normDet_comp_of_finrank_eq _ _ hdim]
  have hassembly :
      (canonicalResidualNormalKernelAssembly B).toContinuousLinearEquiv.toContinuousLinearMap.toLinearMap.normDet = 1 := by
    exact normDet_canonicalResidualNormalKernelAssembly_eq_one B
  rw [hassembly, one_mul]
  rw [LinearMap.normDet_comp_of_finrank_eq _ _ rfl]
  have hshear :
      (euclideanProductShear G K
        (rightInverseShearParameter B L hsubmersion hright tangentEquiv)).toLinearMap.normDet = 1 := by
    exact normDet_euclideanProductShear_eq_one G K
      (rightInverseShearParameter B L hsubmersion hright tangentEquiv)
  rw [hshear, mul_one, normDet_normalTangentBlockEquiv_eq_product]

/-- The intrinsic normal inverse has reciprocal live normal-Gram volume.  It
is identified with the Gram-projected right inverse before taking the
reciprocal, so the coefficient is not attached to an auxiliary pseudoinverse. -/
theorem normDet_intrinsicNormalInverse_eq_inv_normalGram
    {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (B : E →L[ℝ] G) (L : G →L[ℝ] E)
    (hsubmersion : B.toLinearMap.range = ⊤)
    (hright : B.comp L = ContinuousLinearMap.id ℝ G) :
    (canonicalNormalRestrictionEquiv B hsubmersion).symm.toLinearMap.normDet =
      (VPSP.P1RectangularNormalGram.normalGramFactor
        (canonicalNormalRestriction B))⁻¹ := by
  have hmaps := frozenResidualNormalRightInverse_eq_canonicalNormalRestrictionEquiv_symm
    B L hsubmersion hright
  rw [← hmaps]
  exact normalGramFactor_frozenResidualNormalRightInverse_eq_inv
    B L hsubmersion hright

end

end VPSP.P2NSRSInverseBlockVolume

#print axioms VPSP.P2NSRSInverseBlockVolume.normDet_normalTangentBlockClosingIsometry_eq_one
#print axioms VPSP.P2NSRSInverseBlockVolume.normalTangentBlockClosing_comp_normalTangentBlockEquiv
#print axioms VPSP.P2NSRSInverseBlockVolume.normDet_normalTangentBlockEquiv_eq_product
#print axioms VPSP.P2NSRSInverseBlockVolume.normDet_inverseDerivative_eq_normalInverse_mul_tangent
#print axioms VPSP.P2NSRSInverseBlockVolume.normDet_intrinsicNormalInverse_eq_inv_normalGram
#print axioms VPSP.P2NSRSFrozenGramProjection.normalGramFactor_frozenResidualNormalRightInverse_eq_inv
