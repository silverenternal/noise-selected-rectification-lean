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
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1CleanStratumLocalRecognition
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RectangularNormalGram
open VPSP.P2NSRSEuclideanProductCoordinate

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

/-- The true derivative kernel and the tangent factor used by the
rank-selected residual chart are equal by construction.  We retain the
equality as a named linear isometry instead of silently changing the subtype
in a block determinant calculation. -/
noncomputable def trueKernelToRankSelectedTangent
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    (fderiv ℝ f x).toLinearMap.ker ≃ₗᵢ[ℝ]
      (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker :=
  LinearIsometryEquiv.ofEq _ _ (ker_fderiv_derivativeRangeResidual_eq f hf x).symm

/-- The normal derivative block together with the explicitly transported
tangent identity.  This is a genuine Euclidean product equivalence, not a
max-norm product abbreviation.  Its normal factor is the only block that can
contribute a non-unit metric determinant. -/
noncomputable def euclideanNormalTangentProductBlockEquiv
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    WithLp 2 (submersionNormalSpace f x × (fderiv ℝ f x).toLinearMap.ker) ≃L[ℝ]
      WithLp 2 ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :=
  (((rankSelectedNormalRestrictionEquiv f x).toLinearEquiv.prodCongr
    (trueKernelToRankSelectedTangent f hf x).toLinearEquiv).withLpCongr 2).toContinuousLinearEquiv

/-- A deliberately explicit auxiliary isometry from the selected derivative
range back to the normal space.  It is used only to turn a rectangular
normal block into an endomorphism for determinant algebra; no choice of this
isometry enters the resulting `normDet`. -/
noncomputable def rankSelectedRangeToNormalIsometry
    (f : E → F) (x : E) :
    (fderiv ℝ f x).toLinearMap.range ≃ₗᵢ[ℝ] submersionNormalSpace f x :=
  let hdim : Module.finrank ℝ ((fderiv ℝ f x).toLinearMap.range) =
      Module.finrank ℝ (submersionNormalSpace f x) :=
    (rankSelectedNormalRestrictionEquiv f x).toLinearEquiv.finrank_eq.symm
  (stdOrthonormalBasis ℝ ((fderiv ℝ f x).toLinearMap.range)).equiv
    (stdOrthonormalBasis ℝ (submersionNormalSpace f x))
    (Fin.castOrderIso hdim).toEquiv

/-- The range-to-normal auxiliary map is genuinely an isometry, so it has
unit metric determinant.  This is the coordinate-free cancellation used in
the forthcoming product-determinant calculation. -/
theorem normDet_rankSelectedRangeToNormalIsometry_eq_one
    (f : E → F) (x : E) :
    (rankSelectedRangeToNormalIsometry f x).toLinearIsometry.toLinearMap.normDet = 1 := by
  exact (rankSelectedRangeToNormalIsometry f x).toLinearIsometry.normDet_eq_one

/-- Product isometry used to close the codomain of the normal derivative
block back to its domain.  The tangent transport is the inverse of the
previously named subtype equality, so both its metric and its typing are
visible in the determinant route. -/
noncomputable def euclideanProductBlockClosingIsometry
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    WithLp 2 ((fderiv ℝ f x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) ≃ₗᵢ[ℝ]
      WithLp 2 (submersionNormalSpace f x × (fderiv ℝ f x).toLinearMap.ker) :=
  LinearIsometryEquiv.withLpProdCongr 2
    (rankSelectedRangeToNormalIsometry f x)
    (trueKernelToRankSelectedTangent f hf x).symm

/-- Closing the codomain by the product isometry has unit metric determinant.
This is the exact point at which the subsequent determinant proof is allowed
to replace the rectangular product block by an endomorphism. -/
theorem normDet_euclideanProductBlockClosingIsometry_eq_one
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    (euclideanProductBlockClosingIsometry f hf x).toLinearIsometry.toLinearMap.normDet = 1 := by
  exact (euclideanProductBlockClosingIsometry f hf x).toLinearIsometry.normDet_eq_one

/-- The closed normal block, now an endomorphism of the intrinsic normal
space. -/
noncomputable def closedNormalBlockEndomorphism
    (f : E → F) (x : E) : Module.End ℝ (submersionNormalSpace f x) :=
  LinearMap.comp
    (rankSelectedRangeToNormalIsometry f x).toLinearIsometry.toLinearMap
    (rankSelectedNormalRestrictionEquiv f x).toContinuousLinearMap.toLinearMap

/-- The literal `WithLp 2` lift of the closed normal block and the tangent
identity.  This is the endomorphism whose ordinary determinant may be
calculated by `LinearMap.det_prodMap`. -/
noncomputable def closedNormalTangentProductEndomorphism
    (f : E → F) (_hf : ContDiff ℝ 1 f) (x : E) :
    Module.End ℝ (WithLp 2
      (submersionNormalSpace f x × (fderiv ℝ f x).toLinearMap.ker)) :=
  ((closedNormalBlockEndomorphism f x).prodMap (LinearMap.id :
    Module.End ℝ (fderiv ℝ f x).toLinearMap.ker)).withLpMap 2

/-- Closing the product block is exactly the `WithLp` lift of the closed raw
product endomorphism.  This equality is kept separate from determinant
algebra so no change-of-metric coercion is hidden in the final calculation. -/
theorem euclideanProductBlockClosing_comp_productBlock
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    LinearMap.comp
      (euclideanProductBlockClosingIsometry f hf x).toLinearIsometry.toLinearMap
      (euclideanNormalTangentProductBlockEquiv f hf x).toContinuousLinearMap.toLinearMap =
      closedNormalTangentProductEndomorphism f hf x := by
  rfl

/-- The codomain-closing isometry contributes no determinant: the `normDet`
of the original rectangular Euclidean product block is exactly that of its
closed endomorphism. -/
theorem normDet_closedNormalTangentProductEndomorphism_eq_productBlock
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    (closedNormalTangentProductEndomorphism f hf x).normDet =
      (euclideanNormalTangentProductBlockEquiv f hf x).toContinuousLinearMap.toLinearMap.normDet := by
  rw [← euclideanProductBlockClosing_comp_productBlock]
  have hdim : Module.finrank ℝ
      (WithLp 2 (submersionNormalSpace f x × (fderiv ℝ f x).toLinearMap.ker)) =
      Module.finrank ℝ (WithLp 2 ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)) := by
    exact (euclideanNormalTangentProductBlockEquiv f hf x).toLinearEquiv.finrank_eq
  rw [LinearMap.normDet_comp_of_finrank_eq _ _ hdim]
  have hclose :
      (euclideanProductBlockClosingIsometry f hf x).toLinearIsometry.toLinearMap.normDet = 1 := by
    exact normDet_euclideanProductBlockClosingIsometry_eq_one f hf x
  change (euclideanProductBlockClosingIsometry f hf x).toLinearIsometry.toLinearMap.normDet * _ = _
  rw [hclose, one_mul]

/-- `WithLp` lifting is a linear conjugacy for the closed endomorphism, so it
does not alter its ordinary determinant. -/
theorem det_closedNormalTangentProductEndomorphism
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    (closedNormalTangentProductEndomorphism f hf x).det =
      ((closedNormalBlockEndomorphism f x).prodMap (LinearMap.id :
        Module.End ℝ (fderiv ℝ f x).toLinearMap.ker)).det := by
  exact LinearMap.det_conj
    ((closedNormalBlockEndomorphism f x).prodMap (LinearMap.id :
      Module.End ℝ (fderiv ℝ f x).toLinearMap.ker))
    (WithLp.linearEquiv 2 ℝ
      (submersionNormalSpace f x × (fderiv ℝ f x).toLinearMap.ker)).symm

/-- The tangent identity has determinant one, so the closed product
endomorphism has the same ordinary determinant as its closed normal block. -/
theorem det_closedNormalTangentProductEndomorphism_eq_closedNormalBlock
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    (closedNormalTangentProductEndomorphism f hf x).det =
      (closedNormalBlockEndomorphism f x).det := by
  rw [det_closedNormalTangentProductEndomorphism, LinearMap.det_prodMap,
    LinearMap.det_id, mul_one]

/-- Closing the normal codomain by an isometry leaves the normal metric
determinant unchanged. -/
theorem normDet_closedNormalBlock_eq_rankSelectedNormalBlock
    (f : E → F) (x : E) :
    (closedNormalBlockEndomorphism f x).normDet =
      (rankSelectedNormalRestrictionEquiv f x).toContinuousLinearMap.toLinearMap.normDet := by
  unfold closedNormalBlockEndomorphism
  have hdim : Module.finrank ℝ (submersionNormalSpace f x) =
      Module.finrank ℝ ((fderiv ℝ f x).toLinearMap.range) :=
    (rankSelectedNormalRestrictionEquiv f x).toLinearEquiv.finrank_eq
  rw [LinearMap.normDet_comp_of_finrank_eq _ _ hdim]
  have hclose :
      (rankSelectedRangeToNormalIsometry f x).toLinearIsometry.toLinearMap.normDet = 1 := by
    exact normDet_rankSelectedRangeToNormalIsometry_eq_one f x
  rw [hclose, one_mul]

/-- The closed Euclidean normal--tangent endomorphism has precisely the
metric determinant of the rank-selected normal block.  The proof uses only
the verified `WithLp` conjugacy and `det_prodMap`; it does not identify any
raw product norm with the Euclidean norm. -/
theorem normDet_closedNormalTangentProductEndomorphism_eq_rankSelectedNormalBlock
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    (closedNormalTangentProductEndomorphism f hf x).normDet =
      (rankSelectedNormalRestrictionEquiv f x).toContinuousLinearMap.toLinearMap.normDet := by
  rw [LinearMap.normDet_eq_abs_det,
    det_closedNormalTangentProductEndomorphism_eq_closedNormalBlock]
  rw [← LinearMap.normDet_eq_abs_det (closedNormalBlockEndomorphism f x)]
  exact normDet_closedNormalBlock_eq_rankSelectedNormalBlock f x

/-- The genuine Euclidean product normal block has exactly the metric
determinant of the rank-selected normal restriction. -/
theorem normDet_euclideanNormalTangentProductBlock_eq_rankSelectedNormalBlock
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    (euclideanNormalTangentProductBlockEquiv f hf x).toContinuousLinearMap.toLinearMap.normDet =
      (rankSelectedNormalRestrictionEquiv f x).toContinuousLinearMap.toLinearMap.normDet := by
  rw [← normDet_closedNormalTangentProductEndomorphism_eq_productBlock]
  exact normDet_closedNormalTangentProductEndomorphism_eq_rankSelectedNormalBlock f hf x

/-- Exact block action of the Euclidean product factor. -/
theorem euclideanNormalTangentProductBlockEquiv_apply
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (n : submersionNormalSpace f x)
    (k : (fderiv ℝ f x).toLinearMap.ker) :
    euclideanNormalTangentProductBlockEquiv f hf x (WithLp.toLp 2 (n, k)) =
      WithLp.toLp 2 (rankSelectedNormalRestrictionEquiv f x n,
        trueKernelToRankSelectedTangent f hf x k) := by
  rfl

/-- On every genuine normal--tangent input, the rank-selected Euclidean
derivative is exactly the product normal block after the unit-volume ambient
assembly.  This is the compositional J1 statement needed before proving the
remaining product `normDet` lemma. -/
theorem euclideanRankSelectedProductDerivative_apply_assembly_block
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (n : submersionNormalSpace f x)
    (k : (fderiv ℝ f x).toLinearMap.ker) :
    euclideanRankSelectedProductDerivative f hf x
      (euclideanNormalTangentAssembly f x (WithLp.toLp 2 (n, k))) =
      euclideanNormalTangentProductBlockEquiv f hf x (WithLp.toLp 2 (n, k)) := by
  rw [euclideanNormalTangentAssembly_apply]
  let k' : (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker :=
    trueKernelToRankSelectedTangent f hf x k
  have hk' : (k' : E) = k := rfl
  rw [← hk']
  calc
    euclideanRankSelectedProductDerivative f hf x ((n : E) + (k' : E)) =
        WithLp.toLp 2 (rankSelectedNormalRestriction f x n, k') :=
      euclideanRankSelectedProductDerivative_normal_add_tangent_apply f hf x n k'
    _ = euclideanNormalTangentProductBlockEquiv f hf x (WithLp.toLp 2 (n, k)) := by
      exact (euclideanNormalTangentProductBlockEquiv_apply f hf x n k).symm

/-- Full linear factorisation of the rank-selected Euclidean derivative.
The first factor is the unit-volume orthogonal assembly inverse and the
second is the normal derivative product block.  This is the exact J1
factorisation from which a product `normDet` calculation may be made; no
nonlinear or positive-cell determinant statement is hidden in it. -/
theorem euclideanRankSelectedProductDerivative_factorisation
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    euclideanRankSelectedProductDerivative f hf x =
      (euclideanNormalTangentProductBlockEquiv f hf x).toContinuousLinearMap.comp
        (euclideanNormalTangentAssembly f x).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro z
  let q := (euclideanNormalTangentAssembly f x).symm z
  let n : submersionNormalSpace f x := (WithLp.ofLp q).1
  let k : (fderiv ℝ f x).toLinearMap.ker := (WithLp.ofLp q).2
  have hq : q = WithLp.toLp 2 (n, k) := by
    exact (WithLp.toLp_ofLp 2 q).symm
  have hz : z = euclideanNormalTangentAssembly f x (WithLp.toLp 2 (n, k)) := by
    rw [← hq]
    exact ((euclideanNormalTangentAssembly f x).apply_symm_apply z).symm
  rw [hz, euclideanRankSelectedProductDerivative_apply_assembly_block]
  simp

/-- The unit-volume normal--tangent assembly removes itself from the base
metric determinant.  The entire Euclidean rank-selected determinant is
therefore reduced to the named normal product block.  This is an exact
finite-dimensional equality, not a frozen-cell approximation. -/
theorem normDet_euclideanRankSelectedProductDerivative_eq_productBlock
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    (euclideanRankSelectedProductDerivative f hf x).toLinearMap.normDet =
      (euclideanNormalTangentProductBlockEquiv f hf x).toContinuousLinearMap.toLinearMap.normDet := by
  rw [euclideanRankSelectedProductDerivative_factorisation]
  change ((euclideanNormalTangentProductBlockEquiv f hf x).toContinuousLinearMap.toLinearMap ∘ₗ
    (euclideanNormalTangentAssembly f x).symm.toContinuousLinearEquiv.toContinuousLinearMap.toLinearMap).normDet = _
  have hdim : Module.finrank ℝ E =
      Module.finrank ℝ (WithLp 2
        (submersionNormalSpace f x × (fderiv ℝ f x).toLinearMap.ker)) := by
    exact (euclideanNormalTangentAssembly f x).toLinearEquiv.finrank_eq.symm
  rw [LinearMap.normDet_comp_of_finrank_eq _ _ hdim]
  have hassembly :
      (euclideanNormalTangentAssembly f x).symm.toLinearIsometry.toLinearMap.normDet = 1 := by
    exact (euclideanNormalTangentAssembly f x).symm.toLinearIsometry.normDet_eq_one
  change _ *
      (euclideanNormalTangentAssembly f x).symm.toLinearIsometry.toLinearMap.normDet = _
  rw [hassembly, mul_one]

/-- The base Euclidean rank-selected derivative has the intrinsic normal
Gram volume factor.  This closes the formerly missing J1 product-determinant
calculation entirely in the true `WithLp 2` metric. -/
theorem normDet_euclideanRankSelectedProductDerivative_eq_normalGramFactor
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    (euclideanRankSelectedProductDerivative f hf x).toLinearMap.normDet =
      normalGramFactor (submersionNormalRestriction f x) := by
  rw [normDet_euclideanRankSelectedProductDerivative_eq_productBlock,
    normDet_euclideanNormalTangentProductBlock_eq_rankSelectedNormalBlock]
  change normalGramFactor (rankSelectedNormalRestrictionEquiv f x).toContinuousLinearMap = _
  exact normalGramFactor_rankSelectedNormalRestrictionEquiv_eq f x

end

end VPSP.P2NSRSEuclideanNormalTangentAssembly

#print axioms VPSP.P2NSRSEuclideanNormalTangentAssembly.euclideanNormalTangentAssembly
#print axioms VPSP.P2NSRSEuclideanNormalTangentAssembly.euclideanNormalTangentAssembly_apply
#print axioms VPSP.P2NSRSEuclideanNormalTangentAssembly.normDet_euclideanNormalTangentAssembly_eq_one
#print axioms VPSP.P2NSRSEuclideanNormalTangentAssembly.trueKernelToRankSelectedTangent
#print axioms VPSP.P2NSRSEuclideanNormalTangentAssembly.euclideanNormalTangentProductBlockEquiv
#print axioms VPSP.P2NSRSEuclideanNormalTangentAssembly.rankSelectedRangeToNormalIsometry
#print axioms VPSP.P2NSRSEuclideanNormalTangentAssembly.normDet_rankSelectedRangeToNormalIsometry_eq_one
#print axioms VPSP.P2NSRSEuclideanNormalTangentAssembly.euclideanProductBlockClosingIsometry
#print axioms VPSP.P2NSRSEuclideanNormalTangentAssembly.normDet_euclideanProductBlockClosingIsometry_eq_one
#print axioms VPSP.P2NSRSEuclideanNormalTangentAssembly.closedNormalBlockEndomorphism
#print axioms VPSP.P2NSRSEuclideanNormalTangentAssembly.closedNormalTangentProductEndomorphism
#print axioms VPSP.P2NSRSEuclideanNormalTangentAssembly.euclideanProductBlockClosing_comp_productBlock
#print axioms VPSP.P2NSRSEuclideanNormalTangentAssembly.normDet_closedNormalTangentProductEndomorphism_eq_productBlock
#print axioms VPSP.P2NSRSEuclideanNormalTangentAssembly.det_closedNormalTangentProductEndomorphism
#print axioms VPSP.P2NSRSEuclideanNormalTangentAssembly.det_closedNormalTangentProductEndomorphism_eq_closedNormalBlock
#print axioms VPSP.P2NSRSEuclideanNormalTangentAssembly.normDet_closedNormalBlock_eq_rankSelectedNormalBlock
#print axioms VPSP.P2NSRSEuclideanNormalTangentAssembly.normDet_closedNormalTangentProductEndomorphism_eq_rankSelectedNormalBlock
#print axioms VPSP.P2NSRSEuclideanNormalTangentAssembly.normDet_euclideanNormalTangentProductBlock_eq_rankSelectedNormalBlock
#print axioms VPSP.P2NSRSEuclideanNormalTangentAssembly.euclideanNormalTangentProductBlockEquiv_apply
#print axioms VPSP.P2NSRSEuclideanNormalTangentAssembly.euclideanRankSelectedProductDerivative_apply_assembly_block
#print axioms VPSP.P2NSRSEuclideanNormalTangentAssembly.euclideanRankSelectedProductDerivative_factorisation
#print axioms VPSP.P2NSRSEuclideanNormalTangentAssembly.normDet_euclideanRankSelectedProductDerivative_eq_productBlock
#print axioms VPSP.P2NSRSEuclideanNormalTangentAssembly.normDet_euclideanRankSelectedProductDerivative_eq_normalGramFactor
