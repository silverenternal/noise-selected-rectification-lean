import Research.NoiseSelectedRectification.N1FixedPivotCanonicalDeterminantContinuity20260925

/-!
# Fixed-pivot identification of the canonical local-COV determinant

This file closes the pointwise algebraic gate left by
`N1FixedPivotCanonicalDeterminantContinuity20260925`.  After conjugating the
canonical ambient derivative by its base product derivative, the resulting
map on the frozen derivative-range/tangent product is upper block triangular.
Its tangent diagonal block is the identity and its normal diagonal block, in
the literal pivot derivative-image basis, is
`fixedPivotNormalTransitionMatrix`.
-/

namespace VPSP.N1FixedPivotCanonicalDeterminantIdentification20260925

open Set Module
open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1CleanStratumLocalRecognition
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P1RankSelectedInverseTubeDifferential
open VPSP.P1RankSelectedProductChartRegularity
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSPivotNormalScale
open VPSP.P2NSRSFixedPivotRangeProjection20260925
open VPSP.P2NSRSMovingCentreDeterminantLayers20260925
open VPSP.N1FixedPivotCanonicalDeterminantContinuity20260925

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The actual derivative of the canonical ambientized product coordinate at
an arbitrary evaluation point. -/
theorem localCOVCellDerivative_canonical_eq_comp
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x z : NSRSAmbient d) :
    localCOVCellDerivative data hclean x
        (canonicalTargetToAmbient data hclean x) z =
      (canonicalTargetToAmbient data hclean x).toContinuousLinearMap.comp
        ((fderiv ℝ (derivativeRangeResidual data.forward x) z).prod
          (orthogonalKernelCoordinate
            (fderiv ℝ (derivativeRangeResidual data.forward x) x))) := by
  unfold localCOVCellDerivative localCOVCellChart
  change fderiv ℝ (fun w =>
    (canonicalTargetToAmbient data hclean x)
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x w)) z = _
  rw [← rankSelectedProductCoordinate_eq_chart]
  exact ((canonicalTargetToAmbient data hclean x).hasFDerivAt.comp z
    (hasFDerivAt_rankSelectedProductCoordinate_at data.forward
      (hclean.1.of_le (by norm_num)) x z)).fderiv

/-- The literal pivot derivative-image family promoted to a basis of the
frozen derivative range. -/
def pivotDerivativeRangeBasis
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : normalPivotCell f I) :
    Basis {i : Fin m // i ∈ I} ℝ (fderiv ℝ f x).toLinearMap.range :=
  (pivotNormalFrameBasis f I x x.property).toBasis.map
    (rankSelectedNormalRestrictionEquiv f x).toLinearEquiv

@[simp]
theorem pivotDerivativeRangeBasis_apply
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : normalPivotCell f I) (i : {j : Fin m // j ∈ I}) :
    ((pivotDerivativeRangeBasis f I x i :
        (fderiv ℝ f x).toLinearMap.range) : NSRSAmbient m) =
      pivotDerivativeCoordinate f I i x := by
  rw [pivotDerivativeRangeBasis, Basis.map_apply]
  change (((rankSelectedNormalRestrictionEquiv f x)
      ((pivotNormalFrameBasis f I x x.property).toBasis i) :
        (fderiv ℝ f x).toLinearMap.range) : NSRSAmbient m) = _
  rw [show (pivotNormalFrameBasis f I x x.property).toBasis i =
      pivotNormalFrameSubtype f I x x.property i by
    exact pivotNormalFrameBasis_apply f I x x.property i]
  change ((rankSelectedNormalRestriction f x)
      (pivotNormalFrameSubtype f I x x.property i) : NSRSAmbient m) = _
  change ((derivativeRangeProjection (fderiv ℝ f x)
      ((fderiv ℝ f x) (pivotNormalFrame f I x i)) :
        (fderiv ℝ f x).toLinearMap.range) : NSRSAmbient m) = _
  rw [derivativeRangeProjection_apply_eq_rangeElement]
  rfl

/-- At every evaluation point the derivative of the frozen range residual is
the frozen range projection composed with the live derivative. -/
theorem fderiv_derivativeRangeResidual_at
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 1 f)
    (x z : NSRSAmbient d) :
    fderiv ℝ (derivativeRangeResidual f x) z =
      (derivativeRangeProjection (fderiv ℝ f x)).comp (fderiv ℝ f z) := by
  change fderiv ℝ (fun w => derivativeRangeProjection (fderiv ℝ f x) (f w)) z = _
  exact ((derivativeRangeProjection (fderiv ℝ f x)).hasFDerivAt.comp z
    ((hf.differentiable one_ne_zero) z).hasFDerivAt).fderiv

/-- In the literal derivative-image basis, the live normal derivative has
exactly the Cramer coefficients registered in
`fixedPivotNormalTransitionMatrix`. -/
theorem pivotDerivativeRangeBasis_repr_liveNormal
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 1 f)
    (I : Finset (Fin m)) (x : normalPivotCell f I)
    (z : NSRSAmbient d) (i j : {k : Fin m // k ∈ I}) :
    (pivotDerivativeRangeBasis f I x).repr
        ((fderiv ℝ (derivativeRangeResidual f x) z)
          (pivotNormalFrame f I x j)) i =
      fixedPivotNormalTransitionMatrix f I x z i j := by
  let b := pivotDerivativeRangeBasis f I x
  let c : {k : Fin m // k ∈ I} → ℝ :=
    fun a => fixedPivotNormalTransitionMatrix f I x z a j
  have hvec :
      (fderiv ℝ (derivativeRangeResidual f x) z)
          (pivotNormalFrame f I x j) =
        ∑ a, c a • b a := by
    apply Subtype.ext
    rw [fderiv_derivativeRangeResidual_at f hf x z]
    change (fderiv ℝ f x).toLinearMap.range.subtype
        (((derivativeRangeProjection (fderiv ℝ f x)).comp (fderiv ℝ f z))
          (pivotNormalFrame f I x j)) =
      (fderiv ℝ f x).toLinearMap.range.subtype (∑ a, c a • b a)
    rw [ContinuousLinearMap.comp_apply, map_sum]
    simp only [map_smul]
    change ((derivativeRangeProjection (fderiv ℝ f x)
      ((fderiv ℝ f z) (pivotNormalFrame f I x j)) :
        (fderiv ℝ f x).toLinearMap.range) : NSRSAmbient m) =
      ∑ a, c a • ((b a : (fderiv ℝ f x).toLinearMap.range) : NSRSAmbient m)
    rw [← fixedPivotRangeProjectionValue_eq_derivativeRangeProjection
      f I x ((fderiv ℝ f z) (pivotNormalFrame f I x j))]
    simp only [fixedPivotRangeProjectionValue, c,
      fixedPivotNormalTransitionMatrix]
    apply Finset.sum_congr rfl
    intro a _
    rw [pivotDerivativeRangeBasis_apply]
  rw [hvec]
  change b.equivFun (∑ a, c a • b a) i = c i
  rw [← b.equivFun_symm_apply c]
  exact congrFun (b.equivFun.apply_symm_apply c) i

/-- The base-product conjugate of the live product derivative.  This is the
endomorphism on the one fixed range/kernel product whose determinant equals
the canonical ambient determinant. -/
def frozenProductRelativeDerivative
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 1 f)
    (x : NSRSAmbient d) (z : NSRSAmbient d) :
    ((fderiv ℝ f x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) →ₗ[ℝ]
    ((fderiv ℝ f x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :=
  ((fderiv ℝ (derivativeRangeResidual f x) z).prod
      (orthogonalKernelCoordinate
        (fderiv ℝ (derivativeRangeResidual f x) x))).toLinearMap.comp
    (rankSelectedOrthogonalProductDerivativeEquiv f hf x).symm.toLinearMap

/-- The inverse base product derivative sends a derivative-image pivot basis
vector back to the corresponding literal pivot normal vector. -/
theorem baseProductDerivativeEquiv_symm_apply_pivot
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 1 f)
    (I : Finset (Fin m)) (x : normalPivotCell f I)
    (j : {k : Fin m // k ∈ I}) :
    (rankSelectedOrthogonalProductDerivativeEquiv f hf x).symm
        (pivotDerivativeRangeBasis f I x j, 0) =
      pivotNormalFrame f I x j := by
  let n : submersionNormalSpace f x :=
    pivotNormalFrameSubtype f I x x.property j
  have hb : pivotDerivativeRangeBasis f I x j =
      rankSelectedNormalRestriction f x n := by
    apply Subtype.ext
    rw [pivotDerivativeRangeBasis_apply]
    change (fderiv ℝ f x) (pivotNormalFrame f I x j) =
      ((derivativeRangeProjection (fderiv ℝ f x)
        ((fderiv ℝ f x) (pivotNormalFrame f I x j)) :
          (fderiv ℝ f x).toLinearMap.range) : NSRSAmbient m)
    rw [derivativeRangeProjection_apply_eq_rangeElement]
  rw [hb]
  exact rankSelectedOrthogonalProductChart_symm_derivative_apply_normal f hf x n

/-- The lower block of the conjugated derivative is literally the frozen
tangent identity. -/
theorem frozenProductRelativeDerivative_snd
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 1 f)
    (x z : NSRSAmbient d)
    (q : (fderiv ℝ f x).toLinearMap.range)
    (k : (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :
    (frozenProductRelativeDerivative f hf x z (q, k)).2 = k := by
  have h := congrArg Prod.snd
    ((rankSelectedOrthogonalProductDerivativeEquiv f hf x).apply_symm_apply (q, k))
  change orthogonalKernelCoordinate
      (fderiv ℝ (derivativeRangeResidual f x) x)
      ((rankSelectedOrthogonalProductDerivativeEquiv f hf x).symm (q, k)) = k at h
  exact h

/-- The upper-left matrix block of the conjugated derivative is precisely
the fixed-pivot Cramer transition matrix. -/
theorem frozenProductRelativeDerivative_normal_matrix_entry
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 1 f)
    (I : Finset (Fin m)) (x : normalPivotCell f I)
    (z : NSRSAmbient d) (i j : {k : Fin m // k ∈ I}) :
    (pivotDerivativeRangeBasis f I x).repr
        (frozenProductRelativeDerivative f hf x z
          (pivotDerivativeRangeBasis f I x j, 0)).1 i =
      fixedPivotNormalTransitionMatrix f I x z i j := by
  unfold frozenProductRelativeDerivative
  change (pivotDerivativeRangeBasis f I x).repr
      (((fderiv ℝ (derivativeRangeResidual f x) z).prod
        (orthogonalKernelCoordinate
          (fderiv ℝ (derivativeRangeResidual f x) x)))
        ((rankSelectedOrthogonalProductDerivativeEquiv f hf x).symm
          (pivotDerivativeRangeBasis f I x j, 0))).1 i = _
  rw [baseProductDerivativeEquiv_symm_apply_pivot f hf I x j]
  exact pivotDerivativeRangeBasis_repr_liveNormal f hf I x z i j

/-- The full conjugated derivative is upper block triangular; consequently
its determinant is the determinant of the fixed-pivot normal block. -/
theorem det_frozenProductRelativeDerivative_eq_fixedPivot
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 1 f)
    (I : Finset (Fin m)) (x : normalPivotCell f I)
    (z : NSRSAmbient d) :
    (frozenProductRelativeDerivative f hf x z).det =
      (fixedPivotNormalTransitionMatrix f I x z).det := by
  let bA := pivotDerivativeRangeBasis f I x
  let K := (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker
  let bK := Module.finBasis ℝ K
  let b := bA.prod bK
  let C : Matrix {i : Fin m // i ∈ I} (Fin (Module.finrank ℝ K)) ℝ :=
    fun i j => LinearMap.toMatrix b b
      (frozenProductRelativeDerivative f hf x z) (Sum.inl i) (Sum.inr j)
  have hmatrix : LinearMap.toMatrix b b
      (frozenProductRelativeDerivative f hf x z) =
      Matrix.fromBlocks (fixedPivotNormalTransitionMatrix f I x z) C 0 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simpa [b, LinearMap.toMatrix_apply] using
        (frozenProductRelativeDerivative_normal_matrix_entry f hf I x z i j)
    · rfl
    · simp [b, bA, bK, LinearMap.toMatrix_apply]
      rw [frozenProductRelativeDerivative_snd]
      simp
    · simp [b, bA, bK, LinearMap.toMatrix_apply, Matrix.one_apply]
      rw [frozenProductRelativeDerivative_snd]
      simp [Finsupp.single_apply, eq_comm]
  rw [← LinearMap.det_toMatrix b, hmatrix,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- Conjugating by the base product derivative identifies the determinant of
the literal canonical ambient derivative with the preceding frozen-product
endomorphism. -/
theorem det_canonicalLocalCOVDerivative_eq_fixedPivot
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (I : Finset (Fin m)) (x : normalPivotCell data.forward I)
    (z : NSRSAmbient d) :
    (localCOVCellDerivative data hclean x
      (canonicalTargetToAmbient data hclean x) z).det =
      (fixedPivotNormalTransitionMatrix data.forward I x z).det := by
  let A := rankSelectedOrthogonalProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)
  let Z := (fderiv ℝ (derivativeRangeResidual data.forward x) z).prod
    (orthogonalKernelCoordinate
      (fderiv ℝ (derivativeRangeResidual data.forward x) x))
  have hderiv :
      localCOVCellDerivative data hclean x
          (canonicalTargetToAmbient data hclean x) z =
        A.symm.toContinuousLinearMap.comp Z := by
    simpa [A, Z, canonicalTargetToAmbient] using
      localCOVCellDerivative_canonical_eq_comp data hclean (x : NSRSAmbient d) z
  have hconj := LinearMap.det_conj
    (localCOVCellDerivative data hclean x
      (canonicalTargetToAmbient data hclean x) z).toLinearMap A.toLinearEquiv
  have hrelative :
      (frozenProductRelativeDerivative data.forward
        (hclean.1.of_le (by norm_num)) x z).det =
      (localCOVCellDerivative data hclean x
        (canonicalTargetToAmbient data hclean x) z).det := by
    rw [hderiv] at hconj
    rw [hderiv]
    change (frozenProductRelativeDerivative data.forward
        (hclean.1.of_le (by norm_num)) x z).det =
      LinearMap.det (A.symm.toLinearMap.comp Z.toLinearMap)
    simpa [frozenProductRelativeDerivative, A, Z, LinearMap.comp_assoc] using hconj
  rw [← hrelative]
  exact det_frozenProductRelativeDerivative_eq_fixedPivot data.forward
    (hclean.1.of_le (by norm_num)) I x z

/-- The pointwise identification required by the fixed-pivot continuity
module is unconditional on every literal stratum/pivot piece. -/
theorem hasFixedPivotCanonicalDeterminantIdentification
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (I : Finset (Fin m)) :
    HasFixedPivotCanonicalDeterminantIdentification data hclean alpha I := by
  intro p
  exact det_canonicalLocalCOVDerivative_eq_fixedPivot data hclean I
    p.1.toPivot p.2

/-- Hence the literal canonical local-COV determinant is jointly continuous
on every fixed stratum/pivot piece, with no remaining algebraic premise. -/
theorem continuous_restrictedCanonicalLocalCOVDeterminant
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (I : Finset (Fin m)) :
    Continuous (restrictedCanonicalLocalCOVDeterminant
      data hclean alpha I) :=
  continuous_restrictedCanonicalLocalCOVDeterminant_of_identification
    data hclean alpha I
      (hasFixedPivotCanonicalDeterminantIdentification data hclean alpha I)

end

end VPSP.N1FixedPivotCanonicalDeterminantIdentification20260925

#print axioms VPSP.N1FixedPivotCanonicalDeterminantIdentification20260925.localCOVCellDerivative_canonical_eq_comp
#print axioms VPSP.N1FixedPivotCanonicalDeterminantIdentification20260925.det_frozenProductRelativeDerivative_eq_fixedPivot
#print axioms VPSP.N1FixedPivotCanonicalDeterminantIdentification20260925.det_canonicalLocalCOVDerivative_eq_fixedPivot
#print axioms VPSP.N1FixedPivotCanonicalDeterminantIdentification20260925.hasFixedPivotCanonicalDeterminantIdentification
#print axioms VPSP.N1FixedPivotCanonicalDeterminantIdentification20260925.continuous_restrictedCanonicalLocalCOVDeterminant
