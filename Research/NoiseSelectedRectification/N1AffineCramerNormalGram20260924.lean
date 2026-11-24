import Research.NoiseSelectedRectification.N1AffineClosedGridTaylorExact20260924

/-!
# Affine finite-pivot and normal-Gram calibration

This module evaluates the two derivative fields left in the literal affine
closed-grid integrand.  It uses the actual Euclidean derivative and its
actual derivative-defined normal line.  It contains no horizontal Hausdorff
transport, global intrinsic-budget, coarea, tail, or posterior assertion.
-/

namespace VPSP.N1AffineCramerNormalGram20260924

open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSPivotNormalScale
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.P2NSRSPositiveWitnessOwnership

noncomputable section

abbrev Plane := NSRSAmbient 2
abbrev Line := NSRSAmbient 1

private theorem affine_pairToPlane_smul (a : ℝ) (w : ℝ × ℝ) :
    pairToPlane (a • w) = a • pairToPlane w := by
  rw [← pairToPlaneLinear_apply, map_smul, pairToPlaneLinear_apply]

private theorem affinePlane_basis_zero_eq_pairToPlane :
    (EuclideanSpace.basisFun (Fin 2) ℝ 0 : Plane) = pairToPlane ((1 : ℝ), (0 : ℝ)) := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> simp [pairToPlane]

private theorem affinePlane_basis_one_eq_pairToPlane :
    (EuclideanSpace.basisFun (Fin 2) ℝ 1 : Plane) = pairToPlane ((0 : ℝ), (1 : ℝ)) := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> simp [pairToPlane]

/-- The literal affine derivative kills exactly the horizontal coordinate. -/
theorem affineSheet_fderiv_apply_eq_zero_iff_vertical_eq_zero (x u : Plane) :
    fderiv ℝ affineSheetPlaneForward x u = 0 ↔ (planeToPair u).2 = 0 := by
  rw [fderiv_affineSheetPlaneForward]
  change affineSheetPlaneForwardLinear u = 0 ↔ _
  rw [affineSheetPlaneForwardLinear_apply]
  unfold affineSheetPlaneForward
  rw [← scalarToLine_lineToScalar (0 : Line), scalarToLine_injective.eq_iff]
  rfl

/-- The actual kernel is the horizontal Euclidean coordinate line. -/
theorem affineSheet_fderiv_ker (x : Plane) :
    (fderiv ℝ affineSheetPlaneForward x).toLinearMap.ker =
      Submodule.span ℝ ({EuclideanSpace.basisFun (Fin 2) ℝ 0} : Set Plane) := by
  apply le_antisymm
  · intro u hu
    change fderiv ℝ affineSheetPlaneForward x u = 0 at hu
    have hv := (affineSheet_fderiv_apply_eq_zero_iff_vertical_eq_zero x u).mp hu
    have hu_eq : u = (planeToPair u).1 • (EuclideanSpace.basisFun (Fin 2) ℝ 0) := by
      calc
        u = pairToPlane (planeToPair u) := (pairToPlane_planeToPair u).symm
        _ = pairToPlane ((planeToPair u).1, 0) := by
          rw [show planeToPair u = ((planeToPair u).1, 0) by
            exact Prod.ext rfl hv]
        _ = (planeToPair u).1 • (EuclideanSpace.basisFun (Fin 2) ℝ 0) := by
          rw [affinePlane_basis_zero_eq_pairToPlane]
          convert affine_pairToPlane_smul (planeToPair u).1 ((1 : ℝ), (0 : ℝ)) using 1
          all_goals simp [smul_eq_mul]
    rw [hu_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · apply Submodule.span_le.2
    intro u hu
    rcases Set.mem_singleton_iff.mp hu with rfl
    apply (affineSheet_fderiv_apply_eq_zero_iff_vertical_eq_zero x _).mpr
    rw [affinePlane_basis_zero_eq_pairToPlane, planeToPair_pairToPlane]

/-- The derivative-defined normal space is the vertical Euclidean line. -/
theorem affineSheet_normalSpace_eq_vertical (x : Plane) :
    submersionNormalSpace affineSheetPlaneForward x =
      ℝ ∙ (EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
  unfold submersionNormalSpace canonicalNormalSpace
  rw [affineSheet_fderiv_ker]
  apply le_antisymm
  · intro u hu
    have huv : inner ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0) u = 0 :=
      (Submodule.mem_orthogonal _ _).mp hu _ (Submodule.subset_span (Set.mem_singleton _))
    have horth : inner ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 0 :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.inner_eq_zero (by decide)
    letI : Fact (Module.finrank ℝ Plane = 2) := ⟨finrank_euclideanSpace_fin⟩
    exact Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero
      ((EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.ne_zero 0)
      ((EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.ne_zero 1) huv horth
  · apply Submodule.span_le.2
    intro u hu
    rcases Set.mem_singleton_iff.mp hu with rfl
    apply (Submodule.mem_orthogonal _ _).mpr
    intro v hv
    rcases Submodule.mem_span_singleton.mp hv with ⟨a, ha⟩
    rw [← ha, inner_smul_left]
    rw [(EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.inner_eq_zero (by decide), mul_zero]

/-- The vertical standard unit vector is a literal orthonormal basis of the
actual affine normal subtype. -/
noncomputable def affineSheetNormalBasis (x : Plane) :
    OrthonormalBasis (Fin 1) ℝ (submersionNormalSpace affineSheetPlaneForward x) := by
  let v : Fin 1 → submersionNormalSpace affineSheetPlaneForward x := fun _ =>
    ⟨EuclideanSpace.basisFun (Fin 2) ℝ 1,
      by rw [affineSheet_normalSpace_eq_vertical]; exact Submodule.mem_span_singleton_self _⟩
  refine OrthonormalBasis.mk (v := v) ?_ ?_
  · rw [orthonormal_iff_ite]
    intro i j
    fin_cases i
    fin_cases j
    simpa [v] using (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one 1
  · intro u _
    have hup : (u : Plane) ∈ ℝ ∙ (EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
      rw [← affineSheet_normalSpace_eq_vertical]
      exact u.property
    rcases Submodule.mem_span_singleton.mp hup with ⟨a, ha⟩
    have hu : u = a • v 0 := by
      apply Subtype.ext
      simpa [v] using ha.symm
    rw [hu]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

theorem affineSheetNormalBasis_apply (x : Plane) (i : Fin 1) :
    (affineSheetNormalBasis x i : Plane) = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  rw [affineSheetNormalBasis, OrthonormalBasis.coe_mk]

/-- The true affine derivative maps the unit normal to the unit residual
vector. -/
theorem affineSheet_fderiv_apply_basis_one (x : Plane) :
    fderiv ℝ affineSheetPlaneForward x (EuclideanSpace.basisFun (Fin 2) ℝ 1) = scalarToLine 1 := by
  rw [fderiv_affineSheetPlaneForward]
  change affineSheetPlaneForwardLinear (EuclideanSpace.basisFun (Fin 2) ℝ 1) = _
  rw [affineSheetPlaneForwardLinear_apply]
  change scalarToLine ((planeToPair (EuclideanSpace.basisFun (Fin 2) ℝ 1)).2) = _
  rw [affinePlane_basis_one_eq_pairToPlane, planeToPair_pairToPlane]

private theorem norm_scalarToLine_one : ‖scalarToLine (1 : ℝ)‖ = 1 := by
  change ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm ![1]‖ = 1
  rw [PiLp.coe_symm_continuousLinearEquiv, PiLp.norm_eq_of_L2]
  norm_num

/-- The derivative-defined normal Gram is exactly one everywhere. -/
theorem affineSheet_submersionNormalGram_eq_one (x : Plane) :
    normalGramFactor (submersionNormalRestriction affineSheetPlaneForward x) = 1 := by
  let A := (submersionNormalRestriction affineSheetPlaneForward x).toLinearMap
  let b := affineSheetNormalBasis x
  have h := LinearMap.normDet_sq_eq_det_gram A b
  change A.normDet = 1
  have hreal : A.normDet ^ 2 = (Matrix.gram ℝ (fun i => A (b i))).det := by
    exact_mod_cast h
  rw [Matrix.det_fin_one, Matrix.gram_apply] at hreal
  have himage : A (b 0) = scalarToLine 1 := by
    change fderiv ℝ affineSheetPlaneForward x ((b 0 : submersionNormalSpace affineSheetPlaneForward x) : Plane) = _
    rw [affineSheetNormalBasis_apply, affineSheet_fderiv_apply_basis_one]
  rw [himage, real_inner_self_eq_norm_sq, norm_scalarToLine_one] at hreal
  have hpos := normalGramFactor_submersionNormalRestriction_pos affineSheetPlaneForward x
  change 0 < A.normDet at hpos
  nlinarith

/-- The exact normal Gram field used by the affine NSR-S skeleton is one. -/
theorem affineSheetNSRSSkeleton_normalGram_eq_one (x : Plane) :
    affineSheetNSRSSkeleton.normalGram x = 1 := by
  change normalGramFactor (rankSelectedNormalRestriction affineSheetPlaneForward x) = 1
  rw [normalGramFactor_rankSelectedNormalRestriction_eq]
  exact affineSheet_submersionNormalGram_eq_one x

/-- The affine derivative is an isometry on its actual vertical normal line. -/
theorem norm_fderiv_affineSheet_on_normal (x u : Plane)
    (hu : u ∈ submersionNormalSpace affineSheetPlaneForward x) :
    ‖fderiv ℝ affineSheetPlaneForward x u‖ = ‖u‖ := by
  rw [affineSheet_normalSpace_eq_vertical] at hu
  rcases Submodule.mem_span_singleton.mp hu with ⟨a, ha⟩
  rw [← ha, map_smul, affineSheet_fderiv_apply_basis_one]
  simp [norm_smul, norm_scalarToLine_one]

/-- Every live affine pivot has precisely the one normal coordinate. -/
theorem affineSheet_pivotCard_eq_one (x : Plane) (I : Finset (Fin 1))
    (hx : x ∈ normalPivotCell affineSheetPlaneForward I) :
    Fintype.card {i : Fin 1 // i ∈ I} = 1 := by
  apply pivotCard_eq_of_normalFinrank_eq affineSheetPlaneForward I x hx
  rw [affineSheet_normalSpace_eq_vertical]
  exact finrank_span_singleton
    ((EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.ne_zero 1)

private theorem pivotNormalFrame_mem_affineSheet_normalSpace (x : Plane) (I : Finset (Fin 1))
    (hx : x ∈ normalPivotCell affineSheetPlaneForward I)
    (i : {j : Fin 1 // j ∈ I}) :
    pivotNormalFrame affineSheetPlaneForward I x i ∈
      submersionNormalSpace affineSheetPlaneForward x := by
  rw [← span_pivotNormalFrame_eq_submersionNormalSpace_on_cell affineSheetPlaneForward I x hx]
  exact Submodule.subset_span ⟨i, rfl⟩

private theorem norm_pivotDerivativeCoordinate_affineSheet_eq_one (x : Plane) (I : Finset (Fin 1))
    (hx : x ∈ normalPivotCell affineSheetPlaneForward I)
    (i : {j : Fin 1 // j ∈ I}) :
    ‖pivotDerivativeCoordinate affineSheetPlaneForward I i x‖ = 1 := by
  unfold pivotDerivativeCoordinate
  rw [norm_fderiv_affineSheet_on_normal x _
    (pivotNormalFrame_mem_affineSheet_normalSpace x I hx i)]
  exact (pivotNormalFrame_orthonormal_on_cell affineSheetPlaneForward I x hx).norm_eq_one i

private theorem affineSheet_pivotGram_det_eq_one (x : Plane) (I : Finset (Fin 1))
    (hx : x ∈ normalPivotCell affineSheetPlaneForward I)
    (i : {j : Fin 1 // j ∈ I}) :
    (pivotDerivativeGram affineSheetPlaneForward I x).det = 1 := by
  obtain ⟨hunique⟩ : Nonempty (Unique {j : Fin 1 // j ∈ I}) := by
    exact Fintype.card_eq_one_iff_nonempty_unique.mp (affineSheet_pivotCard_eq_one x I hx)
  letI : Unique {j : Fin 1 // j ∈ I} := hunique
  rw [Matrix.det_unique]
  change inner ℝ (pivotDerivativeCoordinate affineSheetPlaneForward I default x)
    (pivotDerivativeCoordinate affineSheetPlaneForward I default x) = 1
  rw [real_inner_self_eq_norm_sq, norm_pivotDerivativeCoordinate_affineSheet_eq_one x I hx]
  norm_num

private theorem affineSheet_pivotGramInverseEntry_eq_one (x : Plane) (I : Finset (Fin 1))
    (hx : x ∈ normalPivotCell affineSheetPlaneForward I)
    (i j : {k : Fin 1 // k ∈ I}) :
    pivotDerivativeGramInverseEntry affineSheetPlaneForward I i j x = 1 := by
  obtain ⟨hunique⟩ : Nonempty (Unique {k : Fin 1 // k ∈ I}) := by
    exact Fintype.card_eq_one_iff_nonempty_unique.mp (affineSheet_pivotCard_eq_one x I hx)
  letI : Unique {k : Fin 1 // k ∈ I} := hunique
  have hdet : (pivotDerivativeGram affineSheetPlaneForward I x).det ≠ 0 := by
    rw [affineSheet_pivotGram_det_eq_one x I hx i]
    norm_num
  rw [pivotDerivativeGramInverseEntry, if_neg hdet]
  change (pivotDerivativeGram affineSheetPlaneForward I x).adjugate i j /
      (pivotDerivativeGram affineSheetPlaneForward I x).det = _
  rw [Matrix.adjugate_subsingleton, affineSheet_pivotGram_det_eq_one x I hx i]
  have hij : i = j := Subsingleton.elim _ _
  subst j
  simp

private theorem affineSheet_leftInverseEntry_abs_le_one (x : Plane) (I : Finset (Fin 1))
    (hx : x ∈ normalPivotCell affineSheetPlaneForward I)
    (i : {j : Fin 1 // j ∈ I}) (k : Fin 1) :
    |pivotDerivativeLeftInverseEntry affineSheetPlaneForward I i k x| ≤ 1 := by
  obtain ⟨hunique⟩ : Nonempty (Unique {j : Fin 1 // j ∈ I}) := by
    exact Fintype.card_eq_one_iff_nonempty_unique.mp (affineSheet_pivotCard_eq_one x I hx)
  letI : Unique {j : Fin 1 // j ∈ I} := hunique
  unfold pivotDerivativeLeftInverseEntry
  rw [Fintype.sum_unique, affineSheet_pivotGramInverseEntry_eq_one x I hx i default]
  simp only [one_mul]
  have hle : |pivotDerivativeOutputCoordinate affineSheetPlaneForward I i k x| ≤
      ‖pivotDerivativeCoordinate affineSheetPlaneForward I i x‖ := by
    exact abs_pivotDerivativeOutputCoordinate_le_norm affineSheetPlaneForward I i k x
  rw [norm_pivotDerivativeCoordinate_affineSheet_eq_one x I hx i] at hle
  simpa [Unique.eq_default i] using hle

/-- The actual globally glued finite-pivot scale has a uniform affine lower
bound `1/2`; it is the exact Cramer field in the closed-grid integrand. -/
theorem one_half_le_affineSheet_gluedCramerScale (x : Plane) :
    (2 : ℝ)⁻¹ ≤ gluedPivotDerivativeCramerScale affineSheetPlaneForward x := by
  have hcover : x ∈ ⋃ I : Finset (Fin 1), normalPivotCell affineSheetPlaneForward I := by
    rw [iUnion_normalPivotCell_eq_univ]
    trivial
  rcases Set.mem_iUnion.mp hcover with ⟨I, hI⟩
  rw [gluedPivotDerivativeCramerScale_eq_on_cell affineSheetPlaneForward I x hI]
  obtain ⟨hunique⟩ : Nonempty (Unique {j : Fin 1 // j ∈ I}) := by
    exact Fintype.card_eq_one_iff_nonempty_unique.mp (affineSheet_pivotCard_eq_one x I hI)
  letI : Unique {j : Fin 1 // j ∈ I} := hunique
  have hmass : pivotDerivativeLeftInverseEntryMass affineSheetPlaneForward I x ≤ 1 := by
    unfold pivotDerivativeLeftInverseEntryMass
    rw [Fintype.sum_unique, Fintype.sum_unique]
    exact affineSheet_leftInverseEntry_abs_le_one x I hI default default
  have hmass_nonneg := pivotDerivativeLeftInverseEntryMass_nonneg affineSheetPlaneForward I x
  rw [show (2 : ℝ) = 1 + 1 by norm_num]
  exact (inv_le_inv₀ (by norm_num) (by linarith)).2 (by linarith)

end
end VPSP.N1AffineCramerNormalGram20260924

#print axioms VPSP.N1AffineCramerNormalGram20260924.affineSheet_fderiv_apply_eq_zero_iff_vertical_eq_zero
#print axioms VPSP.N1AffineCramerNormalGram20260924.affineSheet_fderiv_ker
#print axioms VPSP.N1AffineCramerNormalGram20260924.affineSheet_normalSpace_eq_vertical
#print axioms VPSP.N1AffineCramerNormalGram20260924.affineSheet_submersionNormalGram_eq_one
#print axioms VPSP.N1AffineCramerNormalGram20260924.affineSheetNSRSSkeleton_normalGram_eq_one
#print axioms VPSP.N1AffineCramerNormalGram20260924.one_half_le_affineSheet_gluedCramerScale
