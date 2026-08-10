import Research.NoiseSelectedRectification.P2NSRSPeriodicNormalGram
import Research.NoiseSelectedRectification.P2NSRSPivotNormalScale

/-!
# Literal derivative on the periodic noncompact sheet

This is the first sheet-side `G_q` node.  It computes the transported
Fréchet derivative in the actual Euclidean ambient before attempting any
rank-one normal-space, selector, or Hausdorff integral statement.
-/

namespace VPSP.P2NSRSPeriodicSheetDerivative

open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicNormalGram
open VPSP.P2NSRSPivotNormalScale

noncomputable section

/-- Full coordinate-free action of the literal sheet derivative.  The only
surviving source coefficient is the vertical coordinate after the explicit
Euclidean transport. -/
theorem fderiv_periodicPlaneForward_apply_on_sheet (s : ℝ) (u : Plane) :
    fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s)) u =
      pairToPlane ((planeToPair u).2 • (Real.sin (Real.pi * s), -1)) := by
  rw [fderiv_periodicPlaneForward]
  simp only [ContinuousLinearMap.comp_apply, planeToPairLinear_apply, pairToPlaneLinear_apply]
  rw [planeToPair_pairToPlane]
  exact congrArg pairToPlane (periodicMixedForwardDerivative_on_sheet s (planeToPair u))

/-- Exact kernel test for the transported sheet derivative.  This identifies
the geometric tangential direction at the level of the true `fderiv`; no
rank-one proxy is inserted. -/
theorem fderiv_periodicPlaneForward_apply_eq_zero_iff_vertical_eq_zero
    (s : ℝ) (u : Plane) :
    fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s)) u = 0 ↔
      (planeToPair u).2 = 0 := by
  rw [fderiv_periodicPlaneForward_apply_on_sheet]
  constructor
  · intro h
    have hpair : (planeToPair u).2 • (Real.sin (Real.pi * s), (-1 : ℝ)) = 0 := by
      apply pairToPlane_injective
      simpa only [← pairToPlaneLinear_apply, map_zero] using h
    rcases smul_eq_zero.mp hpair with hvertical | hnormal
    · exact hvertical
    · have hminus : (-1 : ℝ) = 0 := by
        simpa using congrArg Prod.snd hnormal
      norm_num at hminus
  · intro h
    simp [h]
    rw [← pairToPlaneLinear_apply, map_zero]

/-- In transported Euclidean coordinates, a vector with zero vertical
component is literally a multiple of the horizontal basis vector.  Keeping
this elementary transport lemma separate makes the later kernel computation
about the actual `fderiv`, rather than about an informal product model. -/
theorem plane_eq_horizontal_smul_of_vertical_eq_zero (u : Plane)
    (hvertical : (planeToPair u).2 = 0) :
    u = (planeToPair u).1 • (EuclideanSpace.basisFun (Fin 2) ℝ 0) := by
  calc
    u = pairToPlane (planeToPair u) := (pairToPlane_planeToPair u).symm
    _ = pairToPlane ((planeToPair u).1, 0) := by
      congr 1
      ext <;> simp [hvertical]
    _ = (planeToPair u).1 • (EuclideanSpace.basisFun (Fin 2) ℝ 0) := by
      rw [periodicPlane_basis_zero_eq_pairToPlane]
      convert pairToPlane_smul (planeToPair u).1 ((1 : ℝ), (0 : ℝ)) using 1
      all_goals simp [smul_eq_mul]

/-- Tangential coordinate vectors are killed on the literal selected sheet. -/
theorem fderiv_periodicPlaneForward_apply_basis_zero_on_sheet (s : ℝ) :
    fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s))
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 0 := by
  rw [periodicPlane_basis_zero_eq_pairToPlane, fderiv_periodicPlaneForward]
  simp only [ContinuousLinearMap.comp_apply, planeToPairLinear_apply, pairToPlaneLinear_apply,
    planeToPair_pairToPlane]
  rw [periodicMixedForwardDerivative_on_sheet]
  norm_num
  rw [← pairToPlaneLinear_apply, map_zero]

/-- The literal sheet derivative has exactly the horizontal tangent line as
its kernel.  This is the required geometric input before taking an
orthogonal complement to define the rank-one normal space. -/
theorem fderiv_periodicPlaneForward_ker_on_sheet (s : ℝ) :
    (fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s))).toLinearMap.ker =
      Submodule.span ℝ ({EuclideanSpace.basisFun (Fin 2) ℝ 0} : Set Plane) := by
  apply le_antisymm
  · intro u hu
    change fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s)) u = 0 at hu
    rw [plane_eq_horizontal_smul_of_vertical_eq_zero u
      ((fderiv_periodicPlaneForward_apply_eq_zero_iff_vertical_eq_zero s u).mp hu)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · apply Submodule.span_le.2
    intro u hu
    rcases Set.mem_singleton_iff.mp hu with rfl
    change fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s))
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 0
    exact fderiv_periodicPlaneForward_apply_basis_zero_on_sheet s

/-- The derivative-defined normal space of the noncompact sheet is the
orthogonal complement of its literal horizontal tangent line.  The statement
is intentionally expressed as a submodule equality: a future Gram or
Hausdorff calculation must still instantiate the rank-one restriction rather
than replacing it by a coordinate proxy. -/
theorem periodicPlaneForward_normalSpace_on_sheet (s : ℝ) :
    submersionNormalSpace periodicPlaneForward (pairToPlane (periodicSheetPoint s)) =
      (Submodule.span ℝ ({EuclideanSpace.basisFun (Fin 2) ℝ 0} : Set Plane))ᗮ := by
  unfold submersionNormalSpace VPSP.P1FiniteDimensionalSubmersionNormal.canonicalNormalSpace
  rw [fderiv_periodicPlaneForward_ker_on_sheet]

/-- The vertical standard Euclidean coordinate lies in the true
derivative-defined sheet normal space. -/
theorem periodicPlane_basis_one_mem_normalSpace_on_sheet (s : ℝ) :
    EuclideanSpace.basisFun (Fin 2) ℝ 1 ∈
      submersionNormalSpace periodicPlaneForward (pairToPlane (periodicSheetPoint s)) := by
  rw [periodicPlaneForward_normalSpace_on_sheet, Submodule.mem_orthogonal]
  intro u hu
  rcases Submodule.mem_span_singleton.mp hu with ⟨a, ha⟩
  rw [← ha, inner_smul_left]
  have horth : inner ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0)
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 0 :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.inner_eq_zero (by decide)
  rw [horth, mul_zero]

/-- In the two-dimensional Euclidean ambient, the orthogonal complement of
the sheet tangent is exactly the vertical line.  This closes the rank-one
source normal geometry for the literal derivative, while leaving the
separate codomain-range and Hausdorff-disintegration bridges explicit. -/
theorem periodicPlaneForward_normalSpace_eq_vertical_on_sheet (s : ℝ) :
    submersionNormalSpace periodicPlaneForward (pairToPlane (periodicSheetPoint s)) =
      ℝ ∙ (EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
  rw [periodicPlaneForward_normalSpace_on_sheet]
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
    have horth : inner ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 0 :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.inner_eq_zero (by decide)
    rw [horth, mul_zero]

/-- The derivative-defined sheet normal space is genuinely one-dimensional.
This is kept separate from the derivative range rank: the next Borel-Cramer
node needs the dimension of its *source* pivot frame. -/
theorem finrank_periodicPlaneForward_normalSpace_on_sheet (s : ℝ) :
    Module.finrank ℝ
      (submersionNormalSpace periodicPlaneForward
        (pairToPlane (periodicSheetPoint s))) = 1 := by
  rw [periodicPlaneForward_normalSpace_eq_vertical_on_sheet]
  exact finrank_span_singleton
    ((EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.ne_zero 1)

/-- Any actually selected Borel pivot pattern on the literal sheet has one
active coordinate.  The result deliberately leaves the coordinate label
unspecified: selector periodicity is not assumed or needed. -/
theorem periodicSheet_pivotCard_eq_one (s : ℝ) (I : Finset (Fin 2))
    (hx : pairToPlane (periodicSheetPoint s) ∈ normalPivotCell periodicPlaneForward I) :
    Fintype.card {i : Fin 2 // i ∈ I} = 1 := by
  exact pivotCard_eq_of_normalFinrank_eq periodicPlaneForward I
    (pairToPlane (periodicSheetPoint s)) hx
    (finrank_periodicPlaneForward_normalSpace_on_sheet s)

/-- The selected sheet derivative has literal rank one.  This is derived from
the verified kernel and finite-dimensional rank--nullity, not from reading a
nonzero matrix entry as a rank assertion. -/
theorem finrank_periodicPlaneForward_fderiv_range_on_sheet (s : ℝ) :
    Module.finrank ℝ
      (fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s))).toLinearMap.range = 1 := by
  have hkernel : Module.finrank ℝ
      (fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s))).toLinearMap.ker = 1 := by
    rw [fderiv_periodicPlaneForward_ker_on_sheet]
    exact finrank_span_singleton
      ((EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.ne_zero 0)
  have hsum := (fderiv ℝ periodicPlaneForward
    (pairToPlane (periodicSheetPoint s))).toLinearMap.finrank_range_add_finrank_ker
  rw [finrank_euclideanSpace_fin, hkernel] at hsum
  omega

/-- The literal derivative has a uniform lower singular bound on its true
sheet normal line.  The proof reads the second Euclidean coordinate only
after the certified coordinate transport; it does not identify the ambient
Euclidean norm with the raw product max norm. -/
theorem norm_le_fderiv_periodicPlaneForward_on_normal_sheet (s : ℝ)
    (u : Plane)
    (hu : u ∈ submersionNormalSpace periodicPlaneForward
      (pairToPlane (periodicSheetPoint s))) :
    ‖u‖ ≤ ‖fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s)) u‖ := by
  rw [periodicPlaneForward_normalSpace_eq_vertical_on_sheet] at hu
  rcases Submodule.mem_span_singleton.mp hu with ⟨a, ha⟩
  have hvalue : fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s)) u =
      a • pairToPlane (Real.sin (Real.pi * s), -1) := by
    rw [← ha, map_smul, fderiv_periodicPlaneForward_apply_on_sheet,
      periodicPlane_basis_one_eq_pairToPlane, planeToPair_pairToPlane]
    norm_num
  calc
    ‖u‖ = ‖a • (EuclideanSpace.basisFun (Fin 2) ℝ 1)‖ := by rw [ha]
    _ = |a| := by
      rw [norm_smul]
      simp
    _ = |(planeToPair (fderiv ℝ periodicPlaneForward
        (pairToPlane (periodicSheetPoint s)) u)).2| := by
      rw [hvalue, ← pairToPlane_smul, planeToPair_pairToPlane]
      simp [smul_eq_mul]
    _ ≤ ‖fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s)) u‖ :=
      abs_planeToPair_snd_le_norm _

/-- The frozen range selected by the actual sheet derivative is the literal
line generated by its vertical normal image.  This is a range-submodule
identity, not merely a statement that the displayed vector is nonzero. -/
theorem fderiv_periodicPlaneForward_range_eq_normal_image_on_sheet (s : ℝ) :
    (fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s))).toLinearMap.range =
      ℝ ∙ pairToPlane (Real.sin (Real.pi * s), -1) := by
  apply le_antisymm
  · intro y hy
    rcases hy with ⟨u, rfl⟩
    change fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s)) u ∈ _
    rw [fderiv_periodicPlaneForward_apply_on_sheet]
    rw [pairToPlane_smul]
    exact Submodule.smul_mem (ℝ ∙ pairToPlane (Real.sin (Real.pi * s), -1)) _
      (Submodule.mem_span_singleton_self _)
  · apply Submodule.span_le.2
    intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    refine ⟨EuclideanSpace.basisFun (Fin 2) ℝ 1, ?_⟩
    change fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s))
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) = _
    rw [fderiv_periodicPlaneForward_apply_on_sheet,
      periodicPlane_basis_one_eq_pairToPlane, planeToPair_pairToPlane]
    norm_num

/-- Exact Euclidean norm square of the explicit coordinate transport.  The
source pair retains its product norm elsewhere in the development, so this
lemma states the `ℓ²` identity only after transport into `Plane`. -/
theorem norm_sq_pairToPlane (a b : ℝ) :
    ‖pairToPlane (a, b)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  change ‖(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm ![a, b]‖ ^ 2 =
    a ^ 2 + b ^ 2
  rw [PiLp.coe_symm_continuousLinearEquiv]
  rw [PiLp.norm_sq_eq_of_L2]
  norm_num

/-- The squared Euclidean length of the true unit normal image is exactly
`1 + sin(πs)^2`.  This is the concrete rank-one normal-Gram square that the
next restriction-level lemma must transfer to the live selected normal block. -/
theorem norm_sq_fderiv_periodicPlaneForward_basis_one_on_sheet (s : ℝ) :
    ‖fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s))
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)‖ ^ 2 = 1 + Real.sin (Real.pi * s) ^ 2 := by
  rw [fderiv_periodicPlaneForward_apply_on_sheet,
    periodicPlane_basis_one_eq_pairToPlane, planeToPair_pairToPlane]
  norm_num
  rw [norm_sq_pairToPlane]
  ring

/-- The literal unit normal image has the sharp elementary interval needed
for later Cramer and Gram estimates.  The lower bound comes from the true
normal-line inequality; the upper bound is a separately certified transport
bound and does not identify product and Euclidean norms. -/
theorem one_le_norm_fderiv_periodicPlaneForward_basis_one_on_sheet (s : ℝ) :
    1 ≤ ‖fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s))
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)‖ := by
  have h := norm_le_fderiv_periodicPlaneForward_on_normal_sheet s
    (EuclideanSpace.basisFun (Fin 2) ℝ 1)
    (periodicPlane_basis_one_mem_normalSpace_on_sheet s)
  simpa using h

theorem norm_fderiv_periodicPlaneForward_basis_one_on_sheet_le_sqrt_two (s : ℝ) :
    ‖fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s))
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)‖ ≤ Real.sqrt 2 := by
  rw [fderiv_periodicPlaneForward_apply_on_sheet,
    periodicPlane_basis_one_eq_pairToPlane, planeToPair_pairToPlane]
  norm_num
  calc
    ‖pairToPlane (Real.sin (Real.pi * s), -1)‖ ≤
        Real.sqrt 2 * ‖(Real.sin (Real.pi * s), (-1 : ℝ))‖ :=
      norm_pairToPlane_le_sqrt_two_prod_norm _
    _ = Real.sqrt 2 := by
      rw [Prod.norm_def]
      have hsin : |Real.sin (Real.pi * s)| ≤ 1 := Real.abs_sin_le_one _
      rw [max_eq_right (by simpa using hsin)]
      norm_num

/-- The actual Euclidean image of the vertical coordinate is the literal
sheet normal vector.  No product norm is used in this equality. -/
theorem fderiv_periodicPlaneForward_apply_basis_one_on_sheet (s : ℝ) :
    fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s))
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      pairToPlane (Real.sin (Real.pi * s), -1) := by
  rw [periodicPlane_basis_one_eq_pairToPlane, fderiv_periodicPlaneForward]
  simp only [ContinuousLinearMap.comp_apply, planeToPairLinear_apply, pairToPlaneLinear_apply,
    planeToPair_pairToPlane]
  rw [periodicMixedForwardDerivative_on_sheet]
  norm_num

/-- The canonical unit vector of the verified one-dimensional sheet normal
space.  It is a subtype only after its membership in the true
derivative-defined normal space has been proved. -/
noncomputable def periodicSheetNormalUnit (s : ℝ) :
    submersionNormalSpace periodicPlaneForward (pairToPlane (periodicSheetPoint s)) :=
  ⟨EuclideanSpace.basisFun (Fin 2) ℝ 1,
    periodicPlane_basis_one_mem_normalSpace_on_sheet s⟩

theorem norm_periodicSheetNormalUnit (s : ℝ) : ‖periodicSheetNormalUnit s‖ = 1 := by
  change ‖(EuclideanSpace.basisFun (Fin 2) ℝ 1 : Plane)‖ = 1
  simpa only [EuclideanSpace.basisFun_apply, norm_one] using
    (PiLp.norm_single (p := 2) (β := fun _ : Fin 2 => ℝ) (1 : Fin 2) (1 : ℝ))

/-- The one-element family formed by the canonical normal unit is
orthonormal. -/
theorem periodicSheetNormalUnit_orthonormal (s : ℝ) :
    Orthonormal ℝ (fun _ : Fin 1 => periodicSheetNormalUnit s) := by
  rw [orthonormal_subsingleton_iff]
  intro _
  exact norm_periodicSheetNormalUnit s

/-- The canonical normal unit spans the entire derivative-defined normal
space.  This makes the one-dimensional normal coordinate a formal object,
not merely a picture attached to the sheet. -/
theorem top_le_span_periodicSheetNormalUnit (s : ℝ) :
    ⊤ ≤ Submodule.span ℝ (Set.range (fun _ : Fin 1 => periodicSheetNormalUnit s)) := by
  intro u _
  have huvertical : (u : Plane) ∈ ℝ ∙ (EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
    rw [← periodicPlaneForward_normalSpace_eq_vertical_on_sheet s]
    exact u.property
  rcases Submodule.mem_span_singleton.mp huvertical with ⟨a, ha⟩
  have hsubtype : u = a • periodicSheetNormalUnit s := by
    apply Subtype.ext
    simpa [periodicSheetNormalUnit] using ha.symm
  rw [hsubtype]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

/-- A named orthonormal basis for the actual one-dimensional normal space.
The later normal-Gram computation will use this basis and a separately
constructed range basis, so no hidden coordinate identification enters the
determinant. -/
noncomputable def periodicSheetNormalBasis (s : ℝ) :
    OrthonormalBasis (Fin 1) ℝ
      (submersionNormalSpace periodicPlaneForward (pairToPlane (periodicSheetPoint s))) :=
  OrthonormalBasis.mk (periodicSheetNormalUnit_orthonormal s)
    (top_le_span_periodicSheetNormalUnit s)

theorem periodicSheetNormalBasis_apply (s : ℝ) (i : Fin 1) :
    periodicSheetNormalBasis s i = periodicSheetNormalUnit s := by
  rw [periodicSheetNormalBasis, OrthonormalBasis.coe_mk]

/-- Coordinate matrix of the actual derivative at a sheet point.  Together
with the preceding literal kernel/normal-line theorems, this is the complete
rank-one source-side datum.  A separate node must still identify the selected
codomain range, its normal Gram, and the Hausdorff measure convention. -/
theorem periodicPlaneForward_fderiv_toMatrix_on_sheet (s : ℝ) :
    (fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s))).toLinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis =
      !![0, Real.sin (Real.pi * s); 0, -1] := by
  ext i j
  simp only [LinearMap.toMatrix_apply]
  fin_cases i <;> fin_cases j
  · change (fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s))
      (EuclideanSpace.basisFun (Fin 2) ℝ 0)).ofLp 0 = _
    rw [fderiv_periodicPlaneForward_apply_basis_zero_on_sheet]
    simp
  · change (fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s))
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)).ofLp 0 = _
    rw [fderiv_periodicPlaneForward_apply_basis_one_on_sheet]
    simp [pairToPlane]
  · change (fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s))
      (EuclideanSpace.basisFun (Fin 2) ℝ 0)).ofLp 1 = _
    rw [fderiv_periodicPlaneForward_apply_basis_zero_on_sheet]
    simp
  · change (fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s))
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)).ofLp 1 = _
    rw [fderiv_periodicPlaneForward_apply_basis_one_on_sheet]
    simp [pairToPlane]

/-- The squared intrinsic normal Gram of the literal sheet is the squared
Euclidean length of the derivative of its certified unit normal.  This is a
restriction-level calculation: the domain basis lives in the actual
derivative-defined normal subtype, so it cannot silently use the ambient
two-dimensional determinant. -/
theorem periodicPlaneForward_submersionNormalGram_sq_on_sheet (s : ℝ) :
    (P1RectangularNormalGram.normalGramFactor
      (submersionNormalRestriction periodicPlaneForward
        (pairToPlane (periodicSheetPoint s)))) ^ 2 =
      1 + Real.sin (Real.pi * s) ^ 2 := by
  let x := pairToPlane (periodicSheetPoint s)
  let A := (submersionNormalRestriction periodicPlaneForward x).toLinearMap
  let b := periodicSheetNormalBasis s
  have h := LinearMap.normDet_sq_eq_det_gram A b
  change A.normDet ^ 2 = _
  have hreal : A.normDet ^ 2 =
      (Matrix.gram ℝ (fun i => A (b i))).det := by
    exact_mod_cast h
  rw [hreal, Matrix.det_fin_one]
  rw [Matrix.gram_apply, periodicSheetNormalBasis_apply, real_inner_self_eq_norm_sq]
  change ‖fderiv ℝ periodicPlaneForward x
    (EuclideanSpace.basisFun (Fin 2) ℝ 1)‖ ^ 2 = _
  simpa [x] using norm_sq_fderiv_periodicPlaneForward_basis_one_on_sheet s

/-- The live sheet normal Gram is the positive square root of the actual
one-dimensional derivative Gram.  Positivity comes from the genuine normal
restriction, rather than from a displayed coordinate matrix. -/
theorem periodicPlaneForward_submersionNormalGram_on_sheet (s : ℝ) :
    P1RectangularNormalGram.normalGramFactor
      (submersionNormalRestriction periodicPlaneForward
        (pairToPlane (periodicSheetPoint s))) =
      Real.sqrt (1 + Real.sin (Real.pi * s) ^ 2) := by
  have hsq := periodicPlaneForward_submersionNormalGram_sq_on_sheet s
  have hpos := normalGramFactor_submersionNormalRestriction_pos periodicPlaneForward
    (pairToPlane (periodicSheetPoint s))
  have harg : 0 ≤ 1 + Real.sin (Real.pi * s) ^ 2 := by positivity
  have hsqrt : (Real.sqrt (1 + Real.sin (Real.pi * s) ^ 2)) ^ 2 =
      1 + Real.sin (Real.pi * s) ^ 2 := Real.sq_sqrt harg
  have hsqrtnonneg : 0 ≤ Real.sqrt (1 + Real.sin (Real.pi * s) ^ 2) :=
    Real.sqrt_nonneg _
  nlinarith

/-- Codomain rank selection is isometric, so the selected normal block has
the same literal rank-one Gram as the derivative-defined normal restriction. -/
theorem periodicPlaneForward_rankSelectedNormalGram_on_sheet (s : ℝ) :
    P1RectangularNormalGram.normalGramFactor
      (rankSelectedNormalRestriction periodicPlaneForward
        (pairToPlane (periodicSheetPoint s))) =
      Real.sqrt (1 + Real.sin (Real.pi * s) ^ 2) := by
  rw [normalGramFactor_rankSelectedNormalRestriction_eq]
  exact periodicPlaneForward_submersionNormalGram_on_sheet s

/-- The N2 skeleton denominator on the literal noncompact sheet is now
identified with its true rank-one Gram, with no proxy normal frame. -/
theorem periodicNSRSSkeleton_normalGram_on_sheet (s : ℝ) :
    periodicNSRSSkeleton.normalGram (pairToPlane (periodicSheetPoint s)) =
      Real.sqrt (1 + Real.sin (Real.pi * s) ^ 2) := by
  change P1RectangularNormalGram.normalGramFactor
    (rankSelectedNormalRestriction periodicPlaneForward
      (pairToPlane (periodicSheetPoint s))) = _
  exact periodicPlaneForward_rankSelectedNormalGram_on_sheet s

/-- The literal sheet denominator cannot degenerate.  This is the lower
normal-Gram bound used by a future sheet-side selector envelope. -/
theorem one_le_periodicNSRSSkeleton_normalGram_on_sheet (s : ℝ) :
    1 ≤ periodicNSRSSkeleton.normalGram (pairToPlane (periodicSheetPoint s)) := by
  rw [periodicNSRSSkeleton_normalGram_on_sheet]
  have harg : 0 ≤ 1 + Real.sin (Real.pi * s) ^ 2 := by positivity
  have hsqrt : (Real.sqrt (1 + Real.sin (Real.pi * s) ^ 2)) ^ 2 =
      1 + Real.sin (Real.pi * s) ^ 2 := Real.sq_sqrt harg
  have hsin : 0 ≤ Real.sin (Real.pi * s) ^ 2 := sq_nonneg _
  have hnonneg : 0 ≤ Real.sqrt (1 + Real.sin (Real.pi * s) ^ 2) := Real.sqrt_nonneg _
  nlinarith

/-- The literal sheet normal Gram also has a uniform upper bound.  The
bound is derived from the exact Gram and `|sin|≤1`, not by collapsing the
Euclidean transport to the raw product norm. -/
theorem periodicNSRSSkeleton_normalGram_on_sheet_le_sqrt_two (s : ℝ) :
    periodicNSRSSkeleton.normalGram (pairToPlane (periodicSheetPoint s)) ≤ Real.sqrt 2 := by
  rw [periodicNSRSSkeleton_normalGram_on_sheet]
  have harg : 0 ≤ 1 + Real.sin (Real.pi * s) ^ 2 := by positivity
  have hsqrt : (Real.sqrt (1 + Real.sin (Real.pi * s) ^ 2)) ^ 2 =
      1 + Real.sin (Real.pi * s) ^ 2 := Real.sq_sqrt harg
  have htwo : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsin : Real.sin (Real.pi * s) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (Real.sin (Real.pi * s)), Real.neg_one_le_sin (Real.pi * s),
      Real.sin_le_one (Real.pi * s)]
  have hleft : 0 ≤ Real.sqrt (1 + Real.sin (Real.pi * s) ^ 2) := Real.sqrt_nonneg _
  have hright : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  nlinarith

/-- Every vector used by an *actual* Borel pivot on the periodic sheet is a
unit vector in the derivative-defined normal line.  This is the bridge from
the selector's measurable frame to the literal lower singular estimate; it
does not choose, or presume periodicity of, the active pivot coordinate. -/
theorem pivotNormalFrame_mem_periodicSheet_normalSpace (s : ℝ) (I : Finset (Fin 2))
    (hx : pairToPlane (periodicSheetPoint s) ∈ normalPivotCell periodicPlaneForward I)
    (i : {j : Fin 2 // j ∈ I}) :
    pivotNormalFrame periodicPlaneForward I (pairToPlane (periodicSheetPoint s)) i ∈
      submersionNormalSpace periodicPlaneForward (pairToPlane (periodicSheetPoint s)) := by
  rw [← span_pivotNormalFrame_eq_submersionNormalSpace_on_cell periodicPlaneForward I
    (pairToPlane (periodicSheetPoint s)) hx]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- The image of every live Borel pivot-frame vector has norm at least one on
the periodic sheet.  Together with the proved one-element pivot cardinality,
this supplies the nondegenerate rank-one input for the remaining explicit
Cramer's-rule entry-mass calculation. -/
theorem one_le_norm_pivotDerivativeCoordinate_on_periodicSheet (s : ℝ)
    (I : Finset (Fin 2))
    (hx : pairToPlane (periodicSheetPoint s) ∈ normalPivotCell periodicPlaneForward I)
    (i : {j : Fin 2 // j ∈ I}) :
    1 ≤ ‖pivotDerivativeCoordinate periodicPlaneForward I i
      (pairToPlane (periodicSheetPoint s))‖ := by
  have hnormal := pivotNormalFrame_mem_periodicSheet_normalSpace s I hx i
  have hlower := norm_le_fderiv_periodicPlaneForward_on_normal_sheet s
    (pivotNormalFrame periodicPlaneForward I (pairToPlane (periodicSheetPoint s)) i) hnormal
  have hunit : ‖pivotNormalFrame periodicPlaneForward I
      (pairToPlane (periodicSheetPoint s)) i‖ = 1 :=
    (pivotNormalFrame_orthonormal_on_cell periodicPlaneForward I
      (pairToPlane (periodicSheetPoint s)) hx).norm_eq_one i
  rw [hunit] at hlower
  simpa [pivotDerivativeCoordinate] using hlower

end

end VPSP.P2NSRSPeriodicSheetDerivative

#print axioms VPSP.P2NSRSPeriodicSheetDerivative.fderiv_periodicPlaneForward_apply_basis_zero_on_sheet
#print axioms VPSP.P2NSRSPeriodicSheetDerivative.fderiv_periodicPlaneForward_apply_basis_one_on_sheet
#print axioms VPSP.P2NSRSPeriodicSheetDerivative.fderiv_periodicPlaneForward_ker_on_sheet
#print axioms VPSP.P2NSRSPeriodicSheetDerivative.periodicPlaneForward_normalSpace_on_sheet
#print axioms VPSP.P2NSRSPeriodicSheetDerivative.periodicPlaneForward_normalSpace_eq_vertical_on_sheet
#print axioms VPSP.P2NSRSPeriodicSheetDerivative.finrank_periodicPlaneForward_normalSpace_on_sheet
#print axioms VPSP.P2NSRSPeriodicSheetDerivative.periodicSheet_pivotCard_eq_one
#print axioms VPSP.P2NSRSPeriodicSheetDerivative.finrank_periodicPlaneForward_fderiv_range_on_sheet
#print axioms VPSP.P2NSRSPeriodicSheetDerivative.norm_le_fderiv_periodicPlaneForward_on_normal_sheet
#print axioms VPSP.P2NSRSPeriodicSheetDerivative.fderiv_periodicPlaneForward_range_eq_normal_image_on_sheet
#print axioms VPSP.P2NSRSPeriodicSheetDerivative.norm_sq_pairToPlane
#print axioms VPSP.P2NSRSPeriodicSheetDerivative.norm_sq_fderiv_periodicPlaneForward_basis_one_on_sheet
#print axioms VPSP.P2NSRSPeriodicSheetDerivative.one_le_norm_fderiv_periodicPlaneForward_basis_one_on_sheet
#print axioms VPSP.P2NSRSPeriodicSheetDerivative.norm_fderiv_periodicPlaneForward_basis_one_on_sheet_le_sqrt_two
#print axioms VPSP.P2NSRSPeriodicSheetDerivative.norm_periodicSheetNormalUnit
#print axioms VPSP.P2NSRSPeriodicSheetDerivative.top_le_span_periodicSheetNormalUnit
#print axioms VPSP.P2NSRSPeriodicSheetDerivative.periodicPlaneForward_fderiv_toMatrix_on_sheet
#print axioms VPSP.P2NSRSPeriodicSheetDerivative.periodicPlaneForward_submersionNormalGram_sq_on_sheet
#print axioms VPSP.P2NSRSPeriodicSheetDerivative.periodicPlaneForward_submersionNormalGram_on_sheet
#print axioms VPSP.P2NSRSPeriodicSheetDerivative.periodicPlaneForward_rankSelectedNormalGram_on_sheet
#print axioms VPSP.P2NSRSPeriodicSheetDerivative.periodicNSRSSkeleton_normalGram_on_sheet
#print axioms VPSP.P2NSRSPeriodicSheetDerivative.one_le_periodicNSRSSkeleton_normalGram_on_sheet
#print axioms VPSP.P2NSRSPeriodicSheetDerivative.periodicNSRSSkeleton_normalGram_on_sheet_le_sqrt_two
#print axioms VPSP.P2NSRSPeriodicSheetDerivative.pivotNormalFrame_mem_periodicSheet_normalSpace
#print axioms VPSP.P2NSRSPeriodicSheetDerivative.one_le_norm_pivotDerivativeCoordinate_on_periodicSheet
