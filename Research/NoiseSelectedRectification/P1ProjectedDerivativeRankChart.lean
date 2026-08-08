import Research.NoiseSelectedRectification.P1FiniteDimensionalSubmersionNormal

/-!
# Rank-selected local charts from a possibly rank-deficient nonlinear residual

At a point where `DF x : E → F` has rank `r < dim F`, the ordinary
submersion theorem cannot be applied to `f : E → F`: its range is not all of
`F`.  This file makes the safe replacement explicit.  It projects the
residual to the *actual range of `DF x`*, proves that the projected derivative
is surjective, and obtains an implicit local product chart for that projected
map.

The construction is coordinate-free, so it is a local analogue of choosing a
nonzero rank-`r` minor without silently choosing a basis or assuming full
output rank.  It does **not** identify the fibres of the projected residual
with the fibres of the original `f`; a nonlinear constant-rank/fibre theorem
requires an additional hypothesis and remains outside this module.
-/

namespace VPSP.P1ProjectedDerivativeRankChart

open Filter Topology
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1RectangularNormalGram

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The canonical rank-selector at a derivative `A`: orthogonal projection
onto the actual image of `A`, with that image as codomain. -/
def derivativeRangeProjection (A : E →L[ℝ] F) : F →L[ℝ] A.toLinearMap.range :=
  A.toLinearMap.range.orthogonalProjectionOnto

omit [FiniteDimensional ℝ F] in
/-- On the actual image of `A`, the range projection is literally the
corresponding subtype element.  This identity is the metric reason that
rank selection does not alter the nonzero normal singular scales. -/
theorem derivativeRangeProjection_apply_eq_rangeElement (A : E →L[ℝ] F) (v : E) :
    derivativeRangeProjection A (A v) =
      ⟨A v, LinearMap.mem_range_self A.toLinearMap v⟩ := by
  let av : A.toLinearMap.range := ⟨A v, LinearMap.mem_range_self A.toLinearMap v⟩
  change A.toLinearMap.range.orthogonalProjectionOnto (av : F) = av
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self av

omit [FiniteDimensional ℝ F] in
/-- The range projection is the identity on every point of the frozen
derivative range, not merely on vectors displayed as `A v`. -/
theorem derivativeRangeProjection_apply_eq_rangeElement_of_mem
    (A : E →L[ℝ] F) (w : F) (hw : w ∈ A.toLinearMap.range) :
    derivativeRangeProjection A w = ⟨w, hw⟩ := by
  change A.toLinearMap.range.orthogonalProjectionOnto
    (↑(⟨w, hw⟩ : A.toLinearMap.range)) = ⟨w, hw⟩
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨w, hw⟩

omit [FiniteDimensional ℝ F] in
/-- The projected derivative has exactly the same norm on every input as the
original derivative.  In particular, after restricting to the common normal
space, its positive singular values and hence its rectangular Gram factor are
unchanged; no full-output-rank determinant is introduced. -/
theorem norm_derivativeRangeProjection_comp_apply (A : E →L[ℝ] F) (v : E) :
    ‖((derivativeRangeProjection A).comp A) v‖ = ‖A v‖ := by
  rw [ContinuousLinearMap.comp_apply, derivativeRangeProjection_apply_eq_rangeElement]
  rfl

omit [FiniteDimensional ℝ F] in
/-- The range-selected derivative is the canonical codomain restriction of
`A`, not merely a norm-preserving map on individual vectors. -/
theorem derivativeRangeProjection_comp_eq_codRestrict (A : E →L[ℝ] F) :
    ((derivativeRangeProjection A).comp A).toLinearMap =
      A.toLinearMap.codRestrict A.toLinearMap.range
        (fun v => LinearMap.mem_range_self A.toLinearMap v) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change (derivativeRangeProjection A (A v) : F) = A v
  rw [derivativeRangeProjection_apply_eq_rangeElement]

omit [FiniteDimensional ℝ F] in
/-- The rank-selected derivative has exactly the original rectangular normal
Gram factor.  This is the determinant-level strengthening of pointwise norm
preservation needed by a rank-`r` coarea coefficient. -/
theorem normalGramFactor_derivativeRangeProjection_comp_eq (A : E →L[ℝ] F) :
    normalGramFactor ((derivativeRangeProjection A).comp A) = normalGramFactor A := by
  unfold normalGramFactor
  rw [derivativeRangeProjection_comp_eq_codRestrict]
  exact LinearMap.normDet_codRestrict
    (fun v => LinearMap.mem_range_self A.toLinearMap v)

omit [FiniteDimensional ℝ F] in
/-- Projecting `A` to its actual image is surjective.  This is the
coordinate-free replacement for selecting an invertible output minor. -/
theorem derivativeRangeProjection_comp_range_eq_top (A : E →L[ℝ] F) :
    ((derivativeRangeProjection A).comp A).toLinearMap.range = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  intro y
  rcases y.property with ⟨v, hv⟩
  refine ⟨v, ?_⟩
  apply Subtype.ext
  change (derivativeRangeProjection A (A v) : F) = y.1
  rw [derivativeRangeProjection_apply_eq_rangeElement]
  exact hv

omit [FiniteDimensional ℝ F] in
/-- The projection-to-range operation changes neither tangent kernel nor
intrinsic normal space at the linear level. -/
theorem ker_derivativeRangeProjection_comp_eq (A : E →L[ℝ] F) :
    ((derivativeRangeProjection A).comp A).toLinearMap.ker = A.toLinearMap.ker := by
  ext v
  constructor
  · intro hv
    change derivativeRangeProjection A (A v) = 0 at hv
    have hav_zero : (⟨A v, LinearMap.mem_range_self A.toLinearMap v⟩ :
        A.toLinearMap.range) = 0 := by
      rw [← derivativeRangeProjection_apply_eq_rangeElement]
      exact hv
    change A.toLinearMap v = 0
    exact congrArg Subtype.val hav_zero
  · intro hv
    change derivativeRangeProjection A (A v) = 0
    change A.toLinearMap v = 0 at hv
    have hAv : A v = 0 := hv
    rw [hAv]
    exact map_zero _

omit [FiniteDimensional ℝ F] in
/-- Consequently, the intrinsic normal subspace is unchanged by the
rank-selector.  This preserves the normal space on which the rectangular
`sqrt(det(A^* A))` factor is defined. -/
theorem canonicalNormalSpace_derivativeRangeProjection_comp_eq (A : E →L[ℝ] F) :
    canonicalNormalSpace ((derivativeRangeProjection A).comp A) = canonicalNormalSpace A := by
  unfold canonicalNormalSpace
  rw [ker_derivativeRangeProjection_comp_eq]

/-- Freeze the range selector at `x` and apply it to the nonlinear residual.
The target dimension is the actual derivative rank at `x`, not the ambient
output dimension. -/
def derivativeRangeResidual (f : E → F) (x : E) : E → (fderiv ℝ f x).toLinearMap.range :=
  fun y => derivativeRangeProjection (fderiv ℝ f x) (f y)

omit [FiniteDimensional ℝ F] in
/-- A `C¹` residual remains `C¹` after its derivative-range projection. -/
theorem contDiff_derivativeRangeResidual
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    ContDiff ℝ 1 (derivativeRangeResidual f x) := by
  exact ContDiff.continuousLinearMap_comp (derivativeRangeProjection (fderiv ℝ f x)) hf

omit [FiniteDimensional ℝ F] in
/-- The derivative of the projected residual is the range projection composed
with the true derivative. -/
theorem fderiv_derivativeRangeResidual
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    fderiv ℝ (derivativeRangeResidual f x) x =
      (derivativeRangeProjection (fderiv ℝ f x)).comp (fderiv ℝ f x) := by
  change fderiv ℝ (fun y => derivativeRangeProjection (fderiv ℝ f x) (f y)) x = _
  have hresidual := ((hf.differentiable one_ne_zero) x).hasFDerivAt
  have hprojection : HasFDerivAt (derivativeRangeProjection (fderiv ℝ f x))
      (derivativeRangeProjection (fderiv ℝ f x)) (f x) :=
    (derivativeRangeProjection (fderiv ℝ f x)).hasFDerivAt
  exact (hprojection.comp x hresidual).fderiv

omit [FiniteDimensional ℝ F] in
/-- No full output-rank assumption is needed: the derivative-range residual
is a genuine submersion at its selected point. -/
theorem derivativeRangeResidual_submersion
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.range = ⊤ := by
  rw [fderiv_derivativeRangeResidual f hf x]
  exact derivativeRangeProjection_comp_range_eq_top (fderiv ℝ f x)

omit [FiniteDimensional ℝ F] in
/-- The projected nonlinear residual has precisely the original derivative
tangent kernel at its base point. -/
theorem ker_fderiv_derivativeRangeResidual_eq
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker =
      (fderiv ℝ f x).toLinearMap.ker := by
  rw [fderiv_derivativeRangeResidual f hf x]
  exact ker_derivativeRangeProjection_comp_eq (fderiv ℝ f x)

omit [FiniteDimensional ℝ F] in
/-- The rank-selected local chart therefore uses exactly the original
intrinsic normal space at the selected point. -/
theorem submersionNormalSpace_derivativeRangeResidual_eq
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    submersionNormalSpace (derivativeRangeResidual f x) x = submersionNormalSpace f x := by
  unfold submersionNormalSpace
  rw [fderiv_derivativeRangeResidual f hf x]
  exact canonicalNormalSpace_derivativeRangeProjection_comp_eq (fderiv ℝ f x)

/-- The local implicit chart for the rank-selected residual.  It is available
at every point, including where the original map has rank strictly smaller
than its output dimension. -/
noncomputable def derivativeRangeLocalProductChart
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    OpenPartialHomeomorph E
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).ker) :=
  submersionLocalProductChart (derivativeRangeResidual f x)
    (contDiff_derivativeRangeResidual f hf x) x
    (derivativeRangeResidual_submersion f hf x)

omit [FiniteDimensional ℝ F] in
/-- The first coordinate in the rank-selected chart is exactly the original
nonlinear residual after projection to `range (DF x)`. -/
theorem derivativeRangeLocalProductChart_fst
    (f : E → F) (hf : ContDiff ℝ 1 f) (x y : E) :
    (derivativeRangeLocalProductChart f hf x y).fst =
      derivativeRangeProjection (fderiv ℝ f x) (f y) := by
  exact submersionLocalProductChart_fst (derivativeRangeResidual f x)
    (contDiff_derivativeRangeResidual f hf x) x y
    (derivativeRangeResidual_submersion f hf x)

omit [FiniteDimensional ℝ F] in
/-- A frozen range projection preserves equality with the original nonlinear
fibre whenever both values genuinely lie in that range.  This is the exact
additional hypothesis missing from the naive rank-deficient argument; without
it, the projected residual can have a strictly larger fibre. -/
theorem derivativeRangeResidual_eq_iff_originalFibre_of_mem_range
    (f : E → F) (x y : E)
    (hfx : f x ∈ (fderiv ℝ f x).toLinearMap.range)
    (hfy : f y ∈ (fderiv ℝ f x).toLinearMap.range) :
    derivativeRangeResidual f x y = derivativeRangeResidual f x x ↔ f y = f x := by
  constructor
  · intro h
    unfold derivativeRangeResidual at h
    rw [derivativeRangeProjection_apply_eq_rangeElement_of_mem (fderiv ℝ f x) (f y) hfy,
      derivativeRangeProjection_apply_eq_rangeElement_of_mem (fderiv ℝ f x) (f x) hfx] at h
    exact congrArg Subtype.val h
  · intro h
    simp [derivativeRangeResidual, h]

omit [FiniteDimensional ℝ F] in
/-- Under the same actual range-membership condition, the rank-selected IFT
chart is a genuine local chart of the original fibre.  The theorem is local
only through its stated source membership and does not falsely claim that an
arbitrary rank-deficient residual has this property. -/
theorem mem_derivativeRangeLocalProductChart_originalFibre_iff_of_mem_range
    (f : E → F) (hf : ContDiff ℝ 1 f) (x y : E)
    (_hy : y ∈ (derivativeRangeLocalProductChart f hf x).source)
    (hfx : f x ∈ (fderiv ℝ f x).toLinearMap.range)
    (hfy : f y ∈ (fderiv ℝ f x).toLinearMap.range) :
    f y = f x ↔ derivativeRangeLocalProductChart f hf x y ∈
      ({derivativeRangeResidual f x x} ×ˢ Set.univ) := by
  simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
  rw [derivativeRangeLocalProductChart_fst f hf x y]
  change f y = f x ↔ derivativeRangeResidual f x y = derivativeRangeResidual f x x
  exact (derivativeRangeResidual_eq_iff_originalFibre_of_mem_range f x y hfx hfy).symm

omit [FiniteDimensional ℝ F] in
/-- The selected rank chart contains its base point. -/
theorem mem_derivativeRangeLocalProductChart_source
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    x ∈ (derivativeRangeLocalProductChart f hf x).source := by
  exact mem_submersionLocalProductChart_source (derivativeRangeResidual f x)
    (contDiff_derivativeRangeResidual f hf x) x
    (derivativeRangeResidual_submersion f hf x)

end

end VPSP.P1ProjectedDerivativeRankChart

#print axioms VPSP.P1ProjectedDerivativeRankChart.derivativeRangeProjection_comp_range_eq_top
#print axioms VPSP.P1ProjectedDerivativeRankChart.derivativeRangeProjection_apply_eq_rangeElement
#print axioms VPSP.P1ProjectedDerivativeRankChart.derivativeRangeProjection_apply_eq_rangeElement_of_mem
#print axioms VPSP.P1ProjectedDerivativeRankChart.norm_derivativeRangeProjection_comp_apply
#print axioms VPSP.P1ProjectedDerivativeRankChart.derivativeRangeProjection_comp_eq_codRestrict
#print axioms VPSP.P1ProjectedDerivativeRankChart.normalGramFactor_derivativeRangeProjection_comp_eq
#print axioms VPSP.P1ProjectedDerivativeRankChart.ker_derivativeRangeProjection_comp_eq
#print axioms VPSP.P1ProjectedDerivativeRankChart.canonicalNormalSpace_derivativeRangeProjection_comp_eq
#print axioms VPSP.P1ProjectedDerivativeRankChart.contDiff_derivativeRangeResidual
#print axioms VPSP.P1ProjectedDerivativeRankChart.fderiv_derivativeRangeResidual
#print axioms VPSP.P1ProjectedDerivativeRankChart.derivativeRangeResidual_submersion
#print axioms VPSP.P1ProjectedDerivativeRankChart.ker_fderiv_derivativeRangeResidual_eq
#print axioms VPSP.P1ProjectedDerivativeRankChart.submersionNormalSpace_derivativeRangeResidual_eq
#print axioms VPSP.P1ProjectedDerivativeRankChart.derivativeRangeLocalProductChart_fst
#print axioms VPSP.P1ProjectedDerivativeRankChart.derivativeRangeResidual_eq_iff_originalFibre_of_mem_range
#print axioms VPSP.P1ProjectedDerivativeRankChart.mem_derivativeRangeLocalProductChart_originalFibre_iff_of_mem_range
