import Research.NoiseSelectedRectification.P1FiniteDimensionalSubmersionNormal

/-!
# Orthogonally normalized local product charts for submersions

Mathlib's finite-dimensional implicit-function convenience API chooses an
arbitrary complemented-kernel projection.  That is sufficient for topology,
but it is the wrong coordinate object for a normal-bundle calculation: its
second coordinate need not be the orthogonal tangential coordinate determined
by the derivative.

This module constructs the underlying `ImplicitFunctionData` directly.  Its
second coordinate is the orthogonal projection onto `ker DF(x)`.  Thus the
local chart is still supplied by the strict IFT, but its tangent--normal split
is canonical and can be used in a later coarea/Jacobian argument.  The module
does not assert a nonlinear coarea formula or any global atlas conclusion.
-/

namespace VPSP.P1OrthogonalSubmersionProductChart

open Filter Topology
open VPSP.P1FiniteDimensionalSubmersionNormal

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The derivative-determined tangential coordinate: orthogonal projection
onto the actual derivative kernel. -/
def orthogonalKernelCoordinate (A : E →L[ℝ] F) : E →L[ℝ] A.toLinearMap.ker :=
  A.toLinearMap.ker.orthogonalProjectionOnto

omit [FiniteDimensional ℝ F] in
/-- The orthogonal tangential coordinate is onto its tangent space. -/
theorem orthogonalKernelCoordinate_range_eq_top (A : E →L[ℝ] F) :
    (orthogonalKernelCoordinate A).toLinearMap.range = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  intro u
  refine ⟨(u : E), ?_⟩
  change A.toLinearMap.ker.orthogonalProjectionOnto (u : E) = u
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u

omit [FiniteDimensional ℝ F] in
/-- The kernel of the tangential coordinate is the canonical normal space.
This is the exact tangent--normal orthogonal decomposition, not a chosen
complement. -/
theorem ker_orthogonalKernelCoordinate (A : E →L[ℝ] F) :
    (orthogonalKernelCoordinate A).toLinearMap.ker = canonicalNormalSpace A := by
  simp only [orthogonalKernelCoordinate, Submodule.ker_orthogonalProjectionOnto,
    canonicalNormalSpace]

omit [FiniteDimensional ℝ F] in
/-- The two derivative kernels are complementary in the orthogonal sense.
This supplies the IFT's actual complement hypothesis without an arbitrary
projection choice. -/
theorem isCompl_derivative_and_orthogonalKernelCoordinate (A : E →L[ℝ] F) :
    IsCompl A.toLinearMap.ker (orthogonalKernelCoordinate A).toLinearMap.ker := by
  rw [ker_orthogonalKernelCoordinate]
  exact A.toLinearMap.ker.isCompl_orthogonal

/-- The linearization of the derivative-determined product coordinate.  The
two components are kept separate because the first carries the normal Gram
factor and the second is the tangent identity. -/
def orthogonalSubmersionChartDerivative (A : E →L[ℝ] F) :
    E →L[ℝ] (F × A.toLinearMap.ker) :=
  A.prod (orthogonalKernelCoordinate A)

omit [FiniteDimensional ℝ F] in
/-- On an intrinsic normal vector, the tangent coordinate vanishes exactly.
Thus the normal block of the product derivative is the genuine derivative
restriction, not a coordinate-dependent proxy. -/
theorem orthogonalSubmersionChartDerivative_apply_normal
    (A : E →L[ℝ] F) (n : canonicalNormalSpace A) :
    orthogonalSubmersionChartDerivative A (n : E) =
      (canonicalNormalRestriction A n, 0) := by
  apply Prod.ext
  · rfl
  · change A.toLinearMap.ker.orthogonalProjectionOnto (n : E) = 0
    apply (Submodule.orthogonalProjectionOnto_eq_zero_iff).mpr
    exact n.property

omit [FiniteDimensional ℝ F] in
/-- On a tangent vector, the residual block vanishes and the tangent
coordinate is the identity.  Together with the normal lemma this is the
orthogonal block decomposition behind the rectangular Gram coefficient. -/
theorem orthogonalSubmersionChartDerivative_apply_tangent
    (A : E →L[ℝ] F) (k : A.toLinearMap.ker) :
    orthogonalSubmersionChartDerivative A (k : E) = (0, k) := by
  apply Prod.ext
  · exact k.property
  · change A.toLinearMap.ker.orthogonalProjectionOnto (k : E) = k
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self k

/-- Strict-IFT data whose right coordinate is orthogonal projection onto the
tangent kernel at `base`. -/
noncomputable def orthogonalSubmersionData
    (f : E → F) (base : E) (hf : HasStrictFDerivAt f (fderiv ℝ f base) base)
    (hsubmersion : (fderiv ℝ f base).toLinearMap.range = ⊤)
    :
    ImplicitFunctionData ℝ E F (fderiv ℝ f base).toLinearMap.ker where
  leftFun := f
  leftDeriv := fderiv ℝ f base
  rightFun := fun z => orthogonalKernelCoordinate (fderiv ℝ f base) (z - base)
  rightDeriv := orthogonalKernelCoordinate (fderiv ℝ f base)
  pt := base
  hasStrictFDerivAt_leftFun := hf
  hasStrictFDerivAt_rightFun :=
    (orthogonalKernelCoordinate (fderiv ℝ f base)).hasStrictFDerivAt.comp base
      ((hasStrictFDerivAt_id base).sub_const base)
  range_leftDeriv := hsubmersion
  range_rightDeriv := orthogonalKernelCoordinate_range_eq_top (fderiv ℝ f base)
  isCompl_ker := isCompl_derivative_and_orthogonalKernelCoordinate (fderiv ℝ f base)

/-- The canonical local product chart at a submersion point.  Its first
coordinate is the original residual and its second coordinate is the
orthogonal tangent coordinate. -/
noncomputable def orthogonalSubmersionLocalProductChart
    (f : E → F) (hf : ContDiff ℝ 1 f) (base : E)
    (hsubmersion : (fderiv ℝ f base).toLinearMap.range = ⊤) :
    OpenPartialHomeomorph E (F × (fderiv ℝ f base).toLinearMap.ker) :=
  (orthogonalSubmersionData f base
    (hf.hasStrictFDerivAt one_ne_zero)
    hsubmersion).toOpenPartialHomeomorph

omit [FiniteDimensional ℝ F] in
/-- The true derivative of the canonical product-coordinate map is the
block map made of `DF(base)` and orthogonal tangent projection. -/
theorem hasStrictFDerivAt_orthogonalSubmersionProductCoordinate
    (f : E → F) (hf : ContDiff ℝ 1 f) (base : E) :
    HasStrictFDerivAt
      (fun z => (f z, orthogonalKernelCoordinate (fderiv ℝ f base) (z - base)))
      (orthogonalSubmersionChartDerivative (fderiv ℝ f base)) base := by
  exact (hf.hasStrictFDerivAt one_ne_zero).prodMk
    ((orthogonalKernelCoordinate (fderiv ℝ f base)).hasStrictFDerivAt.comp base
      ((hasStrictFDerivAt_id base).sub_const base))

/-- The normal chart contains its selected base point. -/
theorem mem_orthogonalSubmersionLocalProductChart_source
    (f : E → F) (hf : ContDiff ℝ 1 f) (base : E)
    (hsubmersion : (fderiv ℝ f base).toLinearMap.range = ⊤) :
    base ∈ (orthogonalSubmersionLocalProductChart f hf base hsubmersion).source := by
  unfold orthogonalSubmersionLocalProductChart
  exact (orthogonalSubmersionData f base
    (hf.hasStrictFDerivAt one_ne_zero) hsubmersion).pt_mem_toOpenPartialHomeomorph_source

/-- The first coordinate is the original nonlinear map, exactly. -/
theorem orthogonalSubmersionLocalProductChart_fst
    (f : E → F) (hf : ContDiff ℝ 1 f) (base z : E)
    (hsubmersion : (fderiv ℝ f base).toLinearMap.range = ⊤) :
    (orthogonalSubmersionLocalProductChart f hf base hsubmersion z).fst = f z := by
  rfl

/-- The second coordinate is the derivative-determined orthogonal tangent
projection of `z - base`; it is not a merely existential kernel coordinate. -/
theorem orthogonalSubmersionLocalProductChart_snd
    (f : E → F) (hf : ContDiff ℝ 1 f) (base z : E)
    (hsubmersion : (fderiv ℝ f base).toLinearMap.range = ⊤) :
    (orthogonalSubmersionLocalProductChart f hf base hsubmersion z).snd =
      orthogonalKernelCoordinate (fderiv ℝ f base) (z - base) := by
  rfl

/-- On its actual local source, the canonical chart recognizes the original
nonlinear fibre. -/
theorem mem_orthogonalSubmersionLocalProductChart_originalFibre_iff
    (f : E → F) (hf : ContDiff ℝ 1 f) (base z : E)
    (hsubmersion : (fderiv ℝ f base).toLinearMap.range = ⊤)
    (_hz : z ∈ (orthogonalSubmersionLocalProductChart f hf base hsubmersion).source) :
    f z = f base ↔ orthogonalSubmersionLocalProductChart f hf base hsubmersion z ∈
      ({f base} ×ˢ Set.univ) := by
  simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
  rw [orthogonalSubmersionLocalProductChart_fst]

end

end VPSP.P1OrthogonalSubmersionProductChart

#print axioms VPSP.P1OrthogonalSubmersionProductChart.orthogonalKernelCoordinate_range_eq_top
#print axioms VPSP.P1OrthogonalSubmersionProductChart.ker_orthogonalKernelCoordinate
#print axioms VPSP.P1OrthogonalSubmersionProductChart.isCompl_derivative_and_orthogonalKernelCoordinate
#print axioms VPSP.P1OrthogonalSubmersionProductChart.orthogonalSubmersionChartDerivative_apply_normal
#print axioms VPSP.P1OrthogonalSubmersionProductChart.orthogonalSubmersionChartDerivative_apply_tangent
#print axioms VPSP.P1OrthogonalSubmersionProductChart.hasStrictFDerivAt_orthogonalSubmersionProductCoordinate
#print axioms VPSP.P1OrthogonalSubmersionProductChart.mem_orthogonalSubmersionLocalProductChart_source
#print axioms VPSP.P1OrthogonalSubmersionProductChart.orthogonalSubmersionLocalProductChart_fst
#print axioms VPSP.P1OrthogonalSubmersionProductChart.orthogonalSubmersionLocalProductChart_snd
#print axioms VPSP.P1OrthogonalSubmersionProductChart.mem_orthogonalSubmersionLocalProductChart_originalFibre_iff
