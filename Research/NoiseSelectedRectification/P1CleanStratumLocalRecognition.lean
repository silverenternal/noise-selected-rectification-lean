import Research.NoiseSelectedRectification.P1CleanStratumLocalGeometry

/-!
# Local recognition and normal equivalence on a rank-selected clean fibre

This file closes two *local and checkable* gaps which do not require a
nonlinear coarea theorem.

* The true normal restriction of a possibly rank-deficient residual, after
  its codomain is restricted to `range (DF x)`, is a linear equivalence.  This
  makes the normal-coordinate Jacobian an actual square normal Jacobian, not
  just a pointwise injective rectangular map.
* A frozen affine-output closure gives a direct sufficient condition for the
  rank-selected product chart to recognize the original fibre on one whole
  neighbourhood.  The condition is deliberately explicit and is **not**
  inferred from the rank of `DF x`.

The general implication from an embedded clean fibre to this compatibility
condition and the smooth normal-tube/coarea steps remain external.  Nothing
here asserts a nonlinear Hausdorff coarea or posterior disintegration.
-/

namespace VPSP.P1CleanStratumLocalRecognition

open Filter Topology Set
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1ProjectedFibreCompatibility
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P1RectangularNormalGram

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- Restricting the true normal derivative to its actual output range keeps it
injective.  This proof uses the true derivative values, rather than an
equal-dimension basis surrogate. -/
theorem rankSelectedNormalRestriction_injective
    (f : E → F) (x : E) :
    Function.Injective (rankSelectedNormalRestriction f x) := by
  intro u v huv
  have hvalue : (submersionNormalRestriction f x) u =
      (submersionNormalRestriction f x) v := by
    have hval := congrArg Subtype.val huv
    change (derivativeRangeProjection (fderiv ℝ f x) ((fderiv ℝ f x) (u : E)) : F) =
      derivativeRangeProjection (fderiv ℝ f x) ((fderiv ℝ f x) (v : E)) at hval
    rw [derivativeRangeProjection_apply_eq_rangeElement,
      derivativeRangeProjection_apply_eq_rangeElement] at hval
    exact hval
  exact canonicalNormalRestriction_injective (fderiv ℝ f x) hvalue

omit [FiniteDimensional ℝ F] in
/-- The rank-selected normal restriction maps onto the frozen actual
derivative range.  The proof orthogonally splits a preimage into a kernel and
normal part, so it does not assume a preselected frame. -/
theorem rankSelectedNormalRestriction_range_eq_top
    (f : E → F) (x : E) :
    (rankSelectedNormalRestriction f x).toLinearMap.range = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  intro w
  rcases w.property with ⟨v, hv⟩
  obtain ⟨k, hk, n, hn, hvdecomp⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (K := (fderiv ℝ f x).toLinearMap.ker) v
  refine ⟨⟨n, ?_⟩, ?_⟩
  · exact hn
  · apply Subtype.ext
    change (derivativeRangeProjection (fderiv ℝ f x) ((fderiv ℝ f x) n) : F) = w.1
    rw [derivativeRangeProjection_apply_eq_rangeElement]
    change (fderiv ℝ f x) n = w.1
    rw [← hv, hvdecomp, map_add]
    change (fderiv ℝ f x) n = (fderiv ℝ f x) k + (fderiv ℝ f x) n
    have hk0 : (fderiv ℝ f x) k = 0 := hk
    rw [hk0, zero_add]

/-- The normal coordinate map at a rank-selected clean point is a genuine
continuous linear equivalence from the intrinsic normal space to the actual
derivative range. -/
noncomputable def rankSelectedNormalRestrictionEquiv
    (f : E → F) (x : E) :
    submersionNormalSpace f x ≃L[ℝ] (fderiv ℝ f x).toLinearMap.range :=
  ContinuousLinearEquiv.ofBijective (rankSelectedNormalRestriction f x)
    (LinearMap.ker_eq_bot_of_injective (rankSelectedNormalRestriction_injective f x))
    (rankSelectedNormalRestriction_range_eq_top f x)

omit [FiniteDimensional ℝ F] in
/-- The equivalence has exactly the true range-selected normal derivative as
its linear part. -/
theorem coe_rankSelectedNormalRestrictionEquiv
    (f : E → F) (x : E) :
    (rankSelectedNormalRestrictionEquiv f x).toContinuousLinearMap =
      rankSelectedNormalRestriction f x := by
  rfl

omit [FiniteDimensional ℝ F] in
/-- The linear normal-coordinate volume factor of the equivalence is the
same intrinsic rectangular Gram factor of the original derivative. -/
theorem normalGramFactor_rankSelectedNormalRestrictionEquiv_eq
    (f : E → F) (x : E) :
    normalGramFactor (rankSelectedNormalRestrictionEquiv f x).toContinuousLinearMap =
      normalGramFactor (submersionNormalRestriction f x) := by
  rw [coe_rankSelectedNormalRestrictionEquiv]
  exact normalGramFactor_rankSelectedNormalRestriction_eq f x

/-- The derivative of the full rank-selected orthogonal product coordinate is
itself a continuous linear equivalence.  Its inverse is constructed from the
literal normal inverse and the actual tangent kernel, so this does not use an
arbitrary complement or a dimension-only ambient equivalence. -/
noncomputable def rankSelectedOrthogonalProductDerivativeEquiv
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    E ≃L[ℝ] ((fderiv ℝ f x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :=
  ContinuousLinearEquiv.ofBijective (rankSelectedOrthogonalProductDerivative f hf x)
    (by
      apply LinearMap.ker_eq_bot_of_injective
      intro a b hab
      apply sub_eq_zero.mp
      have hzero : rankSelectedOrthogonalProductDerivative f hf x (a - b) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr hab
      have hkernel : a - b ∈ (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker := by
        change fderiv ℝ (derivativeRangeResidual f x) x (a - b) = 0
        exact congrArg Prod.fst hzero
      have hprojection :
          (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker.orthogonalProjectionOnto
            (a - b) = 0 := by
        exact congrArg Prod.snd hzero
      have hsubtype : (⟨a - b, hkernel⟩ :
          (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) = 0 := by
        rw [← Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
          (⟨a - b, hkernel⟩ :
            (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)]
        exact hprojection
      exact congrArg Subtype.val hsubtype)
    (by
      apply LinearMap.range_eq_top.mpr
      intro w
      let n : submersionNormalSpace f x :=
        (rankSelectedNormalRestrictionEquiv f x).symm w.1
      refine ⟨(n : E) + (w.2 : E), ?_⟩
      rw [map_add]
      change rankSelectedOrthogonalProductDerivative f hf x (n : E) +
          rankSelectedOrthogonalProductDerivative f hf x (w.2 : E) = w
      rw [rankSelectedOrthogonalProductDerivative_apply_originalNormal f hf x n]
      have hk : rankSelectedOrthogonalProductDerivative f hf x (w.2 : E) = (0, w.2) := by
        exact orthogonalSubmersionChartDerivative_apply_tangent
          (fderiv ℝ (derivativeRangeResidual f x) x) w.2
      rw [hk]
      have hn : rankSelectedNormalRestriction f x n = w.1 := by
        rw [← coe_rankSelectedNormalRestrictionEquiv]
        exact (rankSelectedNormalRestrictionEquiv f x).apply_symm_apply w.1
      simp only [Prod.mk_add_mk, zero_add, add_zero, hn])

omit [FiniteDimensional ℝ F] in
/-- The equivalence above has exactly the actual product-coordinate derivative
as its continuous linear map. -/
theorem coe_rankSelectedOrthogonalProductDerivativeEquiv
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    (rankSelectedOrthogonalProductDerivativeEquiv f hf x).toContinuousLinearMap =
      rankSelectedOrthogonalProductDerivative f hf x := by
  rfl

omit [FiniteDimensional ℝ F] in
/-- The actual nonlinear rank-selected product coordinate has the preceding
literal linear equivalence as strict derivative at the clean base point. -/
theorem hasStrictFDerivAt_rankSelectedOrthogonalProductCoordinate_with_equiv
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    HasStrictFDerivAt
      (fun z => (derivativeRangeResidual f x z,
        orthogonalKernelCoordinate (fderiv ℝ (derivativeRangeResidual f x) x) (z - x)))
      (rankSelectedOrthogonalProductDerivativeEquiv f hf x).toContinuousLinearMap x := by
  rw [coe_rankSelectedOrthogonalProductDerivativeEquiv]
  exact hasStrictFDerivAt_rankSelectedOrthogonalProductCoordinate f hf x

/-- A directly checkable special case of rank-deficient clean-fibre
compatibility.  On `u`, all residual *differences* lie in the frozen image of
`DF(x)`.  This is affine-output closure, not the false claim that arbitrary
nonlinear residuals have this property. -/
def FrozenRangeResidualClosureOn (f : E → F) (x : E) (u : Set E) : Prop :=
  ∀ ⦃z : E⦄, z ∈ u → f z - f x ∈ (fderiv ℝ f x).toLinearMap.range

/-- Neighbourhood form of affine-output closure.  It is a real local
hypothesis on the nonlinear residual and can be checked directly in special
structured models; it is not inferred from pointwise rank alone. -/
def HasLocalFrozenRangeResidualClosure (f : E → F) (x : E) : Prop :=
  ∃ u : Set E, u ∈ 𝓝 x ∧ FrozenRangeResidualClosureOn f x u

/-! A local affine factorization of the nonlinear residual through the
frozen derivative range.  Unlike a mere rank assertion, this presents an
actual range-valued residual field that can be supplied by structured models.
-/
def AffineFrozenRangeFactorizationOn (f : E → F) (x : E) (u : Set E) : Prop :=
  ∃ residual : E → (fderiv ℝ f x).toLinearMap.range,
    ∀ ⦃z : E⦄, z ∈ u → f z = f x + residual z

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- An explicit affine frozen-range factorization discharges the residual
closure condition.  The proof records the translation by `f x`, which is
essential: requiring the values themselves to belong to `range (DF x)` is
not translation invariant and is unnecessarily strong. -/
theorem frozenRangeResidualClosureOn_of_affineFrozenRangeFactorization
    (f : E → F) (x : E) (u : Set E)
    (hfactor : AffineFrozenRangeFactorizationOn f x u) :
    FrozenRangeResidualClosureOn f x u := by
  rcases hfactor with ⟨residual, hresidual⟩
  intro z hz
  have hz_factor := hresidual hz
  have hdiff : f z - f x = (residual z : F) := by
    rw [hz_factor, add_sub_cancel_left]
  rw [hdiff]
  exact (residual z).property

omit [FiniteDimensional ℝ F] in
/-- Frozen affine-output closure makes the derivative-range projection
faithful on the local residual differences.  Hence the projected IFT fibre is
literally the original fibre on the stated domain. -/
theorem projectedFibreCompatibilityOn_of_frozenRangeResidualClosure
    (f : E → F) (x : E) (u : Set E)
    (hclosure : FrozenRangeResidualClosureOn f x u) :
    ProjectedFibreCompatibilityOn f x u := by
  intro z hz hprojected
  have hd_mem : f z - f x ∈ (fderiv ℝ f x).toLinearMap.range := hclosure hz
  have hzero : derivativeRangeProjection (fderiv ℝ f x) (f z - f x) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hprojected
  have hd_subtype : (⟨f z - f x, hd_mem⟩ : (fderiv ℝ f x).toLinearMap.range) = 0 := by
    rw [← derivativeRangeProjection_apply_eq_rangeElement_of_mem
      (fderiv ℝ f x) (f z - f x) hd_mem]
    exact hzero
  change f z = f x
  exact sub_eq_zero.mp (congrArg Subtype.val hd_subtype)

omit [FiniteDimensional ℝ F] in
/-- The affine-output closure condition gives local equality of the original
and frozen projected fibres without any unformalized constant-rank argument. -/
theorem inter_originalFibre_eq_inter_projectedFibre_of_frozenRangeResidualClosure
    (f : E → F) (x : E) (u : Set E)
    (hclosure : FrozenRangeResidualClosureOn f x u) :
    u ∩ originalFibre f x = u ∩ projectedFibre f x := by
  exact inter_originalFibre_eq_inter_projectedFibre_of_compatibility f x u
    (projectedFibreCompatibilityOn_of_frozenRangeResidualClosure f x u hclosure)

omit [FiniteDimensional ℝ F] in
/-- A neighbourhood-local projected-fibre certificate is enough to shrink the
actual rank-selected IFT source to a genuine original-fibre chart.  The
statement is stronger than a pointwise membership iff: one set `u` is a
neighbourhood of `x`, lies inside the chart source, and works for every point
of `u`. -/
theorem exists_local_rankSelectedOriginalFibreRecognition
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (hcompat : HasLocalProjectedFibreCompatibility f x) :
    ∃ u : Set E, u ∈ 𝓝 x ∧
      u ⊆ (rankSelectedOrthogonalProductChart f hf x).source ∧
      ∀ ⦃z : E⦄, z ∈ u →
        (z ∈ originalFibre f x ↔
          rankSelectedOrthogonalProductChart f hf x z ∈
            ({derivativeRangeProjection (fderiv ℝ f x) (f x)} ×ˢ Set.univ)) := by
  rcases hcompat with ⟨v, hv_nhds, hv_compat⟩
  refine ⟨v ∩ (rankSelectedOrthogonalProductChart f hf x).source, ?_,
    Set.inter_subset_right, ?_⟩
  · exact inter_mem hv_nhds
      ((rankSelectedOrthogonalProductChart f hf x).open_source.mem_nhds
        (mem_rankSelectedOrthogonalProductChart_source f hf x))
  · intro z hz
    exact mem_rankSelectedOrthogonalProductChart_originalFibre_iff_of_compatibility
      f hf x z v hz.2 hz.1 hv_compat

omit [FiniteDimensional ℝ F] in
/-- A local frozen-range residual closure gives one actual IFT neighbourhood
that recognizes the original fibre throughout its source. -/
theorem exists_local_rankSelectedOriginalFibreRecognition_of_frozenRangeResidualClosure
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (hclosure : HasLocalFrozenRangeResidualClosure f x) :
    ∃ u : Set E, u ∈ 𝓝 x ∧
      u ⊆ (rankSelectedOrthogonalProductChart f hf x).source ∧
      ∀ ⦃z : E⦄, z ∈ u →
        (z ∈ originalFibre f x ↔
          rankSelectedOrthogonalProductChart f hf x z ∈
            ({derivativeRangeProjection (fderiv ℝ f x) (f x)} ×ˢ Set.univ)) := by
  rcases hclosure with ⟨v, hv_nhds, hv_closure⟩
  exact exists_local_rankSelectedOriginalFibreRecognition f hf x
    ⟨v, hv_nhds,
      projectedFibreCompatibilityOn_of_frozenRangeResidualClosure f x v hv_closure⟩

end

end VPSP.P1CleanStratumLocalRecognition

#print axioms VPSP.P1CleanStratumLocalRecognition.rankSelectedNormalRestriction_injective
#print axioms VPSP.P1CleanStratumLocalRecognition.rankSelectedNormalRestriction_range_eq_top
#print axioms VPSP.P1CleanStratumLocalRecognition.rankSelectedNormalRestrictionEquiv
#print axioms VPSP.P1CleanStratumLocalRecognition.coe_rankSelectedNormalRestrictionEquiv
#print axioms VPSP.P1CleanStratumLocalRecognition.normalGramFactor_rankSelectedNormalRestrictionEquiv_eq
#print axioms VPSP.P1CleanStratumLocalRecognition.rankSelectedOrthogonalProductDerivativeEquiv
#print axioms VPSP.P1CleanStratumLocalRecognition.coe_rankSelectedOrthogonalProductDerivativeEquiv
#print axioms VPSP.P1CleanStratumLocalRecognition.hasStrictFDerivAt_rankSelectedOrthogonalProductCoordinate_with_equiv
#print axioms VPSP.P1CleanStratumLocalRecognition.frozenRangeResidualClosureOn_of_affineFrozenRangeFactorization
#print axioms VPSP.P1CleanStratumLocalRecognition.projectedFibreCompatibilityOn_of_frozenRangeResidualClosure
#print axioms VPSP.P1CleanStratumLocalRecognition.inter_originalFibre_eq_inter_projectedFibre_of_frozenRangeResidualClosure
#print axioms VPSP.P1CleanStratumLocalRecognition.exists_local_rankSelectedOriginalFibreRecognition
#print axioms VPSP.P1CleanStratumLocalRecognition.exists_local_rankSelectedOriginalFibreRecognition_of_frozenRangeResidualClosure
