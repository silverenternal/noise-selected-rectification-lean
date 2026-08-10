import Research.NoiseSelectedRectification.P1ProjectedDerivativeRankChart

/-!
# The exact local compatibility needed to recover an original fibre

For a rank-deficient `F`, the derivative-range residual

```text
Gₓ(y) = proj_(range (DF x)) (F y)
```

is a submersion at `x`, but its level set can be larger than the original
`F`-fibre.  This file does not hide that gap.  Instead it formalizes the
minimal local incidence condition that turns the projected IFT chart into an
original-fibre chart, and a convenient local factorization condition that
implies it.

An external constant-rank/clean-fibre theorem is still required to establish
these hypotheses from differential-geometric data.  No nonlinear coarea,
global atlas, or posterior statement is made here.
-/

namespace VPSP.P1ProjectedFibreCompatibility

open Filter Topology Set
open VPSP.P1ProjectedDerivativeRankChart

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The original level fibre through `x`. -/
def originalFibre (f : E → F) (x : E) : Set E :=
  {y | f y = f x}

/-- The level fibre of the derivative-range projected residual frozen at
`x`.  The target is the actual image of `DF(x)`. -/
def projectedFibre (f : E → F) (x : E) : Set E :=
  {y | derivativeRangeProjection (fderiv ℝ f x) (f y) =
    derivativeRangeProjection (fderiv ℝ f x) (f x)}

/-- The nontrivial direction required on a local neighbourhood.  The reverse
direction is automatic because the range projection is a function. -/
def ProjectedFibreCompatibilityOn (f : E → F) (x : E) (u : Set E) : Prop :=
  ∀ ⦃y : E⦄, y ∈ u → y ∈ projectedFibre f x → y ∈ originalFibre f x

/-- A neighbourhood-local version of the exact projected-fibre incidence
condition.  This is deliberately a named hypothesis rather than being
silently inferred from a pointwise rank assertion. -/
def HasLocalProjectedFibreCompatibility (f : E → F) (x : E) : Prop :=
  ∃ u : Set E, u ∈ 𝓝 x ∧ ProjectedFibreCompatibilityOn f x u

omit [FiniteDimensional ℝ F] in
/-- If the frozen derivative has full output range, its orthogonal projection
is injective.  This is the exact equal-rank special case of the projected
fibre issue: no local inverse-function theorem is needed, because the
projection loses no output information at all. -/
theorem derivativeRangeProjection_injective_of_range_eq_top
    (A : E →L[ℝ] F) (hrange : A.toLinearMap.range = ⊤) :
    Function.Injective (derivativeRangeProjection A) := by
  intro u v huv
  have hu : u ∈ A.toLinearMap.range := by
    rw [hrange]
    exact Set.mem_univ u
  have hv : v ∈ A.toLinearMap.range := by
    rw [hrange]
    exact Set.mem_univ v
  rw [derivativeRangeProjection_apply_eq_rangeElement_of_mem A u hu,
    derivativeRangeProjection_apply_eq_rangeElement_of_mem A v hv] at huv
  exact congrArg Subtype.val huv

omit [FiniteDimensional ℝ F] in
/-- At a full-output-rank point, the derivative-range projected fibre is the
literal original fibre on all of space.  This is a derived compatibility
fact, not a replacement of a singular clean-fibre argument. -/
theorem hasLocalProjectedFibreCompatibility_of_fderiv_range_eq_top
    (f : E → F) (x : E)
    (hrange : (fderiv ℝ f x).toLinearMap.range = ⊤) :
    HasLocalProjectedFibreCompatibility f x := by
  refine ⟨Set.univ, Filter.univ_mem, ?_⟩
  intro y _ hy
  change f y = f x
  change derivativeRangeProjection (fderiv ℝ f x) (f y) =
    derivativeRangeProjection (fderiv ℝ f x) (f x) at hy
  exact derivativeRangeProjection_injective_of_range_eq_top (fderiv ℝ f x) hrange hy

omit [FiniteDimensional ℝ F] in
/-- Every original fibre point is a projected-fibre point, without a rank,
regularity, or clean-fibre assumption. -/
theorem originalFibre_subset_projectedFibre (f : E → F) (x : E) :
    originalFibre f x ⊆ projectedFibre f x := by
  intro y hy
  change f y = f x at hy
  change derivativeRangeProjection (fderiv ℝ f x) (f y) =
    derivativeRangeProjection (fderiv ℝ f x) (f x)
  rw [hy]

omit [FiniteDimensional ℝ F] in
/-- On a domain where the explicit compatibility condition holds, the
projected and original fibres agree exactly. -/
theorem inter_originalFibre_eq_inter_projectedFibre_of_compatibility
    (f : E → F) (x : E) (u : Set E)
    (hcompat : ProjectedFibreCompatibilityOn f x u) :
    u ∩ originalFibre f x = u ∩ projectedFibre f x := by
  ext y
  constructor
  · rintro ⟨hyu, hyfibre⟩
    exact ⟨hyu, originalFibre_subset_projectedFibre f x hyfibre⟩
  · rintro ⟨hyu, hyprojected⟩
    exact ⟨hyu, hcompat hyu hyprojected⟩

/-- A local projected-residual factorization is a convenient checkable
sufficient condition.  It says that on `u`, the original residual has no
variation in the projected-fibre directions. -/
def ProjectedResidualFactorizationOn (f : E → F) (x : E) (u : Set E) : Prop :=
  ∃ h : (fderiv ℝ f x).toLinearMap.range → F,
    ∀ ⦃y : E⦄, y ∈ u →
      f y = h (derivativeRangeProjection (fderiv ℝ f x) (f y))

omit [FiniteDimensional ℝ F] in
/-- A local factorization through the frozen derivative-range residual
implies the exact projected-fibre compatibility condition. -/
theorem projectedFibreCompatibilityOn_of_factorization
    (f : E → F) (x : E) (u : Set E) (hx : x ∈ u)
    (hfactor : ProjectedResidualFactorizationOn f x u) :
    ProjectedFibreCompatibilityOn f x u := by
  rcases hfactor with ⟨h, hh⟩
  intro y hy hyprojected
  change f y = f x
  rw [hh hy, hh hx]
  change derivativeRangeProjection (fderiv ℝ f x) (f y) =
    derivativeRangeProjection (fderiv ℝ f x) (f x) at hyprojected
  exact congrArg h hyprojected

omit [FiniteDimensional ℝ F] in
/-- A local factorization therefore gives literal equality of the original
and projected fibres on its domain. -/
theorem inter_originalFibre_eq_inter_projectedFibre_of_factorization
    (f : E → F) (x : E) (u : Set E) (hx : x ∈ u)
    (hfactor : ProjectedResidualFactorizationOn f x u) :
    u ∩ originalFibre f x = u ∩ projectedFibre f x := by
  exact inter_originalFibre_eq_inter_projectedFibre_of_compatibility f x u
    (projectedFibreCompatibilityOn_of_factorization f x u hx hfactor)

omit [FiniteDimensional ℝ F] in
/-- In the actual projected-residual IFT chart, membership in the projected
fibre is exactly first-coordinate equality. -/
theorem mem_derivativeRangeLocalProductChart_projectedFibre_iff
    (f : E → F) (hf : ContDiff ℝ 1 f) (x y : E)
    (_hy : y ∈ (derivativeRangeLocalProductChart f hf x).source) :
    y ∈ projectedFibre f x ↔
      derivativeRangeLocalProductChart f hf x y ∈
        ({derivativeRangeProjection (fderiv ℝ f x) (f x)} ×ˢ Set.univ) := by
  simp only [projectedFibre, Set.mem_setOf_eq, Set.mem_prod,
    Set.mem_singleton_iff, Set.mem_univ, and_true]
  rw [derivativeRangeLocalProductChart_fst f hf x y]

omit [FiniteDimensional ℝ F] in
/-- If a local compatibility domain contains a point in the actual IFT-chart
source, the chart recognizes the *original* fibre exactly.  This is the
rank-deficient analogue of the full-submersion fibre lemma, with its essential
extra hypothesis kept visible. -/
theorem mem_derivativeRangeLocalProductChart_originalFibre_iff_of_compatibility
    (f : E → F) (hf : ContDiff ℝ 1 f) (x y : E) (u : Set E)
    (hy_source : y ∈ (derivativeRangeLocalProductChart f hf x).source)
    (hy_u : y ∈ u) (hcompat : ProjectedFibreCompatibilityOn f x u) :
    y ∈ originalFibre f x ↔
      derivativeRangeLocalProductChart f hf x y ∈
        ({derivativeRangeProjection (fderiv ℝ f x) (f x)} ×ˢ Set.univ) := by
  rw [← mem_derivativeRangeLocalProductChart_projectedFibre_iff f hf x y hy_source]
  constructor
  · intro hyoriginal
    exact originalFibre_subset_projectedFibre f x hyoriginal
  · exact fun hyprojected => hcompat hy_u hyprojected

omit [FiniteDimensional ℝ F] in
/-- The neighbourhood-local hypothesis supplies one genuine local domain on
which the original and projected fibres coincide. -/
theorem exists_nhds_inter_originalFibre_eq_inter_projectedFibre
    (f : E → F) (x : E) (hcompat : HasLocalProjectedFibreCompatibility f x) :
    ∃ u : Set E, u ∈ 𝓝 x ∧ u ∩ originalFibre f x = u ∩ projectedFibre f x := by
  rcases hcompat with ⟨u, hu, hlocal⟩
  exact ⟨u, hu, inter_originalFibre_eq_inter_projectedFibre_of_compatibility f x u hlocal⟩

end

end VPSP.P1ProjectedFibreCompatibility

#print axioms VPSP.P1ProjectedFibreCompatibility.originalFibre_subset_projectedFibre
#print axioms VPSP.P1ProjectedFibreCompatibility.derivativeRangeProjection_injective_of_range_eq_top
#print axioms VPSP.P1ProjectedFibreCompatibility.hasLocalProjectedFibreCompatibility_of_fderiv_range_eq_top
#print axioms VPSP.P1ProjectedFibreCompatibility.inter_originalFibre_eq_inter_projectedFibre_of_compatibility
#print axioms VPSP.P1ProjectedFibreCompatibility.projectedFibreCompatibilityOn_of_factorization
#print axioms VPSP.P1ProjectedFibreCompatibility.inter_originalFibre_eq_inter_projectedFibre_of_factorization
#print axioms VPSP.P1ProjectedFibreCompatibility.mem_derivativeRangeLocalProductChart_projectedFibre_iff
#print axioms VPSP.P1ProjectedFibreCompatibility.mem_derivativeRangeLocalProductChart_originalFibre_iff_of_compatibility
#print axioms VPSP.P1ProjectedFibreCompatibility.exists_nhds_inter_originalFibre_eq_inter_projectedFibre
