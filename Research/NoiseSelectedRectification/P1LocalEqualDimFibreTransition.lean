import Research.NoiseSelectedRectification.P1CleanFullFibreParametrization

/-!
# Local equal-dimensional fibre transitions

This module formalizes the finite-dimensional step behind the usual phrase
"an equal-dimensional embedded inclusion is locally open", but only in the
form that is justified by Mathlib's inverse-function theorem.

Rather than postulating an embedded submanifold API, callers supply two
explicit local parametrizations and an explicit transition between their
parameter spaces.  If the transition has an invertible strict derivative at
the selected parameter, Mathlib produces a local homeomorphism.  Its source
and target then turn the two parametrized images into one *literal* image,
which is exported as `LocalCleanFullFibreData`.

This is not a derivation from bare tangent-space equality.  Constructing the
parametrizations and transition from an embedded clean fibre is the separate
differential-topology theorem recorded in the O2 boundary documentation.
-/

namespace VPSP.P1LocalEqualDimFibreTransition

open Filter Topology Set
open VPSP.P1ProjectedFibreCompatibility
open VPSP.P1CleanFullFibreParametrization

noncomputable section

variable {E F T : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]

/-- The local parameter transition supplied by the finite-dimensional inverse
function theorem.  Its source and target are the exact local parameter sets;
we never replace them by an unspecified neighbourhood. -/
noncomputable def localParameterTransitionChart
    (transition : T → T) (derivative : T ≃L[ℝ] T) (t0 : T)
    (hstrict : HasStrictFDerivAt transition derivative.toContinuousLinearMap t0) :
    OpenPartialHomeomorph T T :=
  hstrict.toOpenPartialHomeomorph transition

/-- The anchor parameter belongs to the genuine IFT source. -/
theorem mem_localParameterTransitionChart_source
    (transition : T → T) (derivative : T ≃L[ℝ] T) (t0 : T)
    (hstrict : HasStrictFDerivAt transition derivative.toContinuousLinearMap t0) :
    t0 ∈ (localParameterTransitionChart transition derivative t0 hstrict).source := by
  exact hstrict.mem_toOpenPartialHomeomorph_source

/-- The transition maps its certified source exactly onto its certified
target.  This is the fully formal local-openness conclusion used below. -/
theorem transition_image_source_eq_target
    (transition : T → T) (derivative : T ≃L[ℝ] T) (t0 : T)
    (hstrict : HasStrictFDerivAt transition derivative.toContinuousLinearMap t0) :
    transition '' (localParameterTransitionChart transition derivative t0 hstrict).source =
      (localParameterTransitionChart transition derivative t0 hstrict).target := by
  exact (localParameterTransitionChart transition derivative t0 hstrict).image_source_eq_target

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A pointwise equality of two parametrizations along a locally invertible
transition identifies their local images.  The proof is set-theoretic only
after the IFT has supplied the exact source/target relation, so no
invariance-of-domain principle is being silently invoked. -/
theorem parametrizedImage_eq_of_localTransition
    (left_param right_param : T → E) (transition : T → T)
    (derivative : T ≃L[ℝ] T) (t0 : T)
    (hstrict : HasStrictFDerivAt transition derivative.toContinuousLinearMap t0)
    (hcompose : ∀ t ∈
      (localParameterTransitionChart transition derivative t0 hstrict).source,
      left_param t = right_param (transition t)) :
    left_param '' (localParameterTransitionChart transition derivative t0 hstrict).source =
      right_param '' (localParameterTransitionChart transition derivative t0 hstrict).target := by
  let chart := localParameterTransitionChart transition derivative t0 hstrict
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨transition t, ?_, ?_⟩
    · rw [← transition_image_source_eq_target transition derivative t0 hstrict]
      exact ⟨t, ht, rfl⟩
    · exact (hcompose t (by simpa [chart] using ht)).symm
  · rintro ⟨u, hu, rfl⟩
    rw [← transition_image_source_eq_target transition derivative t0 hstrict] at hu
    rcases hu with ⟨t, ht, htu⟩
    refine ⟨t, ht, ?_⟩
    rw [hcompose t (by simpa [chart] using ht), htu]

/-- Explicit equal-dimensional parameter data yield the concrete
`LocalCleanFullFibreData` adapter used by the rank-selected product tube.

The two fibre-image equalities are intentionally input at the level where an
embedded-submanifold/constant-rank proof actually establishes them.  The
invertible transition is what normalizes their *parameter sources* to a
single image; this is strictly stronger than merely listing two unrelated
parametrizations. -/
noncomputable def localCleanFullFibreDataOfEqualDimTransition
    (f : E → F) (x : E) (domain : Set E) (hdomain : domain ∈ 𝓝 x)
    (left_param right_param : T → E) (transition : T → T)
    (derivative : T ≃L[ℝ] T) (t0 : T)
    (hstrict : HasStrictFDerivAt transition derivative.toContinuousLinearMap t0)
    (hleft : domain ∩ originalFibre f x =
      left_param '' (localParameterTransitionChart transition derivative t0 hstrict).source)
    (hright : domain ∩ projectedFibre f x =
      right_param '' (localParameterTransitionChart transition derivative t0 hstrict).target)
    (hcompose : ∀ t ∈
      (localParameterTransitionChart transition derivative t0 hstrict).source,
      left_param t = right_param (transition t)) :
    LocalCleanFullFibreData f x where
  parameter := T
  parameter_source := (localParameterTransitionChart transition derivative t0 hstrict).target
  parametrization := right_param
  domain := domain
  domain_mem_nhds := hdomain
  inter_originalFibre_eq_image := by
    calc
      domain ∩ originalFibre f x =
          left_param '' (localParameterTransitionChart transition derivative t0 hstrict).source := hleft
      _ = right_param '' (localParameterTransitionChart transition derivative t0 hstrict).target :=
        parametrizedImage_eq_of_localTransition left_param right_param transition derivative t0 hstrict
          hcompose
  inter_projectedFibre_eq_image := hright

omit [FiniteDimensional ℝ F] in
/-- The resulting adapter immediately gives literal equality of the original
and frozen projected fibres on the supplied ambient domain.  This is the
sound finite-dimensional local-inclusion output that downstream P1 geometry
can consume. -/
theorem inter_originalFibre_eq_inter_projectedFibre_of_equalDimTransition
    (f : E → F) (x : E) (domain : Set E) (hdomain : domain ∈ 𝓝 x)
    (left_param right_param : T → E) (transition : T → T)
    (derivative : T ≃L[ℝ] T) (t0 : T)
    (hstrict : HasStrictFDerivAt transition derivative.toContinuousLinearMap t0)
    (hleft : domain ∩ originalFibre f x =
      left_param '' (localParameterTransitionChart transition derivative t0 hstrict).source)
    (hright : domain ∩ projectedFibre f x =
      right_param '' (localParameterTransitionChart transition derivative t0 hstrict).target)
    (hcompose : ∀ t ∈
      (localParameterTransitionChart transition derivative t0 hstrict).source,
      left_param t = right_param (transition t)) :
    domain ∩ originalFibre f x = domain ∩ projectedFibre f x := by
  exact LocalCleanFullFibreData.inter_originalFibre_eq_inter_projectedFibre f x
    (localCleanFullFibreDataOfEqualDimTransition f x domain hdomain
      left_param right_param transition derivative t0 hstrict hleft hright hcompose)

omit [FiniteDimensional ℝ F] in
/-- The same explicit equal-dimensional transition discharges the named
rank-selected compatibility interface, so the product-tube and local COV
bridges can consume it without redoing the image argument. -/
theorem hasLocalProjectedFibreCompatibility_of_equalDimTransition
    (f : E → F) (x : E) (domain : Set E) (hdomain : domain ∈ 𝓝 x)
    (left_param right_param : T → E) (transition : T → T)
    (derivative : T ≃L[ℝ] T) (t0 : T)
    (hstrict : HasStrictFDerivAt transition derivative.toContinuousLinearMap t0)
    (hleft : domain ∩ originalFibre f x =
      left_param '' (localParameterTransitionChart transition derivative t0 hstrict).source)
    (hright : domain ∩ projectedFibre f x =
      right_param '' (localParameterTransitionChart transition derivative t0 hstrict).target)
    (hcompose : ∀ t ∈
      (localParameterTransitionChart transition derivative t0 hstrict).source,
      left_param t = right_param (transition t)) :
    HasLocalProjectedFibreCompatibility f x :=
  LocalCleanFullFibreData.hasLocalProjectedFibreCompatibility f x
    (localCleanFullFibreDataOfEqualDimTransition f x domain hdomain
      left_param right_param transition derivative t0 hstrict hleft hright hcompose)

end

end VPSP.P1LocalEqualDimFibreTransition

#print axioms VPSP.P1LocalEqualDimFibreTransition.mem_localParameterTransitionChart_source
#print axioms VPSP.P1LocalEqualDimFibreTransition.transition_image_source_eq_target
#print axioms VPSP.P1LocalEqualDimFibreTransition.parametrizedImage_eq_of_localTransition
#print axioms VPSP.P1LocalEqualDimFibreTransition.localCleanFullFibreDataOfEqualDimTransition
#print axioms VPSP.P1LocalEqualDimFibreTransition.inter_originalFibre_eq_inter_projectedFibre_of_equalDimTransition
#print axioms VPSP.P1LocalEqualDimFibreTransition.hasLocalProjectedFibreCompatibility_of_equalDimTransition
