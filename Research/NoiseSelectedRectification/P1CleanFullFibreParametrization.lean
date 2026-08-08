import Research.NoiseSelectedRectification.P1CleanStratumLocalRecognition

/-!
# Explicit parametrized local full-fibre recognition

The local original-fibre gap for a rank-deficient residual cannot be closed
from a pointwise rank assertion.  This file provides a deliberately explicit
adapter for the situation in which differential geometry has already supplied
a local parametrization of the *entire* original fibre and independently
identified the frozen projected fibre with that same parametrized image.

The adapter does not state a constant-rank theorem, create a manifold, or
derive either image equality from cleanliness.  Its value is that, once a
chart-level argument supplies these two concrete equalities, the existing
rank-selected IFT machinery obtains `HasLocalProjectedFibreCompatibility`
without adding a compatibility predicate by hand.
-/

namespace VPSP.P1CleanFullFibreParametrization

open Filter Topology Set
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1ProjectedFibreCompatibility
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1CleanStratumLocalRecognition

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Concrete local clean-full-fibre data at `x`.

`parameter_source` and `parametrization` are intentionally arbitrary: a
smooth submanifold chart, a compact chart cell, or a local normal-form
parameter domain can supply them.  The two image equalities are the exact
chart-level facts that a clean-fibre/constant-rank argument must establish:
on one neighbourhood, both the original fibre and the derivative-range
projected fibre have the same parametrized image.  No inference from the
word "clean" is encoded in this structure. -/
structure LocalCleanFullFibreData (f : E → F) (x : E) where
  parameter : Type*
  parameter_source : Set parameter
  parametrization : parameter → E
  domain : Set E
  domain_mem_nhds : domain ∈ 𝓝 x
  inter_originalFibre_eq_image :
    domain ∩ originalFibre f x = parametrization '' parameter_source
  inter_projectedFibre_eq_image :
    domain ∩ projectedFibre f x = parametrization '' parameter_source

namespace LocalCleanFullFibreData

omit [FiniteDimensional ℝ F] in
/-- The supplied common parametrized image gives literal equality of the
original and frozen projected fibres on the one local domain. -/
theorem inter_originalFibre_eq_inter_projectedFibre
    (f : E → F) (x : E) (data : LocalCleanFullFibreData f x) :
    data.domain ∩ originalFibre f x = data.domain ∩ projectedFibre f x := by
  rw [data.inter_originalFibre_eq_image, data.inter_projectedFibre_eq_image]

omit [FiniteDimensional ℝ F] in
/-- A common local parametrized image discharges the exact compatibility
predicate used by the rank-selected IFT chart. -/
theorem projectedFibreCompatibilityOn
    (f : E → F) (x : E) (data : LocalCleanFullFibreData f x) :
    ProjectedFibreCompatibilityOn f x data.domain := by
  intro z hz_domain hz_projected
  have hz_image : z ∈ data.parametrization '' data.parameter_source := by
    rw [← data.inter_projectedFibre_eq_image]
    exact ⟨hz_domain, hz_projected⟩
  have hz_original_inter : z ∈ data.domain ∩ originalFibre f x := by
    rw [data.inter_originalFibre_eq_image]
    exact hz_image
  exact hz_original_inter.2

omit [FiniteDimensional ℝ F] in
/-- The local parametrized full-fibre data is an actual
`HasLocalProjectedFibreCompatibility` witness. -/
theorem hasLocalProjectedFibreCompatibility
    (f : E → F) (x : E) (data : LocalCleanFullFibreData f x) :
    HasLocalProjectedFibreCompatibility f x :=
  ⟨data.domain, data.domain_mem_nhds, projectedFibreCompatibilityOn f x data⟩

omit [FiniteDimensional ℝ F] in
/-- The existing rank-selected product chart now recognizes the original
fibre on a single neighbourhood.  Thus a separate local clean-fibre proof can
export concrete parametrized image equalities and reuse the exact IFT
recognition theorem, rather than reimplementing the chart logic. -/
theorem exists_local_rankSelectedOriginalFibreRecognition
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : LocalCleanFullFibreData f x) :
    ∃ u : Set E, u ∈ 𝓝 x ∧
      u ⊆ (rankSelectedOrthogonalProductChart f hf x).source ∧
      ∀ ⦃z : E⦄, z ∈ u →
        (z ∈ originalFibre f x ↔
          rankSelectedOrthogonalProductChart f hf x z ∈
            ({derivativeRangeProjection (fderiv ℝ f x) (f x)} ×ˢ Set.univ)) :=
  VPSP.P1CleanStratumLocalRecognition.exists_local_rankSelectedOriginalFibreRecognition
    f hf x (hasLocalProjectedFibreCompatibility f x data)

end LocalCleanFullFibreData

end

end VPSP.P1CleanFullFibreParametrization

#print axioms VPSP.P1CleanFullFibreParametrization.LocalCleanFullFibreData.inter_originalFibre_eq_inter_projectedFibre
#print axioms VPSP.P1CleanFullFibreParametrization.LocalCleanFullFibreData.projectedFibreCompatibilityOn
#print axioms VPSP.P1CleanFullFibreParametrization.LocalCleanFullFibreData.hasLocalProjectedFibreCompatibility
#print axioms VPSP.P1CleanFullFibreParametrization.LocalCleanFullFibreData.exists_local_rankSelectedOriginalFibreRecognition
