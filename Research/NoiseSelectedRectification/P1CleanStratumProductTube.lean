import Research.NoiseSelectedRectification.P1CleanFullFibreParametrization

/-!
# A local product-tube bridge for a rank-selected clean fibre

For a possibly rank-deficient residual, the rank-selected IFT chart has
coordinates

```text
  (projected residual in range (DF x), tangent coordinate).
```

It is tempting, but unsound, to call this a tube of the original fibre from
the rank calculation alone.  This module proves the precise statement that
*does* follow once an independent local full-fibre parametrization has been
supplied: after shrinking the target of the actual IFT chart, the inverse
chart is a literal local product tube and the original fibre is exactly its
zero-residual slice.

The result is intentionally topological/product-coordinate level.  It does
not claim that this inverse chart is an intrinsic normal exponential map, that
it has a Hausdorff coarea density, or that a generic clean fibre provides the
parametrization.  Those are the remaining nonlinear geometric obligations in
P1.
-/

namespace VPSP.P1CleanStratumProductTube

open Filter Topology Set
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1ProjectedFibreCompatibility
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1CleanStratumLocalRecognition
open VPSP.P1CleanFullFibreParametrization
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1RectangularNormalGram

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- A target neighbourhood of the genuine rank-selected IFT chart that is
small enough for its inverse to remain in a supplied full-fibre domain.

This is deliberately a coordinate-domain certificate, rather than an
assertion that a Borel normal frame is smooth or that the domain is a global
tube.  Its `coordinate_domain_mem_nhds` field makes it usable as the local
input to a subsequent quantitative normal-chart estimate. -/
structure LocalRankSelectedProductTubeData
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : LocalCleanFullFibreData f x) where
  coordinate_domain : Set ((fderiv ℝ f x).toLinearMap.range ×
    (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)
  coordinate_domain_mem_nhds :
    coordinate_domain ∈ 𝓝 (rankSelectedOrthogonalProductChart f hf x x)
  coordinate_domain_subset_target :
    coordinate_domain ⊆ (rankSelectedOrthogonalProductChart f hf x).target
  inverse_mem_full_fibre_domain : ∀ ⦃q⦄, q ∈ coordinate_domain →
    (rankSelectedOrthogonalProductChart f hf x).symm q ∈ data.domain

namespace LocalRankSelectedProductTubeData

omit [FiniteDimensional ℝ F] in
/-- The inverse chart of a certified product tube is inside the actual IFT
source, not merely inside an abstract domain. -/
theorem inverse_mem_chart_source
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : LocalCleanFullFibreData f x)
    (tube : LocalRankSelectedProductTubeData f hf x data)
    {q : (fderiv ℝ f x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker}
    (hq : q ∈ tube.coordinate_domain) :
    (rankSelectedOrthogonalProductChart f hf x).symm q ∈
      (rankSelectedOrthogonalProductChart f hf x).source := by
  exact (rankSelectedOrthogonalProductChart f hf x).map_target
    (tube.coordinate_domain_subset_target hq)

omit [FiniteDimensional ℝ F] in
/-- The local product coordinate really inverts on the certified target
neighbourhood.  This supplies the physical-to-coordinate round trip needed
before a later chart Jacobian/COV argument can be attached. -/
theorem chart_apply_inverse_eq
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : LocalCleanFullFibreData f x)
    (tube : LocalRankSelectedProductTubeData f hf x data)
    {q : (fderiv ℝ f x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker}
    (hq : q ∈ tube.coordinate_domain) :
    rankSelectedOrthogonalProductChart f hf x
      ((rankSelectedOrthogonalProductChart f hf x).symm q) = q := by
  exact (rankSelectedOrthogonalProductChart f hf x).right_inv
    (tube.coordinate_domain_subset_target hq)

omit [FiniteDimensional ℝ F] in
/-- The original fibre is exactly the zero-residual slice of the local
product tube.  Crucially, this conclusion uses the independently supplied
full-fibre data; it is not inferred from the derivative rank. -/
theorem inverse_mem_originalFibre_iff_fst_eq
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : LocalCleanFullFibreData f x)
    (tube : LocalRankSelectedProductTubeData f hf x data)
    {q : (fderiv ℝ f x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker}
    (hq : q ∈ tube.coordinate_domain) :
    (rankSelectedOrthogonalProductChart f hf x).symm q ∈ originalFibre f x ↔
      q.1 = derivativeRangeProjection (fderiv ℝ f x) (f x) := by
  have hsource := inverse_mem_chart_source f hf x data tube hq
  have hdomain := tube.inverse_mem_full_fibre_domain hq
  have hrecognition :=
    mem_rankSelectedOrthogonalProductChart_originalFibre_iff_of_compatibility
      f hf x ((rankSelectedOrthogonalProductChart f hf x).symm q) data.domain
      hsource hdomain (LocalCleanFullFibreData.projectedFibreCompatibilityOn f x data)
  simpa only [chart_apply_inverse_eq f hf x data tube hq, Set.mem_prod,
    Set.mem_singleton_iff, Set.mem_univ, and_true] using hrecognition

omit [FiniteDimensional ℝ F] in
/-- The normal block at the base of any rank-selected product tube is the
actual normal derivative restricted to the intrinsic normal space.  Together
with `inverse_mem_originalFibre_iff_fst_eq`, this is the exact local interface
available to the nonlinear tube/coarea step: correct fibre slice and correct
linear normal coefficient, but no unproved global normal-bundle theorem. -/
theorem base_normal_block_and_gram
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (n : submersionNormalSpace f x) :
    rankSelectedOrthogonalProductDerivative f hf x (n : E) =
        (rankSelectedNormalRestriction f x n, 0) ∧
      normalGramFactor (rankSelectedNormalRestriction f x) =
        normalGramFactor (submersionNormalRestriction f x) := by
  exact ⟨rankSelectedOrthogonalProductDerivative_apply_originalNormal f hf x n,
    normalGramFactor_rankSelectedNormalRestriction_eq f x⟩

end LocalRankSelectedProductTubeData

omit [FiniteDimensional ℝ F] in
/-- A supplied local full-fibre parametrization always yields a genuine
target-neighbourhood product-tube certificate.  The construction is only
continuity of the *actual IFT inverse* plus the open chart target; no compact
selection, smooth normal frame, or constant-rank theorem is hidden here. -/
theorem nonempty_localRankSelectedProductTubeData
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : LocalCleanFullFibreData f x) :
    Nonempty (LocalRankSelectedProductTubeData f hf x data) := by
  let chart := rankSelectedOrthogonalProductChart f hf x
  have hx_source : x ∈ chart.source :=
    mem_rankSelectedOrthogonalProductChart_source f hf x
  have hchart_x_target : chart x ∈ chart.target := chart.map_source hx_source
  have hinverse_continuous : ContinuousAt chart.symm (chart x) :=
    chart.continuousAt_symm hchart_x_target
  have hdomain_at_inverse : data.domain ∈ 𝓝 (chart.symm (chart x)) := by
    rw [chart.left_inv hx_source]
    exact data.domain_mem_nhds
  have hpreimage_domain : chart.symm ⁻¹' data.domain ∈ 𝓝 (chart x) :=
    hinverse_continuous hdomain_at_inverse
  have htarget : chart.target ∈ 𝓝 (chart x) :=
    chart.open_target.mem_nhds hchart_x_target
  let coordinate_domain : Set ((fderiv ℝ f x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :=
    chart.symm ⁻¹' data.domain ∩ chart.target
  let tube : LocalRankSelectedProductTubeData f hf x data := {
    coordinate_domain := coordinate_domain
    coordinate_domain_mem_nhds := by
      simpa [coordinate_domain, chart] using inter_mem hpreimage_domain htarget
    coordinate_domain_subset_target := by
      intro q hq
      change q ∈ chart.symm ⁻¹' data.domain ∩ chart.target at hq
      simpa [chart] using hq.2
    inverse_mem_full_fibre_domain := by
      intro q hq
      change q ∈ chart.symm ⁻¹' data.domain ∩ chart.target at hq
      simpa [chart] using hq.1 }
  exact ⟨tube⟩

omit [FiniteDimensional ℝ F] in
/-- A stronger existential form exposes all the product-tube facts at once,
so a future normal-bundle construction can consume one local certificate
without reopening the rank-deficient fibre argument. -/
theorem exists_localProductTube_with_zeroSlice
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (data : LocalCleanFullFibreData f x) :
    ∃ tube : LocalRankSelectedProductTubeData f hf x data,
      ∀ ⦃q : (fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker⦄,
        q ∈ tube.coordinate_domain →
          ((rankSelectedOrthogonalProductChart f hf x).symm q ∈ originalFibre f x ↔
            q.1 = derivativeRangeProjection (fderiv ℝ f x) (f x)) := by
  rcases nonempty_localRankSelectedProductTubeData f hf x data with ⟨tube⟩
  refine ⟨tube, ?_⟩
  intro q hq
  exact
    LocalRankSelectedProductTubeData.inverse_mem_originalFibre_iff_fst_eq
      f hf x data tube hq

end

end VPSP.P1CleanStratumProductTube

#print axioms VPSP.P1CleanStratumProductTube.LocalRankSelectedProductTubeData.inverse_mem_chart_source
#print axioms VPSP.P1CleanStratumProductTube.LocalRankSelectedProductTubeData.chart_apply_inverse_eq
#print axioms VPSP.P1CleanStratumProductTube.LocalRankSelectedProductTubeData.inverse_mem_originalFibre_iff_fst_eq
#print axioms VPSP.P1CleanStratumProductTube.LocalRankSelectedProductTubeData.base_normal_block_and_gram
#print axioms VPSP.P1CleanStratumProductTube.nonempty_localRankSelectedProductTubeData
#print axioms VPSP.P1CleanStratumProductTube.exists_localProductTube_with_zeroSlice
