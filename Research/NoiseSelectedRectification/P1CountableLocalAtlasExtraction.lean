import Research.NoiseSelectedRectification.P1OrthogonalSubmersionProductChart
import Research.NoiseSelectedRectification.P1ProjectedDerivativeRankChart

/-!
# Countable extraction of derivative-normalized local charts

The local implicit-function theorem produces one open chart per point.  On a
noncompact Euclidean fibre this is not yet a usable atlas: the later
Gaussian-tail argument needs a countable family before least-index allocation
can be formed.  This file proves the topological extraction step separately
from all quantitative geometry.  It never converts countability into a
summable envelope; that separate implication is handled by the actual `G_q`
integrability theorem.
-/

namespace VPSP.P1CountableLocalAtlasExtraction

open Filter Topology Set
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P1ProjectedDerivativeRankChart

noncomputable section

/-- Every pointwise neighbourhood family on a Lindelöf space admits a
countable subfamily covering the whole space.  The chosen indices remain
points of the original space, so no fictitious enumeration or chart data is
introduced. -/
theorem exists_countable_subcover_of_pointwise_nhds
    {X : Type*} [TopologicalSpace X] [LindelofSpace X]
    (U : X → Set X) (hU : ∀ x, U x ∈ 𝓝 x) :
    ∃ c : Set X, c.Countable ∧ Set.univ ⊆ ⋃ x ∈ c, U x := by
  rcases isLindelof_univ.elim_nhds_subcover U (fun x _ => hU x) with
    ⟨c, hc, _hc_univ, hcover⟩
  exact ⟨c, hc, hcover⟩

/-- Relative version for a possibly noncompact clean stratum.  The selected
centres lie on the stratum, while the sets may be ambient neighbourhoods.
This is the topological countability input needed before measurable
least-index allocation; it has no geometric tail conclusion. -/
theorem exists_countable_subcover_on_lindelof_set_of_pointwise_nhds
    {X : Type*} [TopologicalSpace X] (s : Set X) (hs : IsLindelof s)
    (U : X → Set X) (hU : ∀ x ∈ s, U x ∈ 𝓝 x) :
    ∃ c : Set X, c.Countable ∧ c ⊆ s ∧ s ⊆ ⋃ x ∈ c, U x := by
  exact hs.elim_nhds_subcover U hU

/-- A nonempty Lindelöf stratum can be enumerated by natural-number-indexed
open chart domains.  The conclusion is intentionally only a cover: neither
uniform radius nor a summable analytic budget follows from this topological
step. -/
theorem exists_nat_subcover_on_nonempty_lindelof_set
    {X : Type*} [TopologicalSpace X] (s : Set X) (hs : IsLindelof s)
    (hs_nonempty : s.Nonempty) (U : s → Set X)
    (hopen : ∀ x, IsOpen (U x)) (hcentre : ∀ x, (x : X) ∈ U x) :
    ∃ centre : ℕ → s, s ⊆ ⋃ n, U (centre n) := by
  letI : Nonempty s := Set.nonempty_coe_sort.mpr hs_nonempty
  apply hs.indexed_countable_subcover U hopen
  intro x hx
  exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hcentre ⟨x, hx⟩⟩

/-- A global finite-dimensional submersion has a countable cover by the
actual source domains of its orthogonally normalized IFT charts.  This is a
noncompact atlas extraction, not a compactness assertion and not a bound on
its geometry. -/
theorem exists_countable_orthogonalSubmersionChart_source_subcover
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [LindelofSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ 1 f)
    (hsubmersion : ∀ x, (fderiv ℝ f x).toLinearMap.range = ⊤) :
    ∃ c : Set E, c.Countable ∧ Set.univ ⊆ ⋃ x ∈ c,
      (orthogonalSubmersionLocalProductChart f hf x (hsubmersion x)).source := by
  apply exists_countable_subcover_of_pointwise_nhds
  intro x
  exact (orthogonalSubmersionLocalProductChart f hf x (hsubmersion x)).open_source.mem_nhds
    (mem_orthogonalSubmersionLocalProductChart_source f hf x (hsubmersion x))

/-- A countable local normal-chart cover of a full-rank clean stratum.  Only
submersion along the stated stratum is used; the stratum need not be compact
or closed. -/
theorem exists_countable_orthogonalSubmersionChart_source_subcover_on
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (s : Set E) (hs : IsLindelof s)
    (f : E → F) (hf : ContDiff ℝ 1 f)
    (hsubmersion : ∀ x ∈ s, (fderiv ℝ f x).toLinearMap.range = ⊤) :
    ∃ c : Set s, c.Countable ∧ s ⊆ ⋃ x ∈ c,
      (orthogonalSubmersionLocalProductChart f hf (x : E) (hsubmersion x x.property)).source := by
  refine hs.elim_nhds_subcover' (fun x hx =>
    (orthogonalSubmersionLocalProductChart f hf x (hsubmersion x hx)).source) ?_
  intro x hx
  exact (orthogonalSubmersionLocalProductChart f hf x (hsubmersion x hx)).open_source.mem_nhds
    (mem_orthogonalSubmersionLocalProductChart_source f hf x (hsubmersion x hx))

/-- At arbitrary derivative rank, the derivative-range residual charts also
admit a countable cover on any Lindelöf stratum.  This is deliberately a
cover by **projected-residual** charts: an additional clean-fibre theorem is
still required before it may be called an original-fibre or coarea atlas. -/
theorem exists_countable_rankSelectedChart_source_subcover_on
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (s : Set E) (hs : IsLindelof s)
    (f : E → F) (hf : ContDiff ℝ 1 f) :
    ∃ c : Set E, c.Countable ∧ c ⊆ s ∧ s ⊆ ⋃ x ∈ c,
      (derivativeRangeLocalProductChart f hf x).source := by
  refine exists_countable_subcover_on_lindelof_set_of_pointwise_nhds s hs (fun x =>
    (derivativeRangeLocalProductChart f hf x).source) ?_
  intro x _hx
  exact (derivativeRangeLocalProductChart f hf x).open_source.mem_nhds
    (mem_derivativeRangeLocalProductChart_source f hf x)

/-- Natural-number-indexed version of the full-rank clean-stratum chart
cover.  This is the form consumed by a least-index allocation, but it still
contains no metric or measure-theoretic domination. -/
theorem exists_nat_orthogonalSubmersionChart_source_subcover_on
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (s : Set E) (hs : IsLindelof s) (hs_nonempty : s.Nonempty)
    (f : E → F) (hf : ContDiff ℝ 1 f)
    (hsubmersion : ∀ x ∈ s, (fderiv ℝ f x).toLinearMap.range = ⊤) :
    ∃ centre : ℕ → s, s ⊆ ⋃ n,
      (orthogonalSubmersionLocalProductChart f hf (centre n : E)
        (hsubmersion (centre n) (centre n).property)).source := by
  exact exists_nat_subcover_on_nonempty_lindelof_set s hs hs_nonempty
    (fun x => (orthogonalSubmersionLocalProductChart f hf x (hsubmersion x x.property)).source)
    (fun x => (orthogonalSubmersionLocalProductChart f hf x
      (hsubmersion x x.property)).open_source)
    (fun x => mem_orthogonalSubmersionLocalProductChart_source f hf x
      (hsubmersion x x.property))

/-- Natural-number-indexed projected-residual cover at arbitrary derivative
rank.  It can become an original-fibre atlas only after the separate
clean-stratum equality and incidence arguments are discharged. -/
theorem exists_nat_rankSelectedChart_source_subcover_on
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (s : Set E) (hs : IsLindelof s) (hs_nonempty : s.Nonempty)
    (f : E → F) (hf : ContDiff ℝ 1 f) :
    ∃ centre : ℕ → s, s ⊆ ⋃ n,
      (derivativeRangeLocalProductChart f hf (centre n : E)).source := by
  exact exists_nat_subcover_on_nonempty_lindelof_set s hs hs_nonempty
    (fun x => (derivativeRangeLocalProductChart f hf x).source)
    (fun x => (derivativeRangeLocalProductChart f hf x).open_source)
    (fun x => mem_derivativeRangeLocalProductChart_source f hf x)

/-- Euclidean finite-dimensional specialization: the Lindelöf hypothesis is
available from the standard Euclidean topology, so a global `C¹`
submersion really does yield a countable local normal atlas without any
compactness restriction. -/
theorem exists_countable_euclidean_orthogonalSubmersionChart_source_subcover
    {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (hf : ContDiff ℝ 1 f)
    (hsubmersion : ∀ x, (fderiv ℝ f x).toLinearMap.range = ⊤) :
    ∃ c : Set (EuclideanSpace ℝ (Fin d)), c.Countable ∧ Set.univ ⊆ ⋃ x ∈ c,
      (orthogonalSubmersionLocalProductChart f hf x (hsubmersion x)).source :=
  exists_countable_orthogonalSubmersionChart_source_subcover f hf hsubmersion

end

end VPSP.P1CountableLocalAtlasExtraction

#print axioms VPSP.P1CountableLocalAtlasExtraction.exists_countable_subcover_of_pointwise_nhds
#print axioms VPSP.P1CountableLocalAtlasExtraction.exists_countable_subcover_on_lindelof_set_of_pointwise_nhds
#print axioms VPSP.P1CountableLocalAtlasExtraction.exists_nat_subcover_on_nonempty_lindelof_set
#print axioms VPSP.P1CountableLocalAtlasExtraction.exists_countable_orthogonalSubmersionChart_source_subcover
#print axioms VPSP.P1CountableLocalAtlasExtraction.exists_countable_orthogonalSubmersionChart_source_subcover_on
#print axioms VPSP.P1CountableLocalAtlasExtraction.exists_countable_rankSelectedChart_source_subcover_on
#print axioms VPSP.P1CountableLocalAtlasExtraction.exists_nat_orthogonalSubmersionChart_source_subcover_on
#print axioms VPSP.P1CountableLocalAtlasExtraction.exists_nat_rankSelectedChart_source_subcover_on
#print axioms VPSP.P1CountableLocalAtlasExtraction.exists_countable_euclidean_orthogonalSubmersionChart_source_subcover
