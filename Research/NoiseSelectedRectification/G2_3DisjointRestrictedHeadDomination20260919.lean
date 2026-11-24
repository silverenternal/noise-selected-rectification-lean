import Research.NoiseSelectedRectification.G2_3ActualRestrictedHeadTail20260919

/-!
# G2-3 domination from disjoint restricted allocation pieces

A finite or countable allocated head assembled from pairwise disjoint measurable
physical pieces is automatically dominated by the ambient posterior law.  The
statement is deliberately measure-level: it supplies the missing domination
interface without identifying any NSR-S geometry.
-/

namespace VPSP.G2_3DisjointRestrictedHeadDomination20260919

open MeasureTheory Set

noncomputable section

/-- A pairwise-disjoint measurable family of law restrictions has a summed
measure equal to the restriction to its union, hence is dominated by the law. -/
theorem disjoint_restricted_sum_le_law
    {X : Type*} [MeasurableSpace X]
    {ι : Type*} [Countable ι]
    (law : Measure X) (piece : ι → Set X)
    (hdisj : Pairwise (Function.onFun Disjoint piece))
    (hmeas : ∀ i, MeasurableSet (piece i)) :
    Measure.sum (fun i => law.restrict (piece i)) ≤ law := by
  rw [← Measure.restrict_iUnion hdisj hmeas]
  exact Measure.restrict_le_self

/-- The finite-head form: a finite subtype of pairwise-disjoint measurable
allocation pieces yields a dominated summed head. -/
theorem finite_disjoint_restricted_sum_le_law
    {X : Type*} [MeasurableSpace X]
    {ι : Type*} [DecidableEq ι]
    (law : Measure X) (K : Finset ι) (piece : ι → Set X)
    (hdisj : ∀ ⦃i⦄, i ∈ K → ∀ ⦃j⦄, j ∈ K → i ≠ j →
      Disjoint (piece i) (piece j))
    (hmeas : ∀ i, i ∈ K → MeasurableSet (piece i)) :
    Measure.sum (fun i : K => law.restrict (piece i.1)) ≤ law := by
  apply disjoint_restricted_sum_le_law law (fun i : K => piece i.1)
  · intro i j hij
    apply hdisj i.2 j.2
    intro heq
    exact hij (Subtype.ext heq)
  · intro i
    exact hmeas i.1 i.2

end
end VPSP.G2_3DisjointRestrictedHeadDomination20260919

#print axioms VPSP.G2_3DisjointRestrictedHeadDomination20260919.disjoint_restricted_sum_le_law
#print axioms VPSP.G2_3DisjointRestrictedHeadDomination20260919.finite_disjoint_restricted_sum_le_law
