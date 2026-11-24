import Mathlib.MeasureTheory.Measure.Restrict
import Research.NoiseSelectedRectification.P2NSRSFibreSkeleton

/-!
# Rank-stratified Hausdorff-area assembly

A literal zero fibre with components of different tangent dimensions has no
single Hausdorff dimension that records every component.  This module provides
the correct countable alternative: retain one Hausdorff measure for each rank
stratum and aggregate the resulting nonnegative masses only afterwards.

It is deliberately generic.  A geometric caller must separately prove that
its derivative-rank fibres are Borel and supply their disjoint local cells.
-/

namespace VPSP.P2NSRSRankStratifiedHausdorffAreaAssembly20260921

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The dimension-indexed Hausdorff mass of a family of rank strata.  This is
not a replacement for one fixed-dimensional Hausdorff measure: it deliberately
keeps each stratum at its own intrinsic dimension. -/
def rankStratifiedHausdorffMass {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (rankStratum : ℕ → Set X) : ℝ≥0∞ :=
  ∑' n, Measure.euclideanHausdorffMeasure n (rankStratum n)

/-- A Borel, pairwise-disjoint local cover reassembles the Hausdorff mass of
one prescribed rank stratum. -/
theorem hausdorffMeasure_rankStratum_eq_tsum_of_local_area
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (rankStratum : ℕ → Set X) (cell : ℕ → ℕ → Set X)
    (localArea : ℕ → ℕ → ℝ≥0∞)
    (hcell : ∀ n i, MeasurableSet (cell n i))
    (hdisjoint : ∀ n, Pairwise (Function.onFun Disjoint (cell n)))
    (hsub : ∀ n i, cell n i ⊆ rankStratum n)
    (hcover : ∀ n, rankStratum n ⊆ ⋃ i, cell n i)
    (hlocal : ∀ n i,
      Measure.euclideanHausdorffMeasure n (cell n i) = localArea n i) :
    ∀ n, Measure.euclideanHausdorffMeasure n (rankStratum n) =
      ∑' i, localArea n i := by
  intro n
  have hEq : rankStratum n = ⋃ i, cell n i := by
    apply Subset.antisymm (hcover n)
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨i, hzi⟩
    exact hsub n i hzi
  rw [hEq, measure_iUnion (hdisjoint n) (hcell n)]
  simp_rw [hlocal n]

/-- Rank-by-rank local area identities reassemble the stratified mass into a
nonnegative double series.  No equality with a single `H^n` is claimed. -/
theorem rankStratifiedHausdorffMass_eq_tsum_tsum_of_local_area
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (rankStratum : ℕ → Set X) (cell : ℕ → ℕ → Set X)
    (localArea : ℕ → ℕ → ℝ≥0∞)
    (hcell : ∀ n i, MeasurableSet (cell n i))
    (hdisjoint : ∀ n, Pairwise (Function.onFun Disjoint (cell n)))
    (hsub : ∀ n i, cell n i ⊆ rankStratum n)
    (hcover : ∀ n, rankStratum n ⊆ ⋃ i, cell n i)
    (hlocal : ∀ n i,
      Measure.euclideanHausdorffMeasure n (cell n i) = localArea n i) :
    rankStratifiedHausdorffMass rankStratum = ∑' n, ∑' i, localArea n i := by
  unfold rankStratifiedHausdorffMass
  simp_rw [hausdorffMeasure_rankStratum_eq_tsum_of_local_area
    rankStratum cell localArea hcell hdisjoint hsub hcover hlocal]

end
end VPSP.P2NSRSRankStratifiedHausdorffAreaAssembly20260921

#print axioms VPSP.P2NSRSRankStratifiedHausdorffAreaAssembly20260921.hausdorffMeasure_rankStratum_eq_tsum_of_local_area
#print axioms VPSP.P2NSRSRankStratifiedHausdorffAreaAssembly20260921.rankStratifiedHausdorffMass_eq_tsum_tsum_of_local_area
