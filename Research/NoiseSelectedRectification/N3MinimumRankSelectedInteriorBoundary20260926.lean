import Research.NoiseSelectedRectification.N3CanonicalFirstSourceZeroIncidence20260926
import Research.NoiseSelectedRectification.P2NSRSPositiveWitnessOwnership
import Research.NoiseSelectedRectification.P2NSRSPeriodicSheetDerivative

/-!
# A boundary obstruction for a prescribed zero-rank component

The source-centre argument certifies one interior zero point, but does not
prescribe its normal rank. A later component contained in the boundary of the
first source can be allocated pointwise without having any point interior to
an allocated cell. The abstract theorem below applies directly to the literal
`disjointifyCover` used by the canonical allocation; the real-ball instance
shows that coverage and source-centre incidence do not remove the obstruction.
-/

namespace VPSP.N3MinimumRankSelectedInteriorBoundary20260926

open Set Topology Metric
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicSheetDerivative
open VPSP.P1PeriodicMixedCodimensionWitness

/-- Any point on the first source's closure is excluded from the interior of
every later least-index allocated cell. -/
theorem not_mem_later_cell_interior_of_mem_first_source_closure
    {X : Type*} [TopologicalSpace X]
    (U : ℕ → Set X) {x : X}
    (hx : x ∈ closure (U 0)) {n : ℕ} (hn : 0 < n) :
    x ∉ interior (disjointifyCover U n) := by
  intro hinner
  have hnhds : disjointifyCover U n ∈ 𝓝 x :=
    mem_interior_iff_mem_nhds.mp hinner
  obtain ⟨y, hycell, hyfirst⟩ :=
    (mem_closure_iff_nhds.mp hx) _ hnhds
  exact hycell.2 (Set.mem_iUnion.mpr
    ⟨0, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hn, hyfirst⟩⟩)

/-- If a component is contained in the boundary of the first source, no
point of that component is interior to any least-index cell. -/
theorem no_interior_cell_on_first_source_boundary
    {X : Type*} [TopologicalSpace X]
    (U : ℕ → Set X) (S : Set X)
    (hboundary : S ⊆ closure (U 0) \ U 0) :
    ∀ x ∈ S, ∀ n : ℕ, x ∉ interior (disjointifyCover U n) := by
  intro x hx n
  have h := hboundary hx
  rcases n with _ | n
  · intro hinner
    exact h.2 (interior_subset hinner).1
  · exact not_mem_later_cell_interior_of_mem_first_source_closure U h.1 (Nat.zero_lt_succ n)

/-- Exact specialization to the promoted NSR-S allocation. A zero point
touching the first source's boundary cannot be made interior by any later
least-index cell, regardless of its rank. -/
theorem canonical_no_later_cell_interior_of_first_source_closure
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    {x : NSRSAmbient d}
    (hx : x ∈ closure (nearLevelCanonicalAllocationSource
      data hclean howner hnonescape hne 0))
    {n : ℕ} (hn : 0 < n) :
    x ∉ interior (nearLevelCanonicalAllocatedCell
      data hclean howner hnonescape hne n) := by
  exact not_mem_later_cell_interior_of_mem_first_source_closure
    (nearLevelCanonicalAllocationSource data hclean howner hnonescape hne) hx hn

/-- Two genuine positive-radius open balls: the point `1` is in the second
source and its actual allocated cell, while lying on the first ball boundary.
Repeating the second ball afterwards gives a countable cover of this toy
two-point zero set. -/
def boundarySource (n : ℕ) : Set ℝ :=
  if n = 0 then ball 0 1 else ball 1 1

theorem boundarySource_open (n : ℕ) : IsOpen (boundarySource n) := by
  unfold boundarySource
  split <;> exact isOpen_ball

theorem one_mem_boundarySource_one : (1 : ℝ) ∈ boundarySource 1 := by
  simp [boundarySource, Metric.mem_ball]

theorem one_mem_boundarySource_one_cell :
    (1 : ℝ) ∈ disjointifyCover boundarySource 1 := by
  constructor
  · exact one_mem_boundarySource_one
  · simp [boundarySource, Metric.mem_ball]

theorem one_mem_first_source_boundary :
    (1 : ℝ) ∈ closure (boundarySource 0) \ boundarySource 0 := by
  constructor
  · change (1 : ℝ) ∈ closure (ball 0 1)
    rw [closure_ball 0 (by norm_num : (1 : ℝ) ≠ 0)]
    norm_num [Metric.mem_closedBall]
  · simp [boundarySource, Metric.mem_ball]

theorem one_no_selected_cell_interior (n : ℕ) :
    (1 : ℝ) ∉ interior (disjointifyCover boundarySource n) :=
  no_interior_cell_on_first_source_boundary boundarySource {1}
    (by intro x hx; simpa only [mem_singleton_iff] using
      hx.symm ▸ one_mem_first_source_boundary) 1 (by simp) n

/-- The registered clean periodic skeleton itself has different normal ranks
on its sheet and isolated zero-fibre branches. Thus a source centre selected
from an isolated branch need not carry the fibre's minimum rank. -/
theorem periodic_mixed_zero_rank_values :
    periodicNSRSSkeleton.normalRank (pairToPlane (periodicSheetPoint 0)) = 1 ∧
    periodicNSRSSkeleton.normalRank (pairToPlane (periodicIsolatedPoint 0)) = 2 := by
  constructor
  · exact finrank_periodicPlaneForward_fderiv_range_on_sheet 0
  · change Module.finrank ℝ
      (fderiv ℝ periodicPlaneForward
        (pairToPlane (periodicIsolatedPoint 0))).toLinearMap.range = 2
    rw [fderiv_periodicPlaneForward_range_eq_top_at_isolatedPoint 0]
    rw [finrank_top]
    exact finrank_euclideanSpace_fin

end VPSP.N3MinimumRankSelectedInteriorBoundary20260926

#print axioms VPSP.N3MinimumRankSelectedInteriorBoundary20260926.not_mem_later_cell_interior_of_mem_first_source_closure
#print axioms VPSP.N3MinimumRankSelectedInteriorBoundary20260926.no_interior_cell_on_first_source_boundary
#print axioms VPSP.N3MinimumRankSelectedInteriorBoundary20260926.canonical_no_later_cell_interior_of_first_source_closure
#print axioms VPSP.N3MinimumRankSelectedInteriorBoundary20260926.one_mem_boundarySource_one_cell
#print axioms VPSP.N3MinimumRankSelectedInteriorBoundary20260926.one_no_selected_cell_interior
#print axioms VPSP.N3MinimumRankSelectedInteriorBoundary20260926.periodic_mixed_zero_rank_values
