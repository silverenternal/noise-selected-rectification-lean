import Research.NoiseSelectedRectification.P1AllocationTracePartition

/-!
# Physical base-cell traces for a disjoint stratified atlas

An allocated tube construction must not merely *name* its normal traces.  If
the base cells are already physically disjoint (for example after a
least-index allocation on the tagged clean fibre), their traces are the
indicator functions of those cells.  This file derives the concrete
`BaseTracePartition` required by the posterior-law theorem from that fact.

The result does not claim that an arbitrary overlapping nonlinear tube atlas
has such a base allocation.  It supplies the exact reusable bridge once a
physical Borel allocation and its a.e. cover have been proved.
-/

namespace VPSP.P1DisjointBaseCellTrace

open Filter MeasureTheory Set
open scoped BigOperators
open VPSP.P1AllocationTracePartition

noncomputable section

/-- A literal countable, Borel, pairwise-disjoint allocation of a base
measure space.  The cover is only required almost everywhere, exactly as is
appropriate for the Hausdorff base measure in a coarea calculation. -/
structure DisjointBaseCellCover {S : Type*} [MeasurableSpace S] (mu : Measure S) where
  cell : ℕ → Set S
  cell_measurable : ∀ i, MeasurableSet (cell i)
  cell_pairwise_disjoint : Pairwise (Function.onFun Disjoint cell)
  cover_ae : ∀ᵐ s ∂mu, s ∈ ⋃ i, cell i

namespace DisjointBaseCellCover

variable {S : Type*} [MeasurableSpace S] {mu : Measure S}

/-- The normal trace induced by a physically allocated base cell. -/
def trace (cover : DisjointBaseCellCover mu) (i : ℕ) : S → ℝ :=
  (cover.cell i).indicator fun _ => 1

theorem trace_measurable (cover : DisjointBaseCellCover mu) (i : ℕ) :
    Measurable (cover.trace i) :=
  Measurable.indicator measurable_const (cover.cell_measurable i)

theorem trace_nonneg (cover : DisjointBaseCellCover mu) (i : ℕ) (s : S) :
    0 ≤ cover.trace i s := by
  by_cases hs : s ∈ cover.cell i <;> simp [trace, hs]

/-- At every point of the allocated cover there is exactly one active trace.
This is the pointwise fact behind the required trace sum, rather than a
separate summability assumption. -/
theorem hasSum_trace_eq_one_of_mem_iUnion
    (cover : DisjointBaseCellCover mu) {s : S} (hs : s ∈ ⋃ i, cover.cell i) :
    HasSum (fun i => cover.trace i s) 1 := by
  rcases Set.mem_iUnion.mp hs with ⟨i, hsi⟩
  have hnot : ∀ j : ℕ, j ≠ i → s ∉ cover.cell j := by
    intro j hji hsj
    exact Set.disjoint_left.mp (cover.cell_pairwise_disjoint hji) hsj hsi
  have hfun : (fun j => cover.trace j s) = fun j => if j = i then 1 else 0 := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [trace, hsi]
    · simp [trace, hji, hnot j hji]
  rw [hfun]
  exact hasSum_ite_eq i 1

/-- The physical indicator traces form the exact base partition needed for
the stratified posterior law.  Its sum-one property is derived from actual
cell coverage and pairwise disjointness. -/
def toBaseTracePartition (cover : DisjointBaseCellCover mu) : BaseTracePartition mu where
  trace := cover.trace
  trace_measurable := cover.trace_measurable
  trace_nonneg := Filter.Eventually.of_forall fun s i => cover.trace_nonneg i s
  traceHasSumOne := by
    filter_upwards [cover.cover_ae] with s hs
    exact cover.hasSum_trace_eq_one_of_mem_iUnion hs

/-- The generic integral reassembly now has a physical base-cell form with
no caller-supplied trace family. -/
theorem tsum_integral_cell_indicator_mul_eq_integral
    (cover : DisjointBaseCellCover mu) (g : S → ℝ) (hg : Integrable g mu) :
    (∑' i : ℕ, ∫ s, cover.trace i s * g s ∂mu) = ∫ s, g s ∂mu :=
  (cover.toBaseTracePartition.tsum_integral_trace_mul_eq_integral g hg)

end DisjointBaseCellCover

end

end VPSP.P1DisjointBaseCellTrace

#print axioms VPSP.P1DisjointBaseCellTrace.DisjointBaseCellCover.hasSum_trace_eq_one_of_mem_iUnion
#print axioms VPSP.P1DisjointBaseCellTrace.DisjointBaseCellCover.toBaseTracePartition
#print axioms VPSP.P1DisjointBaseCellTrace.DisjointBaseCellCover.tsum_integral_cell_indicator_mul_eq_integral
