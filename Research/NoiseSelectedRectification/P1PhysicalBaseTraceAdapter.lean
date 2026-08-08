import Research.NoiseSelectedRectification.P1ActualEnergyAtlasReassembly
import Research.NoiseSelectedRectification.P1DisjointBaseCellTrace

/-!
# From an overlapping measurable atlas to physical posterior base traces

The posterior-law assembly needs a partition of the clean fibre's base
measure.  An overlapping chart cover must therefore be allocated *before*
the `pi / J` terms are reassembled.  This file makes that allocation
canonical: it uses the already-certified least-index cells of an arbitrary
countable measurable atlas and turns their literal indicator functions into
the base trace partition.

The only remaining input is an a.e. cover for the relevant base measure.
That is a geometric statement about the chosen clean-fibre atlas, not a
summability or a partition-of-unity hypothesis.  Once it is established,
neither a free trace family nor an overlap multiplicity appears in the law
assembly.
-/

namespace VPSP.P1PhysicalBaseTraceAdapter

open Filter MeasureTheory Set
open scoped BigOperators
open VPSP.P1ActualEnergyAtlasReassembly
open VPSP.P1DisjointBaseCellTrace

noncomputable section

variable {S : Type*} [MeasurableSpace S] {mu : Measure S}

/-- The actual base cells owned by the least chart index.  This is not a
soft partition: every point belonging to several charts is assigned to one
literal Borel cell. -/
def leastIndexBaseCell (atlas : ℕ → Set S) : ℕ → Set S :=
  allocatedAtlasCell atlas

theorem leastIndexBaseCell_measurable (atlas : ℕ → Set S)
    (hatlas : ∀ i, MeasurableSet (atlas i)) (i : ℕ) :
    MeasurableSet (leastIndexBaseCell atlas i) :=
  measurableSet_allocatedAtlasCell atlas hatlas i

omit [MeasurableSpace S] in
theorem leastIndexBaseCell_pairwise_disjoint (atlas : ℕ → Set S) :
    Pairwise (Function.onFun Disjoint (leastIndexBaseCell atlas)) :=
  allocatedAtlasCell_pairwise_disjoint atlas

omit [MeasurableSpace S] in
theorem iUnion_leastIndexBaseCell_eq_atlasUnion (atlas : ℕ → Set S) :
    (⋃ i, leastIndexBaseCell atlas i) = atlasUnion atlas :=
  iUnion_allocatedAtlasCell_eq_atlasUnion atlas

/-- A countable atlas that covers the base measure a.e. produces a concrete
`DisjointBaseCellCover`; the trace partition can then be derived without
adding coefficients by hand. -/
def baseCellCoverOfAtlas (atlas : ℕ → Set S)
    (hatlas : ∀ i, MeasurableSet (atlas i))
    (hcover : ∀ᵐ s ∂mu, s ∈ atlasUnion atlas) :
    DisjointBaseCellCover mu where
  cell := leastIndexBaseCell atlas
  cell_measurable := leastIndexBaseCell_measurable atlas hatlas
  cell_pairwise_disjoint := leastIndexBaseCell_pairwise_disjoint atlas
  cover_ae := by
    rw [iUnion_leastIndexBaseCell_eq_atlasUnion]
    exact hcover

/-- The exact trace-sum identity resulting from a physically overlapping
atlas, now discharged by least-index allocation. -/
theorem atlas_indicator_traces_hasSum_one_ae (atlas : ℕ → Set S)
    (hatlas : ∀ i, MeasurableSet (atlas i))
    (hcover : ∀ᵐ s ∂mu, s ∈ atlasUnion atlas) :
    ∀ᵐ s ∂mu, HasSum
      (fun i => (baseCellCoverOfAtlas (mu := mu) atlas hatlas hcover).trace i s) 1 :=
  (baseCellCoverOfAtlas (mu := mu) atlas hatlas hcover).cover_ae.mono fun _ hs =>
    (baseCellCoverOfAtlas (mu := mu) atlas hatlas hcover).hasSum_trace_eq_one_of_mem_iUnion hs

/-- The posterior-law base partition obtained from real atlas ownership.
This is the object supplied to the countable `pi / J` reassembly theorem. -/
def baseTracePartitionOfAtlas (atlas : ℕ → Set S)
    (hatlas : ∀ i, MeasurableSet (atlas i))
    (hcover : ∀ᵐ s ∂mu, s ∈ atlasUnion atlas) :
    VPSP.P1AllocationTracePartition.BaseTracePartition mu :=
  (baseCellCoverOfAtlas (mu := mu) atlas hatlas hcover).toBaseTracePartition

/-- Direct coefficient reassembly for a physically overlapping atlas.  This
is the public O2-facing endpoint: once the nonlinear clean-fibre geometry
has produced Borel chart domains covering the base measure a.e., least-index
allocation supplies the trace partition and the exact integral reassembly.

No separate partition-of-unity, summable signed trace family, or overlap
renormalization is accepted by this theorem.  Any overlap is resolved by the
literal atlas cells before the `pi / J` coefficients are integrated. -/
theorem atlas_tsum_integral_trace_mul_eq_integral (atlas : ℕ → Set S)
    (hatlas : ∀ i, MeasurableSet (atlas i))
    (hcover : ∀ᵐ s ∂mu, s ∈ atlasUnion atlas)
    (g : S → ℝ) (hg : Integrable g mu) :
    (∑' i : ℕ, ∫ s,
      (baseCellCoverOfAtlas (mu := mu) atlas hatlas hcover).trace i s * g s ∂mu) =
      ∫ s, g s ∂mu :=
  (baseCellCoverOfAtlas (mu := mu) atlas hatlas hcover).tsum_integral_cell_indicator_mul_eq_integral
    g hg

/-- Equivalent statement using the exported trace-partition object.  This is
useful for later posterior-law adapters that want a `BaseTracePartition`
handle and an exact scalar coefficient identity from the same atlas cover. -/
theorem atlas_baseTracePartition_tsum_integral_eq_integral (atlas : ℕ → Set S)
    (hatlas : ∀ i, MeasurableSet (atlas i))
    (hcover : ∀ᵐ s ∂mu, s ∈ atlasUnion atlas)
    (g : S → ℝ) (hg : Integrable g mu) :
    (∑' i : ℕ, ∫ s,
      (baseTracePartitionOfAtlas (mu := mu) atlas hatlas hcover).trace i s * g s ∂mu) =
      ∫ s, g s ∂mu :=
  (baseTracePartitionOfAtlas (mu := mu) atlas hatlas hcover).tsum_integral_trace_mul_eq_integral
    g hg

end

end VPSP.P1PhysicalBaseTraceAdapter

#print axioms VPSP.P1PhysicalBaseTraceAdapter.baseCellCoverOfAtlas
#print axioms VPSP.P1PhysicalBaseTraceAdapter.atlas_indicator_traces_hasSum_one_ae
#print axioms VPSP.P1PhysicalBaseTraceAdapter.baseTracePartitionOfAtlas
#print axioms VPSP.P1PhysicalBaseTraceAdapter.atlas_tsum_integral_trace_mul_eq_integral
#print axioms VPSP.P1PhysicalBaseTraceAdapter.atlas_baseTracePartition_tsum_integral_eq_integral
