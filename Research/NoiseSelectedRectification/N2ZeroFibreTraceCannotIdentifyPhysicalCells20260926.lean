import Research.NoiseSelectedRectification.P2NSRSCountableOwnershipCover

/-!
# Zero-fibre traces do not identify off-fibre allocated cells

The N1 allocation controls exact-fibre traces, whereas the N2 near-level
allocation is disjointified in the ambient space.  Even open covers with the
same union and identical traces on the zero fibre at every index can assign
different off-fibre points to their first physical cell.
-/

namespace VPSP.N2ZeroFibreTraceCannotIdentifyPhysicalCells20260926

open Set Metric
open VPSP.P2NSRSCountableOwnershipCover

/-- Disjointification does preserve source data restricted to a fixed fibre.
This is exactly the information available from a zero-slice allocation. -/
theorem disjointified_trace_eq_of_source_traces_eq
    {X : Type*} (U V : ℕ → Set X) (Z : Set X)
    (htrace : ∀ n, U n ∩ Z = V n ∩ Z) (n : ℕ) :
    disjointifyCover U n ∩ Z = disjointifyCover V n ∩ Z := by
  ext x
  by_cases hx : x ∈ Z
  · have hsource (i : ℕ) : x ∈ U i ↔ x ∈ V i := by
      have h := congrArg (fun S : Set X => x ∈ S) (htrace i)
      simpa [hx] using h
    simp [disjointifyCover, hx, hsource]
  · simp [hx]

private def smallSource (n : ℕ) : Set ℝ :=
  if n = 0 then ball 0 1 else univ

private def largeSource (n : ℕ) : Set ℝ :=
  if n = 0 then ball 0 2 else univ

private theorem smallSource_open (n : ℕ) : IsOpen (smallSource n) := by
  by_cases hn : n = 0 <;> simp [smallSource, hn, isOpen_ball]

private theorem largeSource_open (n : ℕ) : IsOpen (largeSource n) := by
  by_cases hn : n = 0 <;> simp [largeSource, hn, isOpen_ball]

/-- Both source families induce the same fibre trace at every index. -/
theorem source_zeroFibre_traces_eq (n : ℕ) :
    smallSource n ∩ ({0} : Set ℝ) = largeSource n ∩ ({0} : Set ℝ) := by
  by_cases hn : n = 0
  · subst n
    ext x
    simp [smallSource, largeSource, mem_ball]
  · simp [smallSource, largeSource, hn]

/-- The two allocations still have identical exact-fibre cells. -/
theorem allocated_zeroFibre_traces_eq (n : ℕ) :
    disjointifyCover smallSource n ∩ ({0} : Set ℝ) =
      disjointifyCover largeSource n ∩ ({0} : Set ℝ) :=
  disjointified_trace_eq_of_source_traces_eq
    smallSource largeSource {0} source_zeroFibre_traces_eq n

/-- Both ambient covers have the same full union. -/
theorem source_unions_eq :
    (⋃ n, smallSource n) = (⋃ n, largeSource n) := by
  have hsmall : (⋃ n, smallSource n) = (univ : Set ℝ) := by
    exact eq_univ_iff_forall.mpr fun x => mem_iUnion.mpr ⟨1, by simp [smallSource]⟩
  have hlarge : (⋃ n, largeSource n) = (univ : Set ℝ) := by
    exact eq_univ_iff_forall.mpr fun x => mem_iUnion.mpr ⟨1, by simp [largeSource]⟩
  rw [hsmall, hlarge]

/-- The first allocated physical cells nonetheless disagree at an off-fibre
point.  Thus trace-level allocation evidence cannot identify the N2 physical
cells, even when both covers are open and cover exactly the same region. -/
theorem disjointified_physical_cells_differ :
    disjointifyCover smallSource 0 ≠ disjointifyCover largeSource 0 := by
  intro h
  have hlarge : (3 / 2 : ℝ) ∈ disjointifyCover largeSource 0 := by
    simp [disjointifyCover, largeSource, mem_ball]
    norm_num
  have hsmall : (3 / 2 : ℝ) ∉ disjointifyCover smallSource 0 := by
    simp [disjointifyCover, smallSource, mem_ball]
    norm_num
  exact hsmall (h ▸ hlarge)

end VPSP.N2ZeroFibreTraceCannotIdentifyPhysicalCells20260926

#print axioms VPSP.N2ZeroFibreTraceCannotIdentifyPhysicalCells20260926.source_zeroFibre_traces_eq
#print axioms VPSP.N2ZeroFibreTraceCannotIdentifyPhysicalCells20260926.allocated_zeroFibre_traces_eq
#print axioms VPSP.N2ZeroFibreTraceCannotIdentifyPhysicalCells20260926.source_unions_eq
#print axioms VPSP.N2ZeroFibreTraceCannotIdentifyPhysicalCells20260926.disjointified_physical_cells_differ
