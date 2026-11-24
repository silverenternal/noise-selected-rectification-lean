import Research.NoiseSelectedRectification.N2SourcePhysicalAbsoluteContinuityNecessary20260926

/-!
# Cellwise form of the source/physical absolute-continuity gate

The global nullity gate can be consumed on each physical allocation cell by
restricting both measures to that cell.  This file records the exact converse
as well: a family of restricted certificates is sufficient only when it
includes the whole-space cell.  No Hausdorff, COV, or chart transport is
inferred.
-/
namespace VPSP.N2SourcePhysicalAbsoluteContinuityRestriction20260926

open Set MeasureTheory

/-- Absolute continuity is preserved by restricting source and physical
measures to any cell.  This is the local null-set gate needed before a
source-side `G_q` estimate can be transported cell by cell. -/
theorem absolutelyContinuous_restrict_cell
    {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} (hνμ : ν ≪ μ) (cell : Set X) :
    ν.restrict cell ≪ μ.restrict cell := by
  exact hνμ.restrict cell

/-- Global source-to-physical absolute continuity is equivalent to having the
same nullity certificate on every restricted cell.  The reverse direction
uses the whole-space cell, so a proper-cell family alone cannot certify the
global gate. -/
theorem absolutelyContinuous_iff_all_restricted_cells
    {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) :
    ν ≪ μ ↔ ∀ cell : Set X, ν.restrict cell ≪ μ.restrict cell := by
  constructor
  · intro hνμ cell
    exact hνμ.restrict cell
  · intro hcells
    have huniv := hcells (Set.univ : Set X)
    simpa using huniv

/-- Restricted nullity is therefore transported on each physical cell. -/
theorem restricted_source_null_implies_physical_null
    {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} (hνμ : ν ≪ μ) (cell s : Set X)
    (hs : μ.restrict cell s = 0) :
    ν.restrict cell s = 0 := by
  exact (absolutelyContinuous_restrict_cell hνμ cell) hs


/-- A restricted certificate on an arbitrary single cell is insufficient: the
empty cell is vacuous even when the global physical measure charges a source-null
set.  The whole-space member in the preceding equivalence is therefore a real
logical requirement. -/
theorem empty_cell_restriction_does_not_imply_global_absoluteContinuity :
    (Measure.dirac (0 : ℝ)).restrict (∅ : Set ℝ) ≪
        (0 : Measure ℝ).restrict (∅ : Set ℝ) ∧
      ¬ (Measure.dirac (0 : ℝ) : Measure ℝ) ≪ (0 : Measure ℝ) := by
  constructor
  · simp
  · intro h
    have hz := h (s := ({0} : Set ℝ)) (by simp)
    simpa using hz

end VPSP.N2SourcePhysicalAbsoluteContinuityRestriction20260926

#print axioms VPSP.N2SourcePhysicalAbsoluteContinuityRestriction20260926.absolutelyContinuous_restrict_cell
#print axioms VPSP.N2SourcePhysicalAbsoluteContinuityRestriction20260926.absolutelyContinuous_iff_all_restricted_cells
#print axioms VPSP.N2SourcePhysicalAbsoluteContinuityRestriction20260926.restricted_source_null_implies_physical_null
#print axioms VPSP.N2SourcePhysicalAbsoluteContinuityRestriction20260926.empty_cell_restriction_does_not_imply_global_absoluteContinuity
