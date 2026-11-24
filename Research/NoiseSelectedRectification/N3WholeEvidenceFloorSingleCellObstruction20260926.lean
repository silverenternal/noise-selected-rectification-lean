import Mathlib.Data.Real.Basic

/-!
# Whole evidence floor does not imply a single-cell denominator floor

Even with nonnegative cell contributions and a positive whole-region floor,
one selected cell may carry zero denominator mass.  This finite countermodel
isolates the missing cellwise positivity/limit premise in the N3 ratio caller.
-/
namespace VPSP.N3WholeEvidenceFloorSingleCellObstruction20260926

/- A two-cell aggregate has floor one, while the first cell has denominator
zero.  Thus an aggregate evidence floor cannot by itself supply a per-cell
denominator floor. -/
theorem whole_floor_does_not_imply_single_cell_floor :
    ∃ (d : Bool → ℝ),
      (0 ≤ d false) ∧ (0 ≤ d true) ∧
      (1 ≤ d false + d true) ∧ d false = 0 := by
  refine ⟨fun b => if b then 1 else 0, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp

end VPSP.N3WholeEvidenceFloorSingleCellObstruction20260926

#print axioms VPSP.N3WholeEvidenceFloorSingleCellObstruction20260926.whole_floor_does_not_imply_single_cell_floor
