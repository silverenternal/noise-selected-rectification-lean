import Research.NoiseSelectedRectification.G2_3MinimalConditionalBLReassembly20260919
import Mathlib.MeasureTheory.Measure.Sub

/-!
# Minimal measure-theoretic tail construction for G2-3

At one parameter value, finite head-measure domination is sufficient to
construct the missing nonnegative tail measure by measure subtraction.  This
isolates a concrete route for an NSR-S decomposition proof: establish
`head ≤ law` and finiteness of the head.
-/

namespace VPSP.G2_3TailMeasureFromHeadDomination20260919

open MeasureTheory Set

noncomputable section

theorem exists_tailMeasure_of_finite_head_le_law
    {X : Type*} [MeasurableSpace X]
    (law head : Measure X) [IsFiniteMeasure head]
    (hle : head ≤ law) :
    ∃ tail : Measure X, tail + head = law ∧ tail = law - head := by
  refine ⟨law - head, ?_, rfl⟩
  exact Measure.sub_add_cancel_of_le hle

end
end VPSP.G2_3TailMeasureFromHeadDomination20260919

#print axioms VPSP.G2_3TailMeasureFromHeadDomination20260919.exists_tailMeasure_of_finite_head_le_law
