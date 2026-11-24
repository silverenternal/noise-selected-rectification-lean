import Research.NoiseSelectedRectification.G2_3TailMeasureFromHeadDomination20260919

/-!
# Exact minimal tail-decomposition criterion for G2-3

For a finite head measure, existence of any nonnegative measure remainder is
equivalent to domination of the head by the full law.  This packages the
minimal missing NSR-S condition as an iff rather than an informal slogan.
-/

namespace VPSP.G2_3TailDecompositionIffHeadDomination20260919

open MeasureTheory Set
open VPSP.G2_3TailMeasureFromHeadDomination20260919

noncomputable section

theorem exists_tail_decomposition_iff_head_le_law
    {X : Type*} [MeasurableSpace X]
    (law head : Measure X) [IsFiniteMeasure head] :
    (∃ tail : Measure X, tail + head = law) ↔ head ≤ law := by
  constructor
  · rintro ⟨tail, htail⟩
    rw [← htail]
    simpa [add_comm] using (Measure.le_add_right (μ := head) (ν := head)
      (ν' := tail) le_rfl)
  · intro hle
    obtain ⟨tail, htail, _⟩ :=
      exists_tailMeasure_of_finite_head_le_law law head hle
    exact ⟨tail, htail⟩

end
end VPSP.G2_3TailDecompositionIffHeadDomination20260919

#print axioms VPSP.G2_3TailDecompositionIffHeadDomination20260919.exists_tail_decomposition_iff_head_le_law
