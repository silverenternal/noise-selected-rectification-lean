import Research.NoiseSelectedRectification.G2_3TailMeasureFromHeadDomination20260919

/-!
# G2-3 tail-mass normalization bridge

Under the minimal finite-head domination contract, the total tail mass is the
measure-theoretic remainder of the full and head masses.  This is the exact
normalization identity needed when a posterior head is known to carry nearly
all total mass.
-/

namespace VPSP.G2_3TailMassNormalizationBridge20260919

open MeasureTheory Set

noncomputable section

theorem tailMeasure_univ_eq_law_univ_sub_head_univ
    {X : Type*} [MeasurableSpace X]
    (law head : Measure X) [IsFiniteMeasure head]
    (hle : head ≤ law) :
    (law - head) Set.univ = law Set.univ - head Set.univ := by
  exact Measure.sub_apply MeasurableSet.univ hle

theorem tailMeasure_univ_eq_one_sub_head_univ_of_probability
    {X : Type*} [MeasurableSpace X]
    (law head : Measure X) [IsFiniteMeasure head]
    (hle : head ≤ law) (hlaw_probability : law Set.univ = 1) :
    (law - head) Set.univ = 1 - head Set.univ := by
  rw [tailMeasure_univ_eq_law_univ_sub_head_univ law head hle,
    hlaw_probability]

end
end VPSP.G2_3TailMassNormalizationBridge20260919

#print axioms VPSP.G2_3TailMassNormalizationBridge20260919.tailMeasure_univ_eq_law_univ_sub_head_univ
