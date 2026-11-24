import Research.NoiseSelectedRectification.G2_3TailMassNormalizationBridge20260919
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# G2-3 actual restricted-head tail construction

When the finite head is literally the law restricted to a measurable selected
region, domination is automatic.  This is the concrete measure-theoretic atom
needed before an NSR-S geometric argument can identify its finite head with an
actual allocated region.
-/

namespace VPSP.G2_3ActualRestrictedHeadTail20260919

open MeasureTheory Set

noncomputable section

theorem restricted_head_le_law
    {X : Type*} [MeasurableSpace X]
    (law : Measure X) (A : Set X) : law.restrict A ≤ law := by
  exact Measure.restrict_le_self

theorem restricted_head_tail_reassembly
    {X : Type*} [MeasurableSpace X]
    (law : Measure X) (A : Set X) (hA : MeasurableSet A) :
    law.restrict Aᶜ + law.restrict A = law := by
  exact Measure.restrict_compl_add_restrict hA

theorem restricted_head_tail_exact
    {X : Type*} [MeasurableSpace X]
    (law : Measure X) (A : Set X) (hA : MeasurableSet A) :
    ∃ tail : Measure X,
      tail + law.restrict A = law ∧ tail = law.restrict Aᶜ := by
  refine ⟨law.restrict Aᶜ, ?_, rfl⟩
  exact restricted_head_tail_reassembly law A hA

theorem restricted_head_tail_mass_identity
    {X : Type*} [MeasurableSpace X]
    (law : Measure X) [IsFiniteMeasure law]
    (A : Set X) (hA : MeasurableSet A) :
    (law.restrict Aᶜ) Set.univ = law Set.univ - (law.restrict A) Set.univ := by
  have h := congrArg (fun μ : Measure X => μ Set.univ)
    (restricted_head_tail_reassembly law A hA)
  simp only [Measure.coe_add, Pi.add_apply] at h
  exact ENNReal.eq_sub_of_add_eq'
    (MeasureTheory.measure_ne_top law Set.univ) h

end
end VPSP.G2_3ActualRestrictedHeadTail20260919

#print axioms VPSP.G2_3ActualRestrictedHeadTail20260919.restricted_head_le_law
#print axioms VPSP.G2_3ActualRestrictedHeadTail20260919.restricted_head_tail_reassembly
#print axioms VPSP.G2_3ActualRestrictedHeadTail20260919.restricted_head_tail_exact
#print axioms VPSP.G2_3ActualRestrictedHeadTail20260919.restricted_head_tail_mass_identity
