import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Measurable physical section pullback

This atom isolates the measurable part of the physical-base/coarea interface.
If an ambient product subcell is Borel and a chosen physical section is given
by a measurable graph `y ↦ (s y, y)`, then its pullback is Borel.  The theorem
does not assert that an NSR-S allocation admits such a section; that geometric
certificate remains an explicit upstream obligation.
-/

namespace VPSP.G1_2MeasurablePhysicalSectionPullback20260918

open Set MeasureTheory

noncomputable section

theorem measurableSet_graphPullback_of_measurable
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B : Set (X × Y)} (hB : MeasurableSet B)
    (sectionMap : Y → X) (hsection : Measurable sectionMap) :
    MeasurableSet {y : Y | (sectionMap y, y) ∈ B} := by
  have hgraph : Measurable (fun y : Y => (sectionMap y, y)) :=
    Measurable.prod hsection measurable_id
  exact hB.preimage hgraph

theorem measurableSet_graphPullback_of_continuous
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {B : Set (X × Y)} (hB : MeasurableSet B)
    (sectionMap : Y → X) (hsection : Continuous sectionMap) :
    MeasurableSet {y : Y | (sectionMap y, y) ∈ B} := by
  exact measurableSet_graphPullback_of_measurable hB sectionMap hsection.measurable

end
end VPSP.G1_2MeasurablePhysicalSectionPullback20260918

#print axioms VPSP.G1_2MeasurablePhysicalSectionPullback20260918.measurableSet_graphPullback_of_measurable
#print axioms VPSP.G1_2MeasurablePhysicalSectionPullback20260918.measurableSet_graphPullback_of_continuous
