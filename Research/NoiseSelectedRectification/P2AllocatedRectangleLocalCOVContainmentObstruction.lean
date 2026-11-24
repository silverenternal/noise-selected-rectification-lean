import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Local-COV containment obstruction for allocated product rectangles

The actual physical rectangle theorem proves containment in the Euclidean
chart target and agreement of its inverse with the chart inverse.  The owned
footprint interface instead requires containment in a selected
`localCOVCellSource`.  This finite model shows that target containment alone
does not imply that source containment, even when the inverse is literally the
identity.
-/

namespace VPSP.P2AllocatedRectangleLocalCOVContainmentObstruction

open Set

noncomputable section

def chartTarget : Set ℝ := Ioo (-2) 2
def ownedSource : Set ℝ := Ioo (-1) 1
def rectangle : Set ℝ := Ioo 0 2
def inverse : ℝ → ℝ := id

theorem rectangle_subset_chartTarget : rectangle ⊆ chartTarget := by
  intro z hz
  constructor <;> linarith [hz.1, hz.2]

theorem inverse_agrees_with_chart_inverse : ∀ z ∈ rectangle, inverse z = z := by
  intro z hz
  rfl

theorem rectangle_not_subset_ownedSource : ¬ rectangle ⊆ ownedSource := by
  intro h
  have hz := h (show (3 / 2 : ℝ) ∈ rectangle by norm_num [rectangle])
  norm_num [ownedSource] at hz

theorem target_and_inverse_data_do_not_force_owned_source_containment :
    ¬ (rectangle ⊆ chartTarget ∧
      (∀ z ∈ rectangle, inverse z = z) → rectangle ⊆ ownedSource) := by
  intro h
  exact rectangle_not_subset_ownedSource (h
    ⟨rectangle_subset_chartTarget, inverse_agrees_with_chart_inverse⟩)

end
end VPSP.P2AllocatedRectangleLocalCOVContainmentObstruction

#print axioms VPSP.P2AllocatedRectangleLocalCOVContainmentObstruction.rectangle_subset_chartTarget
#print axioms VPSP.P2AllocatedRectangleLocalCOVContainmentObstruction.inverse_agrees_with_chart_inverse
#print axioms VPSP.P2AllocatedRectangleLocalCOVContainmentObstruction.rectangle_not_subset_ownedSource
#print axioms VPSP.P2AllocatedRectangleLocalCOVContainmentObstruction.target_and_inverse_data_do_not_force_owned_source_containment
