import Research.NoiseSelectedRectification.P2NSRSInverseImageSubcell20260925
import Research.NoiseSelectedRectification.P2NSRSCanonicalBorelSubcellCOV

/-!
# Consumer interface for inverse-realized source subcells

A disjointified source subcell can be consumed by the COV layer once the
caller supplies agreement of the physical inverse with the chart inverse on
that subcell's chart image.  This module packages the resulting measurable
source-set and integral identities.  The agreement hypothesis remains
explicit: disjointification alone does not provide it.
-/

namespace VPSP.P2NSRSInverseImageSubcellConsumer20260925

open MeasureTheory Set
open VPSP.P2NSRSInverseImageSubcell20260925

noncomputable section

/-- Inverse-realized chart images are exactly the source subcell.  Consequently
both measurability and ambient integrals over the inverse image reduce to the
original source subcell.  This is the consumer used by downstream tail
assembly: it avoids requiring a disjointified cell to be syntactically a
pre-existing chart image.
-/
theorem measurable_and_integralOn_inverse_chart_image_eq_sourceSubcell
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasureSpace X]
    (chart : OpenPartialHomeomorph X Y) (Xi : Y → X)
    (cell : Set X) (hcell : MeasurableSet cell)
    (hsub : cell ⊆ chart.source)
    (hagree : ∀ q ∈ chart '' cell, Xi q = chart.symm q)
    (g : X → ℝ) :
    MeasurableSet (Xi '' (chart '' cell)) ∧
      (∫ z in Xi '' (chart '' cell), g z) = ∫ z in cell, g z := by
  have heq : Xi '' (chart '' cell) = cell :=
    inverse_image_chart_image_eq_subcell chart Xi cell hsub hagree
  constructor
  · simpa [heq] using hcell
  · rw [heq]

/-- The same consumer with a bounded test factor.  It is convenient when a
scalar numerator/observable is carried through the source-subcell assembly.
-/
theorem measurable_and_integralOn_inverse_chart_image_eq_sourceSubcell_mul
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasureSpace X]
    (chart : OpenPartialHomeomorph X Y) (Xi : Y → X)
    (cell : Set X) (hcell : MeasurableSet cell)
    (hsub : cell ⊆ chart.source)
    (hagree : ∀ q ∈ chart '' cell, Xi q = chart.symm q)
    (g test : X → ℝ) :
    MeasurableSet (Xi '' (chart '' cell)) ∧
      (∫ z in Xi '' (chart '' cell), test z * g z) =
        ∫ z in cell, test z * g z := by
  have heq : Xi '' (chart '' cell) = cell :=
    inverse_image_chart_image_eq_subcell chart Xi cell hsub hagree
  constructor
  · simpa [heq] using hcell
  · rw [heq]

end
end VPSP.P2NSRSInverseImageSubcellConsumer20260925

#print axioms VPSP.P2NSRSInverseImageSubcellConsumer20260925.measurable_and_integralOn_inverse_chart_image_eq_sourceSubcell
#print axioms VPSP.P2NSRSInverseImageSubcellConsumer20260925.measurable_and_integralOn_inverse_chart_image_eq_sourceSubcell_mul
