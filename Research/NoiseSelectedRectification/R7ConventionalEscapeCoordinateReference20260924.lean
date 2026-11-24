import Research.NoiseSelectedRectification.R7TaggedCoordinateDensityInterface20260924

/-!
# R7 discrete-sign escape-coordinate reference middleware

This file defines only the measurable map from the established tagged
square/sign/normal coordinate to a discrete sign and real escape coordinate.
It deliberately supplies no marginal `withDensity` identity: that requires a
Fubini/disintegration calculation for the omitted normal coordinate.
-/

namespace VPSP.R7ConventionalEscapeCoordinateReference20260924

open MeasureTheory Set
open VPSP.R7SelectedRootTaggedRestrictionTransport20260923
noncomputable section

/-- The two-point sign space used by the escape-coordinate target. -/
abbrev EscapeSign := Bool

/-- The sign×escape reference: counting measure on the discrete sign factor
and Lebesgue measure on the escape coordinate. -/
noncomputable def escapeReference : Measure (EscapeSign × ℝ) :=
  Measure.count.prod volume

/-- Convert the real-valued sign tag used by the tagged coordinate into the
finite sign target.  The nonnegative tag is `true`. -/
def discreteSign (s : ℝ) : EscapeSign := if 0 ≤ s then true else false

/-- The generic positive-scale escape projection.  Its input is the tagged
`((t, sign), normal)` coordinate; the normal coordinate is intentionally
forgotten. -/
def escapeMap (A : ℝ) : ((ℝ × ℝ) × ℝ) → EscapeSign × ℝ :=
  fun z => (discreteSign z.1.2, Real.log (1 + z.1.1) / A)

lemma measurable_discreteSign : Measurable discreteSign := by
  apply Measurable.ite
  · exact measurableSet_Ici
  · exact measurable_const
  · exact measurable_const

lemma measurable_escapeMap (A : ℝ) : Measurable (escapeMap A) := by
  apply Measurable.prodMk
  · exact measurable_discreteSign.comp (measurable_snd.comp measurable_fst)
  · exact ((Real.measurable_log.comp
      ((measurable_const.add (measurable_fst.comp measurable_fst)))).div measurable_const)

/-- Positivity is the manuscript-scale condition; measurability itself holds for
all real scales, including every `A > 0`. -/
lemma measurable_escapeMap_of_pos {A : ℝ} (_hA : 0 < A) : Measurable (escapeMap A) :=
  measurable_escapeMap A

/-- Any measurable tagged-coordinate map can be followed by the escape
projection.  This is only measurability of the composite, not a pushforward
or density formula. -/
lemma measurable_escapeMap_comp {X : Type*} [MeasurableSpace X]
    (A : ℝ) {f : X → ((ℝ × ℝ) × ℝ)} (hf : Measurable f) :
    Measurable (escapeMap A ∘ f) :=
  (measurable_escapeMap A).comp hf

/-- The project tagged physical coordinate admits the escape projection as a
measurable map for every scale (hence in particular for positive scales). -/
lemma measurable_escapeMap_r7PhysicalToTaggedMap (L beta A : ℝ) :
    Measurable (escapeMap A ∘ r7PhysicalToTaggedMap L beta) :=
  measurable_escapeMap_comp A (measurable_r7PhysicalToTaggedMap L beta)

/-- A named measure-level projection interface.  It records the target and
map needed by a future Fubini proof without asserting any `withDensity`
representation after marginalizing the normal coordinate. -/
noncomputable def escapeProjected (A : ℝ) (μ : Measure ((ℝ × ℝ) × ℝ)) :
    Measure (EscapeSign × ℝ) := Measure.map (escapeMap A) μ

end
end VPSP.R7ConventionalEscapeCoordinateReference20260924

#print axioms VPSP.R7ConventionalEscapeCoordinateReference20260924.measurable_discreteSign
#print axioms VPSP.R7ConventionalEscapeCoordinateReference20260924.measurable_escapeMap
#print axioms VPSP.R7ConventionalEscapeCoordinateReference20260924.measurable_escapeMap_of_pos
#print axioms VPSP.R7ConventionalEscapeCoordinateReference20260924.measurable_escapeMap_comp
#print axioms VPSP.R7ConventionalEscapeCoordinateReference20260924.measurable_escapeMap_r7PhysicalToTaggedMap

namespace VPSP.R7ConventionalEscapeCoordinateReference20260924

open MeasureTheory Set
open VPSP.R7SelectedRootTaggedRestrictionTransport20260923
noncomputable section

/-- Mapping a source measure first to the tagged coordinate and then to escape
coordinates equals mapping it once by the measurable composite.  This is the
maximal transport available before proving a marginal density formula. -/
theorem escapeProjected_map_eq_map_composite {X : Type*} [MeasurableSpace X]
    (A : ℝ) {f : X → ((ℝ × ℝ) × ℝ)} (hf : Measurable f) (μ : Measure X) :
    escapeProjected A (Measure.map f μ) = Measure.map (escapeMap A ∘ f) μ := by
  unfold escapeProjected
  rw [Measure.map_map (measurable_escapeMap A) hf]

/-- Specialization of the projection algebra to the literal physical-to-tagged
map.  It states only equality of pushforwards. -/
theorem escapeProjected_r7PhysicalToTagged_eq_map_composite
    (L beta A : ℝ) (μ : Measure (ℝ × ℝ)) :
    escapeProjected A (Measure.map (r7PhysicalToTaggedMap L beta) μ) =
      Measure.map (escapeMap A ∘ r7PhysicalToTaggedMap L beta) μ :=
  escapeProjected_map_eq_map_composite A (measurable_r7PhysicalToTaggedMap L beta) μ

end
end VPSP.R7ConventionalEscapeCoordinateReference20260924

#print axioms VPSP.R7ConventionalEscapeCoordinateReference20260924.escapeProjected_map_eq_map_composite
#print axioms VPSP.R7ConventionalEscapeCoordinateReference20260924.escapeProjected_r7PhysicalToTagged_eq_map_composite
