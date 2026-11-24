import Research.NoiseSelectedRectification.R7CriticalFullPosteriorEscapeDensity20260924

/-!
# R7 full-posterior escape density on its actual reference

The previous full-posterior interface expresses the escape law as a nested
`withDensity` measure.  This atom flattens that expression to the actual
positive escape reference.  It intentionally does not identify the resulting
density with the manuscript's separately derived `q_L` formula.
-/

namespace VPSP.R7FullPosteriorEscapeReferenceDensity20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.R7ConventionalEscapeCoordinateReference20260924
open VPSP.R7GlobalLogEscapeCOV20260924
open VPSP.R7EscapeNormalMarginalFubini20260924
open VPSP.R7AEInverseFactor20260924
open VPSP.R7CriticalFullPosteriorEscapeDensity20260924
open VPSP.R7SelectedRootTaggedCandidateDensity20260923
open VPSP.R7SelectedRootTaggedRestrictionTransport20260923
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
noncomputable section

/-- The actual full escape density relative to the positive sign--Lebesgue
reference.  Its two factors are the square/log Jacobian and the normal
marginal of the literal full tagged density `D`. -/
noncomputable def fullEscapeReferenceDensity (L beta A : ℝ) :
    EscapeSign × ℝ → ENNReal :=
  fun z => escapeSquareLogDensity A z *
    escapeInverseDensity A (taggedNormalMarginal (D L beta)) z

/-- The full posterior escape law is a single `withDensity` law on the actual
positive escape reference.  This is an exact reference-normalization fact,
not the manuscript `q_L` evaluation or a uniform limiting statement. -/
theorem escapeProjected_physicalPosterior_eq_withDensity_fullEscapeReferenceDensity
    (L beta A : ℝ) (hA : 0 < A) :
    escapeProjected A
      (Measure.map (r7PhysicalToTaggedMap L beta)
        (scalarPhysicalPosteriorMeasure L beta)) =
      escapePositiveReference.withDensity (fullEscapeReferenceDensity L beta A) := by
  rw [escapeProjected_physicalPosterior_eq_escapeInverseDensity L beta A hA]
  exact (MeasureTheory.withDensity_mul escapePositiveReference
    (measurable_escapeSquareLogDensity A)
    (measurable_escapeInverseDensity A
      (measurable_taggedNormalMarginal _ (measD L beta)))).symm

end
end VPSP.R7FullPosteriorEscapeReferenceDensity20260924

#print axioms VPSP.R7FullPosteriorEscapeReferenceDensity20260924.escapeProjected_physicalPosterior_eq_withDensity_fullEscapeReferenceDensity
