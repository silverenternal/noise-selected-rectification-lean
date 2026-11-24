import Research.NoiseSelectedRectification.R7CriticalManuscriptCutoffAlignment20260924
import Research.NoiseSelectedRectification.R7AEInverseFactor20260924

/-!
# R7 full-posterior escape density at the manuscript critical scale

This module is the full-posterior counterpart of the selected-candidate
escape-density interface.  It identifies the literal physical posterior after
the named escape projection with its explicit `D` normal-marginal density.
At critical-root successors the scale is the manuscript denominator
`log (1 + T)`.  No convergence to a uniform density, and no TV or Scheffé
identification, is asserted.
-/

namespace VPSP.R7CriticalFullPosteriorEscapeDensity20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.R7ConventionalEscapeCoordinateReference20260924
open VPSP.R7AEInverseFactor20260924
open VPSP.R7GlobalLogEscapeCOV20260924
open VPSP.R7EscapeNormalMarginalFubini20260924
open VPSP.R7CriticalManuscriptCutoffAlignment20260924
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7SelectedRootTaggedCandidateDensity20260923
open VPSP.R7SelectedRootTaggedRestrictionTransport20260923
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
noncomputable section

/-- The literal full physical posterior has the displayed escape density at
every positive scale. -/
theorem escapeProjected_physicalPosterior_eq_escapeInverseDensity
    (L beta A : ℝ) (hA : 0 < A) :
    escapeProjected A
      (Measure.map (r7PhysicalToTaggedMap L beta)
        (scalarPhysicalPosteriorMeasure L beta)) =
      (escapePositiveReference.withDensity (escapeSquareLogDensity A)).withDensity
        (escapeInverseDensity A (taggedNormalMarginal (D L beta))) := by
  rw [map_r7PhysicalToTagged_posterior_eq_normalizedFullTaggedTarget]
  exact escapeProjected_normalizedFullTagged_eq_escapeInverseDensity L beta A hA

/-- Along any supplied nonnegative critical-root sequence, the complete
physical posterior has the same exact density representation at the named
manuscript scale.  This theorem does not compare that density with the
selected-candidate `Q` density or a uniform target. -/
theorem escapeProjected_physicalPosterior_critical_succ_eq_escapeInverseDensity
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0)
    (n : ℕ) :
    escapeProjected (criticalManuscriptEscapeScale (T (n + 1)))
      (Measure.map (r7PhysicalToTaggedMap ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2))
        (scalarPhysicalPosteriorMeasure ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2))) =
      (escapePositiveReference.withDensity
        (escapeSquareLogDensity (criticalManuscriptEscapeScale (T (n + 1))))).withDensity
        (escapeInverseDensity (criticalManuscriptEscapeScale (T (n + 1)))
          (taggedNormalMarginal (D ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2)))) := by
  exact escapeProjected_physicalPosterior_eq_escapeInverseDensity
    ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2)
    (criticalManuscriptEscapeScale (T (n + 1)))
    (criticalManuscriptEscapeScale_pos_succ T hT_nonneg hroot n)

end
end VPSP.R7CriticalFullPosteriorEscapeDensity20260924

#print axioms VPSP.R7CriticalFullPosteriorEscapeDensity20260924.escapeProjected_physicalPosterior_eq_escapeInverseDensity
#print axioms VPSP.R7CriticalFullPosteriorEscapeDensity20260924.escapeProjected_physicalPosterior_critical_succ_eq_escapeInverseDensity
