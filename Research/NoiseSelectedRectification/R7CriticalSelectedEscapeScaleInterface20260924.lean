import Research.NoiseSelectedRectification.R7CriticalManuscriptCutoffAlignment20260924
import Research.NoiseSelectedRectification.R7PhysicalSelectedCandidateEscapeDensity20260924

/-!
# R7 selected critical-root physical escape-scale interface

This atomic interface specializes the checked physical selected-candidate
escape-density representation to the named positive manuscript scale along a
supplied critical-root successor sequence.  It contains no posterior
comparison, total-variation statement, or limiting assertion.
-/

namespace VPSP.R7CriticalSelectedEscapeScaleInterface20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.R7LogTailScalarPhaseRootAtoms
open VPSP.R7SelectedRootCriticalPositivity20260923
open VPSP.R7CriticalManuscriptCutoffAlignment20260924
open VPSP.R7PhysicalSelectedCandidateEscapeDensity20260924
open VPSP.R7ConventionalEscapeCoordinateReference20260924
open VPSP.R7SelectedRootPhysicalHeadCandidate20260923
open VPSP.R7SelectedRootTaggedRestrictionTransport20260923
open VPSP.R7SelectedRootTaggedCandidateDensity20260923
open VPSP.R7EscapeNormalMarginalFubini20260924
open VPSP.R7GlobalLogEscapeCOV20260924
open VPSP.R7AEInverseFactor20260924
noncomputable section

/-- At each positive critical-root successor, the literal separately
normalized physical selected candidate has its checked escape density at the
named manuscript scale. -/
theorem escapeProjected_physicalSelectedCandidate_critical_succ_eq_escapeInverseDensity
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0)
    (n : ℕ) :
    escapeProjected (criticalManuscriptEscapeScale (T (n + 1)))
      (Measure.map (r7PhysicalToTaggedMap ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2))
        (r7SelectedRootPhysicalCandidateMeasure ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2)
          T (n + 1))) =
      (escapePositiveReference.withDensity
        (escapeSquareLogDensity (criticalManuscriptEscapeScale (T (n + 1))))).withDensity
        (escapeInverseDensity (criticalManuscriptEscapeScale (T (n + 1)))
          (taggedNormalMarginal
            (Q ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2) T (n + 1)))) := by
  exact escapeProjected_physicalSelectedCandidate_eq_escapeInverseDensity
    ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2)
    (criticalManuscriptEscapeScale (T (n + 1))) T (n + 1)
    (critical_root_raw_head_mass_pos_succ ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2)
      T hT_nonneg hroot n)
    (criticalManuscriptEscapeScale_pos_succ T hT_nonneg hroot n)

end
end VPSP.R7CriticalSelectedEscapeScaleInterface20260924

#print axioms VPSP.R7CriticalSelectedEscapeScaleInterface20260924.escapeProjected_physicalSelectedCandidate_critical_succ_eq_escapeInverseDensity
