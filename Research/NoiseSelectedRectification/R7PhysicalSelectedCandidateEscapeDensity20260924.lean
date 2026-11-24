import Research.NoiseSelectedRectification.R7AEInverseFactor20260924

/-!
# R7 physical selected-candidate escape-density bridge

This module composes the explicitly positive selected-head physical-to-tagged
transport with the checked `Q` escape-coordinate density representation.  Its
head-mass and escape-scale premises are retained literally.  It makes no
comparison with the full posterior and no TV, `L¹`, or limit claim.
-/
namespace VPSP.R7PhysicalSelectedCandidateEscapeDensity20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.R7ConventionalEscapeCoordinateReference20260924
open VPSP.R7EscapeNormalMarginalFubini20260924
open VPSP.R7SelectedRootTaggedCandidateDensity20260923
open VPSP.R7SelectedRootPhysicalHeadCandidate20260923
open VPSP.R7SelectedRootTaggedRestrictionTransport20260923
open VPSP.R7GlobalLogEscapeCOV20260924
open VPSP.R7AEInverseFactor20260924
noncomputable section

/-- Under the explicit positive selected-head mass premise, the literal
physical selected candidate has the displayed density after its physical to
tagged map and escape projection. -/
theorem escapeProjected_physicalSelectedCandidate_eq_escapeInverseDensity
    (L beta A : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hhead : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) (hA : 0 < A) :
    escapeProjected A
      (Measure.map (r7PhysicalToTaggedMap L beta)
        (r7SelectedRootPhysicalCandidateMeasure L beta T n)) =
      (escapePositiveReference.withDensity (escapeSquareLogDensity A)).withDensity
        (escapeInverseDensity A (taggedNormalMarginal (Q L beta T n))) := by
  rw [cand L beta T n hhead]
  exact escapeProjected_Q_eq_escapeInverseDensity L beta A T n hA

end
end VPSP.R7PhysicalSelectedCandidateEscapeDensity20260924

#print axioms VPSP.R7PhysicalSelectedCandidateEscapeDensity20260924.escapeProjected_physicalSelectedCandidate_eq_escapeInverseDensity
