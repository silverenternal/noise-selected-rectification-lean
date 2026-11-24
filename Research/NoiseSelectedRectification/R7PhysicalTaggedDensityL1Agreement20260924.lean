import Research.NoiseSelectedRectification.R7SelectedRootDensityPartition20260923
import Research.NoiseSelectedRectification.R7TaggedNaturalReferenceL1Partition20260923
import Research.NoiseSelectedRectification.R7SelectedRootPhysicalPosteriorTailEndpoint20260923

/-!
# R7 physical/tagged natural-reference density half-`L¹` agreement

The literal physical `(x,y)` common-reference calculation and the tagged
square/sign natural-reference calculation each identify their own density
half-`L¹` functional with the same omitted physical posterior mass.  This
module composes those already proved identities.  It compares only the
project-defined `physicalDensityTV` functionals on their explicitly different
references; it does not identify either functional with Mathlib signed-measure
variation, a supremum over events, or a manuscript coordinate-TV convention.
-/

namespace VPSP.R7PhysicalTaggedDensityL1Agreement20260924

open Filter MeasureTheory Set Topology
open VPSP.R7PhysicalPosteriorCoordinateTVBridge20260923
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7SelectedRootPhysicalHeadCandidate20260923
open VPSP.R7SelectedRootCommonReferenceDensity20260923
open VPSP.R7SelectedRootDensityPartition20260923
open VPSP.R7SelectedRootTaggedCandidateDensity20260923
open VPSP.R7TaggedTargetCommonReference20260923
open VPSP.R7TaggedNaturalReferenceL1Partition20260923
open VPSP.R7SelectedRootPhysicalPosteriorTailEndpoint20260923
open VPSP.R7CriticalLogTailEndpointComposition20260923
open VPSP.R7LogTailScalarEquation49Normalizer
noncomputable section

/-- At every positive selected head, the literal physical and tagged-natural
real-density half-`L¹` discrepancies agree exactly.  The equality is via the
same literal omitted posterior mass, not via a reverse coordinate pullback. -/
theorem physicalDensityTV_physical_eq_tagged_natural
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hmass : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n) :
    physicalDensityTV scalarPhysicalReferenceMeasure
      (scalarPhysicalPosteriorDensity L beta)
      (r7SelectedRootPhysicalCandidateDensity L beta T n) =
    physicalDensityTV r7TaggedTargetReference
      (fun a => (D L beta a).toReal)
      (fun a => (Q L beta T n a).toReal) := by
  rw [physicalDensityTV_scalarPhysicalPosterior_candidate_eq_omittedPosteriorMass
    L beta T n hmass,
    physicalDensityTV_tagged_D_Q_eq_physicalOmittedMass L beta T n hmass]

/-- At critical selected-root successors, both explicitly named density
half-`L¹` functionals equal the same equation-(49) post-root tail divided by
its scalar normalizer. -/
theorem physicalDensityTV_physical_eq_tagged_natural_eq_criticalPostRootTail_div_K_succ
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase
        1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0)
    (n : ℕ) :
    physicalDensityTV scalarPhysicalReferenceMeasure
      (scalarPhysicalPosteriorDensity (n + 1 : ℕ) ((1 : ℝ) / 2))
      (r7SelectedRootPhysicalCandidateDensity (n + 1 : ℕ) ((1 : ℝ) / 2)
        T (n + 1)) =
    physicalDensityTV r7TaggedTargetReference
      (fun a => (D (n + 1 : ℕ) ((1 : ℝ) / 2) a).toReal)
      (fun a => (Q (n + 1 : ℕ) ((1 : ℝ) / 2) T (n + 1) a).toReal) ∧
    physicalDensityTV scalarPhysicalReferenceMeasure
      (scalarPhysicalPosteriorDensity (n + 1 : ℕ) ((1 : ℝ) / 2))
      (r7SelectedRootPhysicalCandidateDensity (n + 1 : ℕ) ((1 : ℝ) / 2)
        T (n + 1)) =
      criticalPostRootTailMass (n + 1) T /
        scalarEquation49K (n + 1 : ℕ) ((1 : ℝ) / 2) := by
  have hmass :=
    VPSP.R7SelectedRootCriticalPositivity20260923.critical_root_raw_head_mass_pos_succ
      ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2) T hT_nonneg hroot n
  constructor
  · exact physicalDensityTV_physical_eq_tagged_natural
      ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2) T (n + 1) hmass
  · rw [physicalDensityTV_scalarPhysicalPosterior_candidate_eq_omittedPosteriorMass
      ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2) T (n + 1) hmass]
    exact scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_eq_criticalPostRootTail_div_K
      T (n + 1) (hT_nonneg (n + 1))

end
end VPSP.R7PhysicalTaggedDensityL1Agreement20260924

#print axioms VPSP.R7PhysicalTaggedDensityL1Agreement20260924.physicalDensityTV_physical_eq_tagged_natural
#print axioms VPSP.R7PhysicalTaggedDensityL1Agreement20260924.physicalDensityTV_physical_eq_tagged_natural_eq_criticalPostRootTail_div_K_succ
