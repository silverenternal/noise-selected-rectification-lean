import Research.NoiseSelectedRectification.R7SelectedRootDensityPartition20260923

/-!
# R7 physical-density / equation-(49) coordinate `L¹` instantiation

This is the model-specific `hcoordinate_l1` equality for the literal R7
physical posterior and separately normalized selected-head candidate.  The
physical common-reference partition and the equation-(49) tail endpoint are
composed at the same successor index.  It does not transport density through
the tagged manuscript-coordinate reference, and it does not identify the
project's half-`L¹` functional with signed-measure variation.
-/

namespace VPSP.R7PhysicalCoordinateL1Instantiation20260923

open Filter MeasureTheory Set Topology
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7SelectedRootPhysicalHeadCandidate20260923
open VPSP.R7SelectedRootCommonReferenceDensity20260923
open VPSP.R7SelectedRootDensityPartition20260923
open VPSP.R7SelectedRootPhysicalPosteriorTailEndpoint20260923
open VPSP.R7CriticalLogTailEndpointComposition20260923
open VPSP.R7LogTailScalarEquation49Normalizer
noncomputable section

/-- The exact physical density discrepancy is the equation-(49) critical
post-root tail divided by the scalar equation-(49) normalizer.  The successor
index supplies the positive selected-head mass required by the separately
normalized candidate. -/
theorem integral_physicalDensityError_eq_two_mul_criticalPostRootTail_div_K_succ
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase
        1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0)
    (n : ℕ) :
    (∫ z, ‖scalarPhysicalPosteriorDensity (n + 1 : ℕ) ((1 : ℝ) / 2) z -
      r7SelectedRootPhysicalCandidateDensity (n + 1 : ℕ) ((1 : ℝ) / 2)
        T (n + 1) z‖ ∂scalarPhysicalReferenceMeasure) =
      2 * (criticalPostRootTailMass (n + 1) T /
        scalarEquation49K (n + 1 : ℕ) ((1 : ℝ) / 2)) := by
  have hmass :=
    VPSP.R7SelectedRootCriticalPositivity20260923.critical_root_raw_head_mass_pos_succ
      ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2) T hT_nonneg hroot n
  rw [integral_norm_scalarPhysicalPosteriorDensity_sub_candidateDensity_eq_two_mul_omittedPosteriorMass
    ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2) T (n + 1) hmass]
  rw [scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_eq_criticalPostRootTail_div_K
    T (n + 1) (hT_nonneg (n + 1))]

end
end VPSP.R7PhysicalCoordinateL1Instantiation20260923

#print axioms VPSP.R7PhysicalCoordinateL1Instantiation20260923.integral_physicalDensityError_eq_two_mul_criticalPostRootTail_div_K_succ
