import Research.NoiseSelectedRectification.R7SelectedRootDensityPartition20260923

/-!
# R7 literal physical-coordinate critical `L¹` endpoint

This module closes the literal `(x,y)` common-reference density endpoint at
critical selected-root successors.  Its exact equality is expressed in the
same equation-(49) scalar coordinate as the normalized physical posterior
tail.  It does not assert any density transport through the tagged
manuscript-coordinate reference, and `physicalDensityTV` remains the
project's half-`L¹` functional.
-/

namespace VPSP.R7PhysicalCoordinateL1CriticalEndpoint20260923

open Filter MeasureTheory Set Topology
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7SelectedRootPhysicalHeadCandidate20260923
open VPSP.R7SelectedRootCommonReferenceDensity20260923
open VPSP.R7PhysicalPosteriorCoordinateTVBridge20260923
open VPSP.R7SelectedRootDensityPartition20260923
open VPSP.R7SelectedRootPhysicalPosteriorTailEndpoint20260923
open VPSP.R7CriticalLogTailEndpointComposition20260923
open VPSP.R7LogTailScalarEquation49Normalizer
noncomputable section

/-- At a positive critical-root successor, the literal physical-coordinate
half-`L¹` discrepancy is exactly the post-root equation-(49) tail divided by
its scalar normalizer. -/
theorem physicalDensityTV_scalarPhysicalPosterior_candidate_eq_criticalPostRootTail_div_K_succ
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
      criticalPostRootTailMass (n + 1) T /
        scalarEquation49K (n + 1 : ℕ) ((1 : ℝ) / 2) := by
  have hmass :=
    VPSP.R7SelectedRootCriticalPositivity20260923.critical_root_raw_head_mass_pos_succ
      ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2) T hT_nonneg hroot n
  rw [physicalDensityTV_scalarPhysicalPosterior_candidate_eq_omittedPosteriorMass
    ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2) T (n + 1) hmass]
  exact scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_eq_criticalPostRootTail_div_K
    T (n + 1) (hT_nonneg (n + 1))

/-- The literal physical-coordinate density error tends to zero along critical
selected-root successors.  The proof uses the eventual lower bound on the
actual equation-(49) normalizer and a successor reindexing of the proved
post-root-tail decay. -/
theorem tendsto_physicalDensityTV_scalarPhysicalPosterior_candidate_critical_succ_zero
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase
        1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto (fun n : ℕ =>
      physicalDensityTV scalarPhysicalReferenceMeasure
        (scalarPhysicalPosteriorDensity (n + 1 : ℕ) ((1 : ℝ) / 2))
        (r7SelectedRootPhysicalCandidateDensity (n + 1 : ℕ) ((1 : ℝ) / 2)
          T (n + 1))) atTop (𝓝 0) := by
  have htail : Tendsto (fun n : ℕ => criticalPostRootTailMass (n + 1) T)
      atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ => criticalPostRootTailMass n T)
        atTop (𝓝 0) := by
      simpa [criticalPostRootTailMass] using
        VPSP.R7CriticalTailDecayAtom.tendsto_criticalActualIntegrand_tail_nat_atTop_zero
          T hT_nonneg hroot
    exact hbase.comp (tendsto_add_atTop_nat 1)
  apply squeeze_zero'
    (f := fun n : ℕ => physicalDensityTV scalarPhysicalReferenceMeasure
      (scalarPhysicalPosteriorDensity (n + 1 : ℕ) ((1 : ℝ) / 2))
      (r7SelectedRootPhysicalCandidateDensity (n + 1 : ℕ) ((1 : ℝ) / 2)
        T (n + 1)))
    (g := fun n : ℕ => criticalPostRootTailMass (n + 1) T)
  · exact Filter.Eventually.of_forall (fun n => by
      rw [physicalDensityTV_scalarPhysicalPosterior_candidate_eq_criticalPostRootTail_div_K_succ
        T hT_nonneg hroot n]
      have hKpos := scalarEquation49K_pos_from_physical
        ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2)
      have hp := scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_nonneg
        ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2) T (n + 1)
      have heq := scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_eq_criticalPostRootTail_div_K
        T (n + 1) (hT_nonneg (n + 1))
      rw [← heq]
      exact hp)
  · have hKsucc : ∀ᶠ n : ℕ in atTop,
        1 ≤ scalarEquation49K (n + 1 : ℕ) ((1 : ℝ) / 2) :=
      (tendsto_add_atTop_nat 1).eventually
        (eventually_one_le_scalarEquation49K_critical T hT_nonneg hroot)
    filter_upwards [hKsucc] with n hK
    rw [physicalDensityTV_scalarPhysicalPosterior_candidate_eq_criticalPostRootTail_div_K_succ
      T hT_nonneg hroot n]
    have hKpos := scalarEquation49K_pos_from_physical
      ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2)
    have hp := scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_nonneg
      ((n + 1 : ℕ) : ℝ) ((1 : ℝ) / 2) T (n + 1)
    have heq := scalarPhysicalPosteriorMeasure_selectedRootHead_compl_toReal_eq_criticalPostRootTail_div_K
      T (n + 1) (hT_nonneg (n + 1))
    have htail_nonneg : 0 ≤ criticalPostRootTailMass (n + 1) T := by
      rw [← (div_mul_cancel₀ (criticalPostRootTailMass (n + 1) T) (ne_of_gt hKpos))]
      rw [← heq]
      exact mul_nonneg hp hKpos.le
    apply (div_le_iff₀ hKpos).mpr
    nlinarith
  · exact htail

end
end VPSP.R7PhysicalCoordinateL1CriticalEndpoint20260923

#print axioms VPSP.R7PhysicalCoordinateL1CriticalEndpoint20260923.physicalDensityTV_scalarPhysicalPosterior_candidate_eq_criticalPostRootTail_div_K_succ
#print axioms VPSP.R7PhysicalCoordinateL1CriticalEndpoint20260923.tendsto_physicalDensityTV_scalarPhysicalPosterior_candidate_critical_succ_zero
