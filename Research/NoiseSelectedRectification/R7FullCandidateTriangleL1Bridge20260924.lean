import Research.NoiseSelectedRectification.R7SelectedRootDensityPartition20260923

/-!
# R7 full-posterior / selected-candidate triangle-L1 bridge

This module makes the exact same-reference interface needed to insert a
future comparison density between the actual full posterior and the separately
normalized selected-head candidate.  It neither supplies that future density
nor identifies the candidate with the full posterior.
-/

namespace VPSP.R7FullCandidateTriangleL1Bridge20260924

open Filter MeasureTheory Topology
open VPSP.R7PhysicalPosteriorCoordinateTVBridge20260923
open VPSP.R7SelectedRootDensityPartition20260923
open VPSP.R7SelectedRootCommonReferenceDensity20260923
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7SelectedRootPhysicalHeadCandidate20260923
noncomputable section

/-- Triangle inequality for the project-defined density half-L1 functional,
when all three real functions are integrable on the same reference. -/
theorem physicalDensityTV_triangle
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p q r : X → ℝ)
    (hp : Integrable p μ) (hq : Integrable q μ) (hr : Integrable r μ) :
    physicalDensityTV μ p r ≤ physicalDensityTV μ p q + physicalDensityTV μ q r := by
  unfold physicalDensityTV
  have hleft : Integrable (fun x => ‖p x - r x‖) μ := (hp.sub hr).norm
  have hright : Integrable (fun x => ‖p x - q x‖ + ‖q x - r x‖) μ :=
    (hp.sub hq).norm.add (hq.sub hr).norm
  have hpoint : (fun x => ‖p x - r x‖) ≤ᵐ[μ]
      fun x => ‖p x - q x‖ + ‖q x - r x‖ := by
    filter_upwards [] with x
    rw [show p x - r x = (p x - q x) + (q x - r x) by ring]
    exact norm_add_le _ _
  calc
    (1 / 2 : ℝ) * ∫ x, ‖p x - r x‖ ∂μ ≤
        (1 / 2 : ℝ) * ∫ x, (‖p x - q x‖ + ‖q x - r x‖) ∂μ := by
      exact mul_le_mul_of_nonneg_left (integral_mono_ae hleft hright hpoint) (by norm_num)
    _ = (1 / 2 : ℝ) * ∫ x, ‖p x - q x‖ ∂μ +
        (1 / 2 : ℝ) * ∫ x, ‖q x - r x‖ ∂μ := by
      have hadd : (∫ x, ‖p x - q x‖ + ‖q x - r x‖ ∂μ) =
        (∫ x, ‖p x - q x‖ ∂μ) + ∫ x, ‖q x - r x‖ ∂μ := by
        simpa only [Pi.sub_apply] using integral_add (hp.sub hq).norm (hq.sub hr).norm
      change (1 / 2 : ℝ) * ∫ x, ‖p x - q x‖ + ‖q x - r x‖ ∂μ = _
      rw [hadd]
      ring

/-- Specialization to the actual normalized R7 full density: its distance to
any integrable comparison is bounded by the literal omitted-head posterior
mass plus the selected-candidate distance to that comparison. -/
theorem physicalDensityTV_full_le_omittedMass_add_candidate
    (L beta : ℝ) (T : ℕ → ℝ) (n : ℕ)
    (hmass : 0 < r7SelectedRootPhysicalRawHeadMass L beta T n)
    (u : ℝ × ℝ → ℝ) (hu : Integrable u scalarPhysicalReferenceMeasure) :
    physicalDensityTV scalarPhysicalReferenceMeasure
      (scalarPhysicalPosteriorDensity L beta) u ≤
      (scalarPhysicalPosteriorMeasure L beta
        (r7SelectedRootPhysicalHead T n)ᶜ).toReal +
      physicalDensityTV scalarPhysicalReferenceMeasure
        (r7SelectedRootPhysicalCandidateDensity L beta T n) u := by
  calc
    physicalDensityTV scalarPhysicalReferenceMeasure
        (scalarPhysicalPosteriorDensity L beta) u ≤
      physicalDensityTV scalarPhysicalReferenceMeasure
        (scalarPhysicalPosteriorDensity L beta)
        (r7SelectedRootPhysicalCandidateDensity L beta T n) +
      physicalDensityTV scalarPhysicalReferenceMeasure
        (r7SelectedRootPhysicalCandidateDensity L beta T n) u :=
      physicalDensityTV_triangle scalarPhysicalReferenceMeasure
        (scalarPhysicalPosteriorDensity L beta)
        (r7SelectedRootPhysicalCandidateDensity L beta T n) u
        (integrable_scalarPhysicalPosteriorDensity L beta)
        (integrable_r7SelectedRootPhysicalCandidateDensity L beta T n hmass) hu
    _ = _ := by
      rw [physicalDensityTV_scalarPhysicalPosterior_candidate_eq_omittedPosteriorMass
        L beta T n hmass]

end
end VPSP.R7FullCandidateTriangleL1Bridge20260924

#print axioms VPSP.R7FullCandidateTriangleL1Bridge20260924.physicalDensityTV_triangle
#print axioms VPSP.R7FullCandidateTriangleL1Bridge20260924.physicalDensityTV_full_le_omittedMass_add_candidate
