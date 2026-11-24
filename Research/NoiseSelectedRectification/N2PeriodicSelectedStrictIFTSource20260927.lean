import Research.NoiseSelectedRectification.P2NSRSPeriodicCleanCompatibility
import Research.NoiseSelectedRectification.P1OrthogonalSubmersionProductChart
import Research.NoiseSelectedRectification.P2NSRSCanonicalGridCOV

/-! The actual selected strict-IFT source inside the periodic canonical chart. -/

namespace VPSP.N2PeriodicSelectedStrictIFTSource20260927

open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSFibreSkeleton
open Set Metric Topology

noncomputable section

/-- This is the strict-IFT implicit-function data used by the literal periodic
rank-selected chart at `base`; it is not an alternative chart. -/
noncomputable def periodicSelectedImplicitData (base : Plane) :=
  orthogonalSubmersionData
    (derivativeRangeResidual periodicPlaneForward base) base
    ((contDiff_derivativeRangeResidual periodicPlaneForward
      (contDiff_periodicPlaneForward.of_le (by norm_num)) base).hasStrictFDerivAt
        one_ne_zero)
    (derivativeRangeResidual_submersion periodicPlaneForward
      (contDiff_periodicPlaneForward.of_le (by norm_num)) base)

/-- The source of the *actual* canonical chart is definitionally the open
neighborhood selected by `Classical.choose` from Mathlib's strict IFT. -/
theorem periodic_rankSelected_source_eq_chosen_approximating_neighborhood
    (base : Plane) :
    (rankSelectedOrthogonalProductChart periodicPlaneForward
      (periodicNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
      base).source =
      Classical.choose
        (periodicSelectedImplicitData base).hasStrictFDerivAt.approximates_deriv_on_open_nhds := by
  rfl

/-- The implementation supplies openness and base-point membership of the
literal chosen neighborhood at every periodic base. -/
theorem periodic_chosen_approximating_neighborhood_spec (base : Plane) :
    base ∈ Classical.choose
      (periodicSelectedImplicitData base).hasStrictFDerivAt.approximates_deriv_on_open_nhds ∧
    IsOpen (Classical.choose
      (periodicSelectedImplicitData base).hasStrictFDerivAt.approximates_deriv_on_open_nhds) := by
  have h := Classical.choose_spec
    (periodicSelectedImplicitData base).hasStrictFDerivAt.approximates_deriv_on_open_nhds
  exact ⟨h.1, h.2.1⟩

/-- At each actual periodic centre, the chosen source has some positive
inner ball. This radius depends on the centre. -/
theorem periodic_chosen_approximating_neighborhood_pointwise_ball (base : Plane) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball base r ⊆
      Classical.choose
        (periodicSelectedImplicitData base).hasStrictFDerivAt.approximates_deriv_on_open_nhds := by
  rw [← Metric.mem_nhds_iff]
  exact ((periodic_chosen_approximating_neighborhood_spec base).2).mem_nhds
    (periodic_chosen_approximating_neighborhood_spec base).1

/-- The exact selected-source uniformity needed across both periodic fibre
components. All bases and all balls refer to the literal canonical chart. -/
def HasPeriodicSelectedStrictIFTUniformSourceRadius (N : ℕ) : Prop :=
  ∀ (alpha : Sum Unit ℤ) (x : periodicNSRSSkeleton.stratum alpha),
    Metric.ball (x : Plane) (1 / ((N : ℝ) + 1)) ⊆
      Classical.choose
        (periodicSelectedImplicitData (x : Plane)).hasStrictFDerivAt.approximates_deriv_on_open_nhds

/-- One complete reciprocal-grid certificate at every literal periodic
fibre point necessarily provides uniform interior radius for Mathlib's
specific chosen strict-IFT neighborhoods. -/
theorem uniform_full_grid_certificate_forces_chosen_source_uniformity
    (N : ℕ)
    (hcert : ∀ (alpha : Sum Unit ℤ) (x : periodicNSRSSkeleton.stratum alpha),
      IsReciprocalGridCanonicalOwnedCOVCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility alpha x N) :
    HasPeriodicSelectedStrictIFTUniformSourceRadius N := by
  intro alpha x
  rw [← periodic_rankSelected_source_eq_chosen_approximating_neighborhood]
  exact (hcert alpha x).2.2.1

end
end VPSP.N2PeriodicSelectedStrictIFTSource20260927

#print axioms VPSP.N2PeriodicSelectedStrictIFTSource20260927.periodic_rankSelected_source_eq_chosen_approximating_neighborhood
#print axioms VPSP.N2PeriodicSelectedStrictIFTSource20260927.periodic_chosen_approximating_neighborhood_spec
#print axioms VPSP.N2PeriodicSelectedStrictIFTSource20260927.periodic_chosen_approximating_neighborhood_pointwise_ball
#print axioms VPSP.N2PeriodicSelectedStrictIFTSource20260927.uniform_full_grid_certificate_forces_chosen_source_uniformity
