import Research.NoiseSelectedRectification.N1PeriodicActualIFTOrbitWitness20260927

/-! The literal selected strict-IFT source and the transported selected source
overlap around each orbit centre. The radius of this overlap can depend on the
translate; this statement does not assert equivariance of `Classical.choose`. -/

namespace VPSP.N1PeriodicSelectedTransportOverlap20260927

open Set Metric
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.N2PeriodicFullCertificateEquivariance20260927
open VPSP.N2PeriodicSelectedStrictIFTSource20260927
open VPSP.N1PeriodicActualIFTOrbitWitness20260927

noncomputable section

set_option maxHeartbeats 1000000

/-- At every translated centre, the transported base source and Mathlib's
independently selected source have a common positive-radius ball. The base
source is the *literal* chosen strict-IFT source. -/
theorem selected_source_transport_has_pointwise_overlap (base : Plane) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : ℤ, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧
      Metric.ball (periodicPlaneTwoShift k base) ρ ⊆
        (periodicPlaneTwoShift k ''
          Classical.choose
            (periodicSelectedImplicitData base).hasStrictFDerivAt.approximates_deriv_on_open_nhds) ∩
        Classical.choose
          (periodicSelectedImplicitData (periodicPlaneTwoShift k base)).hasStrictFDerivAt.approximates_deriv_on_open_nhds := by
  obtain ⟨r, hr, hball⟩ :=
    periodic_chosen_approximating_neighborhood_pointwise_ball base
  refine ⟨r, hr, ?_⟩
  intro k
  obtain ⟨t, ht, htball⟩ :=
    periodic_chosen_approximating_neighborhood_pointwise_ball
      (periodicPlaneTwoShift k base)
  refine ⟨min r t, lt_min hr ht, min_le_left r t, ?_⟩
  intro z hz
  have hzr : z ∈ Metric.ball (periodicPlaneTwoShift k base) r :=
    Metric.ball_subset_ball (min_le_left r t) hz
  have hzt : z ∈ Metric.ball (periodicPlaneTwoShift k base) t :=
    Metric.ball_subset_ball (min_le_right r t) hz
  refine ⟨?_, htball hzt⟩
  rw [← periodicPlaneTwoShift_ball k base r] at hzr
  exact Set.image_mono hball hzr

/-- A uniform radius for the literal selected sources is equivalent to a
uniform radius for their overlap with the transported literal base source.
Thus replacing full set inclusion by overlap does not conceal the N1 gate. -/
theorem selected_source_uniform_radius_iff_uniform_transport_overlap
    (base : Plane) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ k : ℤ,
      Metric.ball (periodicPlaneTwoShift k base) δ ⊆
        Classical.choose
          (periodicSelectedImplicitData (periodicPlaneTwoShift k base)).hasStrictFDerivAt.approximates_deriv_on_open_nhds) ↔
    (∃ ρ : ℝ, 0 < ρ ∧ ∀ k : ℤ,
      Metric.ball (periodicPlaneTwoShift k base) ρ ⊆
        (periodicPlaneTwoShift k ''
          Classical.choose
            (periodicSelectedImplicitData base).hasStrictFDerivAt.approximates_deriv_on_open_nhds) ∩
        Classical.choose
          (periodicSelectedImplicitData (periodicPlaneTwoShift k base)).hasStrictFDerivAt.approximates_deriv_on_open_nhds) := by
  constructor
  · rintro ⟨δ, hδ, hselected⟩
    obtain ⟨r, hr, hbase⟩ :=
      periodic_chosen_approximating_neighborhood_pointwise_ball base
    refine ⟨min r δ, lt_min hr hδ, ?_⟩
    intro k z hz
    have hzr : z ∈ Metric.ball (periodicPlaneTwoShift k base) r :=
      Metric.ball_subset_ball (min_le_left r δ) hz
    have hzδ : z ∈ Metric.ball (periodicPlaneTwoShift k base) δ :=
      Metric.ball_subset_ball (min_le_right r δ) hz
    refine ⟨?_, hselected k hzδ⟩
    rw [← periodicPlaneTwoShift_ball k base r] at hzr
    exact Set.image_mono hbase hzr
  · rintro ⟨ρ, hρ, hoverlap⟩
    exact ⟨ρ, hρ, fun k z hz => (hoverlap k hz).2⟩

end
end VPSP.N1PeriodicSelectedTransportOverlap20260927

#print axioms VPSP.N1PeriodicSelectedTransportOverlap20260927.selected_source_transport_has_pointwise_overlap
#print axioms VPSP.N1PeriodicSelectedTransportOverlap20260927.selected_source_uniform_radius_iff_uniform_transport_overlap
