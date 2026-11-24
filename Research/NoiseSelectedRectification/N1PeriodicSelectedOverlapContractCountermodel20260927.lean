import Research.NoiseSelectedRectification.N1PeriodicSelectedTransportOverlap20260927
import Research.NoiseSelectedRectification.N1PeriodicStrictIFTWitnessSelectionBoundary20260927
import Research.NoiseSelectedRectification.N1PeriodicActualStrictIFTAdmissibleShrinking20260927

/-!
An exact countermodel to upgrading pointwise overlap of a transported base
strict-IFT witness with independently chosen witnesses to a uniform overlap.
The identity map satisfies the full approximation predicate on every source.
This is a statement about the witness contract, not the literal
`Classical.choose` values for the periodic chart.
-/

namespace VPSP.N1PeriodicSelectedOverlapContractCountermodel20260927

open Set Metric
open VPSP.N2PeriodicFullCertificateEquivariance20260927
open VPSP.N1PeriodicStrictIFTWitnessSelectionBoundary20260927
open VPSP.N1PeriodicActualStrictIFTAdmissibleShrinking20260927
open VPSP.N1PeriodicSelectedTransportOverlap20260927
open VPSP.N1PeriodicActualIFTOrbitWitness20260927
open VPSP.N2PeriodicSelectedStrictIFTSource20260927
open VPSP.P2NSRSPositiveWitnessOwnership

set_option maxHeartbeats 2000000

/-- The base identity witness transports to a radius-one ball at every
two-shift. It overlaps each shrinking, independently selected identity
witness in a positive ball, though that ball depends on the shift. -/
theorem identity_witnesses_have_pointwise_transport_overlap :
    ∀ n : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      Metric.ball (2 * (n : ℝ)) ρ ⊆
        Metric.ball (2 * (n : ℝ)) 1 ∩ shrinkingPeriodicSource n := by
  intro n
  let t : ℝ := 1 / ((n : ℝ) + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨min (1 : ℝ) t, lt_min (by norm_num) ht,
    min_le_left _ _, ?_⟩
  intro x hx
  exact ⟨Metric.ball_subset_ball (min_le_left _ _) hx,
    Metric.ball_subset_ball (min_le_right _ _) hx⟩

/-- All strict derivative and approximation data hold for the identity
model, the translated base witness has a fixed radius, and every selected
witness overlaps it locally. Nevertheless the overlaps have no common inner
radius. Thus the pointwise-overlap theorem alone cannot close the exact N1
selected-source uniformity gate. -/
theorem identity_witness_contract_and_overlap_do_not_force_uniform_radius :
    (∀ n : ℕ,
      HasStrictFDerivAt (fun x : ℝ => x) (ContinuousLinearMap.id ℝ ℝ)
        (2 * (n : ℝ)) ∧
      (2 * (n : ℝ)) ∈ shrinkingPeriodicSource n ∧
      IsOpen (shrinkingPeriodicSource n) ∧
      ApproximatesLinearOn (fun x : ℝ => x)
        (ContinuousLinearMap.id ℝ ℝ) (shrinkingPeriodicSource n) (1 / 2)) ∧
    (∀ n : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      Metric.ball (2 * (n : ℝ)) ρ ⊆
        Metric.ball (2 * (n : ℝ)) 1 ∩ shrinkingPeriodicSource n) ∧
    ¬ ∃ r : ℝ, 0 < r ∧ ∀ n : ℕ,
      Metric.ball (2 * (n : ℝ)) r ⊆
        Metric.ball (2 * (n : ℝ)) 1 ∩ shrinkingPeriodicSource n := by
  refine ⟨?_, identity_witnesses_have_pointwise_transport_overlap, ?_⟩
  · intro n
    exact ⟨identity_strict_derivative_at_each_two_shift n,
      shrinkingPeriodicSource_contains_centre n,
      shrinkingPeriodicSource_open n,
      shrinking_source_approximates_identity n⟩
  · rintro ⟨r, hr, hall⟩
    obtain ⟨n, hn⟩ := shrinkingPeriodicSource_has_no_uniform_radius r hr
    exact hn (Set.Subset.trans (hall n) Set.inter_subset_right)

/-- The same phenomenon holds using admissible witnesses for the *actual*
periodic strict-IFT data. At every nonnegative translate, a shrunk valid
witness intersects the transported literal base source around the common
centre. The overlap radius can depend on the translate. -/
theorem actual_periodic_shrunk_witnesses_overlap_transported_base_source
    (s : ℝ) :
    ∀ n : ℕ, ∃ ρ : ℝ, 0 < ρ ∧
      Metric.ball (pairToPlane (s + 2 * (n : ℝ), 0)) ρ ⊆
        (periodicPlaneTwoShift (n : ℤ) ''
          Classical.choose
            (periodicSelectedImplicitData (pairToPlane (s, 0))).hasStrictFDerivAt.approximates_deriv_on_open_nhds) ∩
        shrunkActualIFTWitness (pairToPlane (s + 2 * (n : ℝ), 0))
          (1 / ((n : ℝ) + 1)) := by
  intro n
  have hc : periodicPlaneTwoShift (n : ℤ) (pairToPlane (s, 0)) =
      pairToPlane (s + 2 * (n : ℝ), 0) := by
    simp [periodicPlaneTwoShift, planeToPair_pairToPlane]
  obtain ⟨r, hr, hball⟩ :=
    selected_source_transport_has_pointwise_overlap (pairToPlane (s, 0))
  obtain ⟨t, ht, htball⟩ := hball (n : ℤ)
  refine ⟨min t (1 / ((n : ℝ) + 1)),
    lt_min ht (by positivity), ?_⟩
  intro z hz
  have hzt : z ∈ Metric.ball (periodicPlaneTwoShift (n : ℤ)
      (pairToPlane (s, 0))) t := by
    rw [hc]
    exact Metric.ball_subset_ball (min_le_left _ _) hz
  have hsmall : z ∈ Metric.ball (pairToPlane (s + 2 * (n : ℝ), 0))
      (1 / ((n : ℝ) + 1)) :=
    Metric.ball_subset_ball (min_le_right _ _) hz
  exact ⟨(htball.2 hzt).1, ⟨(htball.2 hzt).2, hsmall⟩⟩

/-- The actual admissible witnesses above give an exact selected-base
transport overlap model with no uniform radius. The conclusion is limited to
these alternative witnesses; the independently chosen translated sources
could be larger. -/
theorem actual_periodic_admissible_overlap_has_no_uniform_radius
    (s : ℝ) :
    (∀ n : ℕ, ∃ ρ : ℝ, 0 < ρ ∧
      Metric.ball (pairToPlane (s + 2 * (n : ℝ), 0)) ρ ⊆
        (periodicPlaneTwoShift (n : ℤ) ''
          Classical.choose
            (periodicSelectedImplicitData (pairToPlane (s, 0))).hasStrictFDerivAt.approximates_deriv_on_open_nhds) ∩
        shrunkActualIFTWitness (pairToPlane (s + 2 * (n : ℝ), 0))
          (1 / ((n : ℝ) + 1))) ∧
    ¬ ∃ r : ℝ, 0 < r ∧ ∀ n : ℕ,
      Metric.ball (pairToPlane (s + 2 * (n : ℝ), 0)) r ⊆
        (periodicPlaneTwoShift (n : ℤ) ''
          Classical.choose
            (periodicSelectedImplicitData (pairToPlane (s, 0))).hasStrictFDerivAt.approximates_deriv_on_open_nhds) ∩
        shrunkActualIFTWitness (pairToPlane (s + 2 * (n : ℝ), 0))
          (1 / ((n : ℝ) + 1)) := by
  refine ⟨actual_periodic_shrunk_witnesses_overlap_transported_base_source s, ?_⟩
  rintro ⟨r, hr, hall⟩
  obtain ⟨n, hn⟩ := actual_periodic_shrunk_witnesses_have_no_uniform_ball s r hr
  exact hn (Set.Subset.trans (hall n) Set.inter_subset_right)

end VPSP.N1PeriodicSelectedOverlapContractCountermodel20260927

#print axioms VPSP.N1PeriodicSelectedOverlapContractCountermodel20260927.identity_witnesses_have_pointwise_transport_overlap
#print axioms VPSP.N1PeriodicSelectedOverlapContractCountermodel20260927.identity_witness_contract_and_overlap_do_not_force_uniform_radius
#print axioms VPSP.N1PeriodicSelectedOverlapContractCountermodel20260927.actual_periodic_shrunk_witnesses_overlap_transported_base_source
#print axioms VPSP.N1PeriodicSelectedOverlapContractCountermodel20260927.actual_periodic_admissible_overlap_has_no_uniform_radius
