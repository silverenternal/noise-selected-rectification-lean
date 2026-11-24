import Research.NoiseSelectedRectification.N1PeriodicFiniteWindowActualCertificate20260927

/-! A model of the exact open approximation witness contract used by
Mathlib's strict inverse function theorem. This does not identify Mathlib's
particular `Classical.choose` source at the periodic canonical points. -/

namespace VPSP.N1PeriodicStrictIFTWitnessSelectionBoundary20260927

open Set Metric
open VPSP.N2PeriodicFullCertificateEquivariance20260927

/-- The identity map's strict derivative is invertible at every translated
centre, just as the periodic canonical chart derivative is locally
invertible at every sheet point. -/
theorem identity_strict_derivative_at_each_two_shift (n : ℕ) :
    HasStrictFDerivAt (fun x : ℝ => x) (ContinuousLinearMap.id ℝ ℝ)
      (2 * (n : ℝ)) := by
  exact hasStrictFDerivAt_id _

/-- Even the *full approximation predicate* from the Mathlib strict-IFT
source witness is satisfied on every shrinking source. For the identity
map the approximation error is identically zero. -/
theorem shrinking_source_approximates_identity (n : ℕ) :
    ApproximatesLinearOn (fun x : ℝ => x)
      (ContinuousLinearMap.id ℝ ℝ) (shrinkingPeriodicSource n) (1 / 2) := by
  intro x _ y _
  simp

/-- These open approximation witnesses cover a compact core at the base
candidate, but have no common inner radius over its two-shift orbit. Thus
the *witness specification* of `approximates_deriv_on_open_nhds` cannot by
itself force orbit uniformity. This is not a result about which witness
`Classical.choose` actually selects for the periodic canonical chart. -/
theorem full_strict_ift_witness_contract_allows_shrinking_orbit :
    (Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) ⊆ shrinkingPeriodicSource 0) ∧
    (∀ n : ℕ,
      (2 * (n : ℝ)) ∈ shrinkingPeriodicSource n ∧
      IsOpen (shrinkingPeriodicSource n) ∧
      ApproximatesLinearOn (fun x : ℝ => x)
        (ContinuousLinearMap.id ℝ ℝ) (shrinkingPeriodicSource n) (1 / 2)) ∧
    ¬ ∃ r : ℝ, 0 < r ∧
      ∀ n : ℕ, Metric.ball (2 * (n : ℝ)) r ⊆ shrinkingPeriodicSource n := by
  have hbase :=
    N1PeriodicFiniteCandidateStrictIFTObstruction20260927.finite_core_source_cover_does_not_force_orbit_radius
  refine ⟨hbase.1, ?_, ?_⟩
  · intro n
    exact ⟨shrinkingPeriodicSource_contains_centre n,
      shrinkingPeriodicSource_open n, shrinking_source_approximates_identity n⟩
  · rintro ⟨r, hr, hall⟩
    obtain ⟨n, hn⟩ := shrinkingPeriodicSource_has_no_uniform_radius r hr
    exact hn (hall n)

end VPSP.N1PeriodicStrictIFTWitnessSelectionBoundary20260927

#print axioms VPSP.N1PeriodicStrictIFTWitnessSelectionBoundary20260927.identity_strict_derivative_at_each_two_shift
#print axioms VPSP.N1PeriodicStrictIFTWitnessSelectionBoundary20260927.shrinking_source_approximates_identity
#print axioms VPSP.N1PeriodicStrictIFTWitnessSelectionBoundary20260927.full_strict_ift_witness_contract_allows_shrinking_orbit
