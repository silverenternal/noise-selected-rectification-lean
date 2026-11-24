import Research.NoiseSelectedRectification.N1PeriodicCanonicalFiniteCertificateTransport20260927
import Research.NoiseSelectedRectification.N2PeriodicSelectedStrictIFTSource20260927
import Research.NoiseSelectedRectification.N2PeriodicFullCertificateEquivariance20260927

/-! The exact selected strict-IFT source obligation for transporting the
finite, actual least-grid sheet candidates. -/

namespace VPSP.N1PeriodicFiniteCandidateStrictIFTObstruction20260927

open Set Metric
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.N2PeriodicSelectedStrictIFTSource20260927
open VPSP.N2PeriodicFullCertificateEquivariance20260927

noncomputable section

/-- Replaying even one candidate's *complete* certificate at a translated
centre forces its original reciprocal radius into Mathlib's literal chosen
strict-IFT source at that centre. -/
theorem translated_candidate_certificate_forces_chosen_source_ball
    (x : periodicNSRSSkeleton.stratum (Sum.inl ())) (k : ℤ)
    (hcert : IsReciprocalGridCanonicalOwnedCOVCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility (Sum.inl ())
      ⟨pairToPlane ((planeToPair (x : Plane)).1 + 2 * (k : ℝ), 0), by
        change (planeToPair (pairToPlane
          ((planeToPair (x : Plane)).1 + 2 * (k : ℝ), 0))).2 = 0
        simp [planeToPair_pairToPlane]⟩
      (reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) x)) :
    Metric.ball
      (pairToPlane ((planeToPair (x : Plane)).1 + 2 * (k : ℝ), 0))
      (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) x : ℝ) + 1)) ⊆
      Classical.choose
        ((periodicSelectedImplicitData
          (pairToPlane ((planeToPair (x : Plane)).1 + 2 * (k : ℝ), 0))).hasStrictFDerivAt.approximates_deriv_on_open_nhds) := by
  rw [← periodic_rankSelected_source_eq_chosen_approximating_neighborhood]
  exact hcert.2.2.1

/-- Hence the finite-candidate premise used for global sheet-strip coverage
requires a fixed positive selected-source ball along every orbit in its
finite head; the fixed radius is the candidate's actual least-grid radius. -/
theorem finite_candidate_certificate_transport_forces_orbit_source_balls
    (head : Finset (periodicNSRSSkeleton.stratum (Sum.inl ())))
    (hcert : ∀ x ∈ head, ∀ k : ℤ,
      IsReciprocalGridCanonicalOwnedCOVCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility (Sum.inl ())
        ⟨pairToPlane ((planeToPair (x : Plane)).1 + 2 * (k : ℝ), 0), by
          change (planeToPair (pairToPlane
            ((planeToPair (x : Plane)).1 + 2 * (k : ℝ), 0))).2 = 0
          simp [planeToPair_pairToPlane]⟩
        (reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) x)) :
    ∀ x ∈ head, ∀ k : ℤ,
      Metric.ball
        (pairToPlane ((planeToPair (x : Plane)).1 + 2 * (k : ℝ), 0))
        (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) x : ℝ) + 1)) ⊆
        Classical.choose
          ((periodicSelectedImplicitData
            (pairToPlane ((planeToPair (x : Plane)).1 + 2 * (k : ℝ), 0))).hasStrictFDerivAt.approximates_deriv_on_open_nhds) := by
  intro x hx k
  exact translated_candidate_certificate_forces_chosen_source_ball x k (hcert x hx k)

/-- A one-candidate source cover of a compact fundamental core, with every
translated source open and centred, still need not carry the candidate's
radius to its translates. This models precisely the topological information
provided by the selected strict-IFT source field. -/
theorem finite_core_source_cover_does_not_force_orbit_radius :
    (Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) ⊆ shrinkingPeriodicSource 0) ∧
    (∀ n : ℕ, IsOpen (shrinkingPeriodicSource n) ∧
      (2 * (n : ℝ)) ∈ shrinkingPeriodicSource n) ∧
    ¬ ∀ n : ℕ, Metric.ball (2 * (n : ℝ)) 1 ⊆ shrinkingPeriodicSource n := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    simp only [shrinkingPeriodicSource, Nat.cast_zero, mul_zero, zero_add,
      one_div_one, Metric.mem_ball]
    rw [Real.dist_eq]
    have hbound : |z| ≤ (1 / 2 : ℝ) := (abs_le.mpr hz)
    simpa using (lt_of_le_of_lt hbound (by norm_num : (1 / 2 : ℝ) < 1))
  · intro n
    exact ⟨shrinkingPeriodicSource_open n,
      shrinkingPeriodicSource_contains_centre n⟩
  · intro h
    obtain ⟨n, hn⟩ := shrinkingPeriodicSource_has_no_uniform_radius 1 (by norm_num)
    exact hn (h n)

end
end VPSP.N1PeriodicFiniteCandidateStrictIFTObstruction20260927

#print axioms VPSP.N1PeriodicFiniteCandidateStrictIFTObstruction20260927.translated_candidate_certificate_forces_chosen_source_ball
#print axioms VPSP.N1PeriodicFiniteCandidateStrictIFTObstruction20260927.finite_candidate_certificate_transport_forces_orbit_source_balls
#print axioms VPSP.N1PeriodicFiniteCandidateStrictIFTObstruction20260927.finite_core_source_cover_does_not_force_orbit_radius
