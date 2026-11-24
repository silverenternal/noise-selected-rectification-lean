import Research.NoiseSelectedRectification.N1PeriodicFiniteCandidateStrictIFTObstruction20260927

/-! Actual canonical certificates along finite windows of two-period
translates of finite sheet-source candidates. -/

namespace VPSP.N1PeriodicFiniteWindowActualCertificate20260927

open Set Metric
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSCanonicalCellCover
open VPSP.N1PeriodicCanonicalFiniteCandidateSheetCover20260927
open VPSP.N2PeriodicSelectedStrictIFTSource20260927

noncomputable section

/-- The literal sheet stratum point obtained by a two-period translation. -/
def sheetShift (x : periodicNSRSSkeleton.stratum (Sum.inl ())) (k : ℤ) :
    periodicNSRSSkeleton.stratum (Sum.inl ()) :=
  ⟨pairToPlane ((planeToPair (x : Plane)).1 + 2 * (k : ℝ), 0), by
    change (planeToPair (pairToPlane
      ((planeToPair (x : Plane)).1 + 2 * (k : ℝ), 0))).2 = 0
    simp [planeToPair_pairToPlane]⟩

/-- On every finite translation window, actual pointwise canonical
certificates yield one complete common grid certificate. -/
theorem finite_head_finite_shifts_common_actual_certificate
    (head : Finset (periodicNSRSSkeleton.stratum (Sum.inl ())))
    (shifts : Finset ℤ) :
    ∃ N : ℕ, ∀ x ∈ head, ∀ k ∈ shifts,
      IsReciprocalGridCanonicalOwnedCOVCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility (Sum.inl ())
        (sheetShift x k) N := by
  let j : periodicNSRSSkeleton.stratum (Sum.inl ()) → ℤ → ℕ :=
    fun x k => reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) (sheetShift x k)
  let f : periodicNSRSSkeleton.stratum (Sum.inl ()) × ℤ → ℕ :=
    fun p => j p.1 p.2
  let N := (head.product shifts).sup f
  refine ⟨N, ?_⟩
  intro x hx k hk
  have hle : f (x, k) ≤ N := by
    have hp : (x, k) ∈ head.product shifts := Finset.mem_product.mpr ⟨hx, hk⟩
    exact Finset.le_sup hp
  change j x k ≤ N at hle
  have hden : (j x k : ℝ) + 1 ≤ (N : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ hle
  have hrad : 1 / ((N : ℝ) + 1) ≤ 1 / ((j x k : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) hden
  exact isCanonicalOwnedCOVCell_mono periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility (Sum.inl ())
    (sheetShift x k)
    (reciprocalGridCanonicalOwnedCOVCellIndex_spec periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) (sheetShift x k))
    (by positivity) hrad (by positivity) hrad

/-- The selected strict-IFT source in a finite translation window has a
common actual ball, using the same index that certifies all COV fields. -/
theorem finite_head_finite_shifts_common_chosen_source_ball
    (head : Finset (periodicNSRSSkeleton.stratum (Sum.inl ())))
    (shifts : Finset ℤ) :
    ∃ N : ℕ, ∀ x ∈ head, ∀ k ∈ shifts,
      Metric.ball (sheetShift x k : Plane) (1 / ((N : ℝ) + 1)) ⊆
        Classical.choose
          ((periodicSelectedImplicitData (sheetShift x k : Plane)).hasStrictFDerivAt.approximates_deriv_on_open_nhds) := by
  obtain ⟨N, hcert⟩ := finite_head_finite_shifts_common_actual_certificate head shifts
  refine ⟨N, ?_⟩
  intro x hx k hk
  rw [← periodic_rankSelected_source_eq_chosen_approximating_neighborhood]
  exact (hcert x hx k hk).2.2.1

/-- For the literal canonical certificate, a single index works on every
translated finite-head candidate exactly when the corresponding actual least
indices are bounded. This makes the missing infinite-orbit step precise. -/
theorem finite_head_all_shifts_certificate_iff_least_indices_bounded
    (head : Finset (periodicNSRSSkeleton.stratum (Sum.inl ()))) :
    (∃ N : ℕ, ∀ x ∈ head, ∀ k : ℤ,
      IsReciprocalGridCanonicalOwnedCOVCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility (Sum.inl ())
        (sheetShift x k) N) ↔
    (∃ N : ℕ, ∀ x ∈ head, ∀ k : ℤ,
      reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ())
        (sheetShift x k) ≤ N) := by
  constructor
  · rintro ⟨N, hcert⟩
    refine ⟨N, ?_⟩
    intro x hx k
    exact reciprocalGridCanonicalOwnedCOVCellIndex_le_of_certificate
      periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ())
      (sheetShift x k) N (hcert x hx k)
  · rintro ⟨N, hindex⟩
    refine ⟨N, ?_⟩
    intro x hx k
    let j := reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) (sheetShift x k)
    have hden : (j : ℝ) + 1 ≤ (N : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ (hindex x hx k)
    have hrad : 1 / ((N : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hden
    exact isCanonicalOwnedCOVCell_mono periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility (Sum.inl ())
      (sheetShift x k)
      (reciprocalGridCanonicalOwnedCOVCellIndex_spec periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) (sheetShift x k))
      (by positivity) hrad (by positivity) hrad

/-- The finite head extracted from the genuine canonical source cover has,
for each chosen finite translation window, a common complete certificate
at every translated candidate centre. -/
theorem exists_actual_core_cover_with_finite_window_certificate
    (shifts : Finset ℤ) :
    ∃ r : ℝ, 0 < r ∧
      ∃ head : Finset (periodicNSRSSkeleton.stratum (Sum.inl ())),
        periodicFundamentalSheetCore r ⊆
          ⋃ x ∈ head,
            reciprocalGridCanonicalOwnedCOVCellSource periodicNSRSSkeleton
              periodicNSRSSkeleton_hasCleanStratumCompatibility
              periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) x ∧
        ∃ N : ℕ, ∀ x ∈ head, ∀ k ∈ shifts,
          IsReciprocalGridCanonicalOwnedCOVCell periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility (Sum.inl ())
            (sheetShift x k) N := by
  obtain ⟨r, hr, head, hcover⟩ :=
    exists_finite_actual_sheet_source_cover_fundamental_core
  obtain ⟨N, hcert⟩ := finite_head_finite_shifts_common_actual_certificate head shifts
  exact ⟨r, hr, head, hcover, N, hcert⟩

end
end VPSP.N1PeriodicFiniteWindowActualCertificate20260927

#print axioms VPSP.N1PeriodicFiniteWindowActualCertificate20260927.finite_head_finite_shifts_common_actual_certificate
#print axioms VPSP.N1PeriodicFiniteWindowActualCertificate20260927.finite_head_finite_shifts_common_chosen_source_ball
#print axioms VPSP.N1PeriodicFiniteWindowActualCertificate20260927.finite_head_all_shifts_certificate_iff_least_indices_bounded
#print axioms VPSP.N1PeriodicFiniteWindowActualCertificate20260927.exists_actual_core_cover_with_finite_window_certificate
