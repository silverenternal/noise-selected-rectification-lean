import Research.NoiseSelectedRectification.N1PeriodicCanonicalFiniteCandidateSheetCover20260927

/-! A complete grid certificate at a translated sheet centre bounds the new
least index by the original index. Equality of selectors is unnecessary. -/

namespace VPSP.N1PeriodicCanonicalFiniteCertificateTransport20260927

open Set
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSLocalCOVCell
open VPSP.N1PeriodicCanonicalSheetOnlyLowerBand20260927
open VPSP.N1PeriodicCanonicalFiniteCandidateSheetCover20260927
open VPSP.N2PeriodicCanonicalNonescapeProducer20260927

noncomputable section

/-- The Euclidean distance between two physical points is unchanged by a
common horizontal two-period translation. -/
theorem dist_pairToPlane_two_shift (k : ℤ) (p q : ℝ × ℝ) :
    dist (pairToPlane (p.1 + 2 * (k : ℝ), p.2))
      (pairToPlane (q.1 + 2 * (k : ℝ), q.2)) =
    dist (pairToPlane p) (pairToPlane q) := by
  rw [dist_eq_norm, dist_eq_norm]
  have hleft : pairToPlane (p.1 + 2 * (k : ℝ), p.2) -
      pairToPlane (q.1 + 2 * (k : ℝ), q.2) =
      pairToPlane (p.1 - q.1, p.2 - q.2) := by
    rw [← pairToPlaneLinear_apply, ← pairToPlaneLinear_apply,
      ← pairToPlaneLinear_apply, ← map_sub]
    congr 1
    ext <;> simp
  have hright : pairToPlane p - pairToPlane q =
      pairToPlane (p.1 - q.1, p.2 - q.2) := by
    rw [← pairToPlaneLinear_apply, ← pairToPlaneLinear_apply,
      ← pairToPlaneLinear_apply, ← map_sub]
    congr 1
  rw [hleft, hright]

/-- One translated *complete* COV certificate suffices to transport every
point of the original least-grid source ball into the translated original
sheet-source union. The translated least index need only be at most the
original index; no selector equality is assumed. -/
theorem translated_source_mem_sheet_union_of_candidate_certificate
    (x : periodicNSRSSkeleton.stratum (Sum.inl ())) (k : ℤ)
    (hcert : IsReciprocalGridCanonicalOwnedCOVCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility (Sum.inl ())
      ⟨pairToPlane ((planeToPair (x : Plane)).1 + 2 * (k : ℝ), 0), by
        change (planeToPair (pairToPlane
          ((planeToPair (x : Plane)).1 + 2 * (k : ℝ), 0))).2 = 0
        simp [planeToPair_pairToPlane]⟩
      (reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) x))
    (p : ℝ × ℝ)
    (hp : pairToPlane p ∈ reciprocalGridCanonicalOwnedCOVCellSource
      periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) x) :
    pairToPlane (p.1 + 2 * (k : ℝ), p.2) ∈
      periodicCanonicalSheetSourceUnion := by
  let s := (planeToPair (x : Plane)).1
  let x' : periodicNSRSSkeleton.stratum (Sum.inl ()) :=
    ⟨pairToPlane (s + 2 * (k : ℝ), 0), by
      change (planeToPair (pairToPlane (s + 2 * (k : ℝ), 0))).2 = 0
      simp [planeToPair_pairToPlane]⟩
  let N := reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) x
  have hindex : reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) x' ≤ N :=
    reciprocalGridCanonicalOwnedCOVCellIndex_le_of_certificate
      periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) x' N hcert
  have hden :
      (reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) x' : ℝ) + 1
      ≤ (N : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ hindex
  have hradius : 1 / ((N : ℝ) + 1) ≤
      1 / ((reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) x' : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) hden
  have hx : (x : Plane) = pairToPlane (s, 0) := by
    have h := pairToPlane_planeToPair (x : Plane)
    rw [← h]
    congr 1
    exact Prod.ext rfl x.property
  have hdist : dist (pairToPlane p) (pairToPlane (s, 0)) < 1 / ((N : ℝ) + 1) := by
    simpa [reciprocalGridCanonicalOwnedCOVCellSource, localCOVCellSource, hx, N]
      using hp
  have hdist' : dist (pairToPlane (p.1 + 2 * (k : ℝ), p.2)) (x' : Plane) <
      1 / ((reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) x' : ℝ) + 1) := by
    exact lt_of_eq_of_lt (dist_pairToPlane_two_shift k p (s, 0))
      (lt_of_lt_of_le hdist hradius)
  exact Set.mem_iUnion.mpr ⟨x', hdist'⟩

/-- A finite family of genuine fundamental source balls is enough for global
sheet-strip coverage if each family's complete grid certificate replays at
its translates. The translated *least* index is allowed to differ. -/
theorem finite_candidate_certificates_give_global_sheet_strip :
    ∃ r : ℝ, 0 < r ∧
      ∃ head : Finset (periodicNSRSSkeleton.stratum (Sum.inl ())),
        (periodicFundamentalSheetCore r ⊆
          ⋃ x ∈ head,
            reciprocalGridCanonicalOwnedCOVCellSource periodicNSRSSkeleton
              periodicNSRSSkeleton_hasCleanStratumCompatibility
              periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) x) ∧
        ((∀ x ∈ head, ∀ k : ℤ,
          IsReciprocalGridCanonicalOwnedCOVCell periodicNSRSSkeleton
            periodicNSRSSkeleton_hasCleanStratumCompatibility (Sum.inl ())
            ⟨pairToPlane ((planeToPair (x : Plane)).1 + 2 * (k : ℝ), 0), by
              change (planeToPair (pairToPlane
                ((planeToPair (x : Plane)).1 + 2 * (k : ℝ), 0))).2 = 0
              simp [planeToPair_pairToPlane]⟩
            (reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
              periodicNSRSSkeleton_hasCleanStratumCompatibility
              periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) x)) →
        ∀ s y : ℝ, |y| ≤ r →
          pairToPlane (s, y) ∈ periodicCanonicalSheetSourceUnion) := by
  obtain ⟨r, hr, head, hhead⟩ :=
    exists_finite_actual_sheet_source_cover_fundamental_core
  refine ⟨r, hr, head, hhead, ?_⟩
  intro hcert s y hy
  obtain ⟨k, hklo, hkhi⟩ := exists_integer_two_shift_into_fundamental_interval s
  have hcore : pairToPlane (s + 2 * (k : ℝ), y) ∈
      periodicFundamentalSheetCore r := by
    unfold periodicFundamentalSheetCore
    refine ⟨(s + 2 * (k : ℝ), y), ⟨⟨hklo, hkhi⟩, ?_⟩, rfl⟩
    exact Set.mem_Icc.mpr (abs_le.mp hy)
  rcases Set.mem_iUnion.mp (hhead hcore) with ⟨x, hx⟩
  rcases Set.mem_iUnion.mp hx with ⟨hxhead, hxsource⟩
  have h := translated_source_mem_sheet_union_of_candidate_certificate
    x (-k) (hcert x hxhead (-k)) (s + 2 * (k : ℝ), y) hxsource
  convert h using 1
  congr 1
  ext <;> simp

end
end VPSP.N1PeriodicCanonicalFiniteCertificateTransport20260927

#print axioms VPSP.N1PeriodicCanonicalFiniteCertificateTransport20260927.dist_pairToPlane_two_shift
#print axioms VPSP.N1PeriodicCanonicalFiniteCertificateTransport20260927.translated_source_mem_sheet_union_of_candidate_certificate
#print axioms VPSP.N1PeriodicCanonicalFiniteCertificateTransport20260927.finite_candidate_certificates_give_global_sheet_strip
