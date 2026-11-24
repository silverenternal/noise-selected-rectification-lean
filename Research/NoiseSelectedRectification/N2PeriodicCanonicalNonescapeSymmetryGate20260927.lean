import Research.NoiseSelectedRectification.N2PeriodicFullCertificateEquivariance20260927

/-! The exact selected-source symmetry gate for globalizing the compact
periodic residual gap. The hypothesis is about the literal least-grid union. -/

namespace VPSP.N2PeriodicCanonicalNonescapeSymmetryGate20260927

open Set
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.N2PeriodicCanonicalNonescapeProducer20260927
open VPSP.N2PeriodicFullCertificateEquivariance20260927

noncomputable section

/-- Two-shift invariance of the actual Euclidean residual follows from the
literal periodic forward map. -/
theorem periodicNSRSSkeleton_residual_two_shift (k : ℤ) (x : Plane) :
    periodicNSRSSkeleton.residual (periodicPlaneTwoShift k x) =
      periodicNSRSSkeleton.residual x := by
  change periodicPlaneForward (periodicPlaneTwoShift k x) - periodicPlaneTarget =
    periodicPlaneForward x - periodicPlaneTarget
  rw [periodicPlaneForward_two_shift]

/-- A low-residual point can be shifted into the fixed compact core. -/
theorem small_residual_two_shift_mem_compact_core (x : Plane)
    (hsmall : ‖periodicNSRSSkeleton.residual x‖ < 1 / 8) :
    ∃ k : ℤ, periodicPlaneTwoShift k x ∈ periodicFundamentalCompactCore := by
  let s := (planeToPair x).1
  let y := (planeToPair x).2
  obtain ⟨k, hk0, hk2⟩ := exists_integer_two_shift_into_fundamental_interval s
  refine ⟨k, ?_⟩
  have hband := periodicNSRSSkeleton_small_residual_forces_vertical_bands x hsmall
  have hy : -(1 / 4 : ℝ) ≤ y ∧ y ≤ 5 / 4 := by
    rcases hband with h | h
    · have hh := abs_lt.mp h
      dsimp [y]
      constructor <;> linarith
    · have hh := abs_lt.mp h
      dsimp [y]
      constructor <;> linarith
  unfold periodicFundamentalCompactCore
  refine ⟨(s + 2 * (k : ℝ), y), ?_, ?_⟩
  · simp only [Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨hk0, hk2⟩, by constructor <;> nlinarith [hy.1, hy.2]⟩
  · simp [periodicPlaneTwoShift, s, y]

/-- Once the actual least-grid source union is stable when shifted back,
compactness gives a global positive residual barrier. This isolates the only
source-side symmetry missing from the F-side periodic argument. -/
theorem periodic_hasCanonicalNearLevelNonescape_of_source_two_shift_back
    (hsource : ∀ (k : ℤ) (x : Plane),
      periodicPlaneTwoShift k x ∈
        canonicalPhysicalRegion periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership →
      x ∈ canonicalPhysicalRegion periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership) :
    HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership := by
  obtain ⟨δ, hδ, hgap⟩ := periodic_compact_core_canonical_gap
    periodicFundamentalCompactCore isCompact_periodicFundamentalCompactCore
  refine ⟨min δ (1 / 8), lt_min hδ (by norm_num), ?_⟩
  intro x hx
  have hxδ : ‖periodicNSRSSkeleton.residual x‖ < δ :=
    lt_of_lt_of_le hx (min_le_left _ _)
  have hxsmall : ‖periodicNSRSSkeleton.residual x‖ < 1 / 8 :=
    lt_of_lt_of_le hx (min_le_right _ _)
  obtain ⟨k, hk⟩ := small_residual_two_shift_mem_compact_core x hxsmall
  apply hsource k x
  apply hgap (periodicPlaneTwoShift k x) hk
  simpa only [periodicNSRSSkeleton_residual_two_shift] using hxδ

end
end VPSP.N2PeriodicCanonicalNonescapeSymmetryGate20260927

#print axioms VPSP.N2PeriodicCanonicalNonescapeSymmetryGate20260927.periodicNSRSSkeleton_residual_two_shift
#print axioms VPSP.N2PeriodicCanonicalNonescapeSymmetryGate20260927.small_residual_two_shift_mem_compact_core
#print axioms VPSP.N2PeriodicCanonicalNonescapeSymmetryGate20260927.periodic_hasCanonicalNearLevelNonescape_of_source_two_shift_back
