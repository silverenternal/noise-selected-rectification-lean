import Research.NoiseSelectedRectification.P2NSRSPeriodicCleanCompatibility
import Research.NoiseSelectedRectification.P2NSRSCanonicalPhysicalRegion

/-! A literal F-side low-residual localization atom for the periodic NSR-S witness.
This file does not identify the physical bands with the least reciprocal-grid
canonical sources. -/

namespace VPSP.N2PeriodicCanonicalNonescapeProducer20260927

open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSPeriodicCleanCompatibility

noncomputable section

/-- The second coordinate of the literal periodic residual excludes the
physical gap between the sheet and isolated-root levels uniformly in s. -/
theorem periodicMixedForward_small_second_forces_vertical_bands
    (z : ℝ × ℝ)
    (hsmall : |(periodicMixedForward z).2| < 1 / 8) :
    |z.2| < 1 / 4 ∨ |z.2 - 1| < 1 / 4 := by
  have hlo : -(1 / 8 : ℝ) < z.2 * (z.2 - 1) := by
    simpa [periodicMixedForward] using (abs_lt.mp hsmall).1
  have hhi : z.2 * (z.2 - 1) < (1 / 8 : ℝ) := by
    simpa [periodicMixedForward] using (abs_lt.mp hsmall).2
  by_cases hleft : z.2 ≤ -(1 / 4 : ℝ)
  · nlinarith [sq_nonneg z.2]
  have hleftge : -(1 / 4 : ℝ) < z.2 := lt_of_not_ge hleft
  by_cases hright : z.2 < (1 / 4 : ℝ)
  · left
    rw [abs_lt]
    constructor <;> linarith
  have hrightge : (1 / 4 : ℝ) ≤ z.2 := le_of_not_gt hright
  by_cases hmiddle : z.2 ≤ (3 / 4 : ℝ)
  · have hfactor : (z.2 - 1 / 4) * (z.2 - 3 / 4) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    nlinarith
  have hmiddlege : (3 / 4 : ℝ) < z.2 := lt_of_not_ge hmiddle
  by_cases hfar : z.2 < (5 / 4 : ℝ)
  · right
    rw [abs_lt]
    constructor <;> linarith
  · nlinarith [sq_nonneg (z.2 - 1)]

/-- In the isolated-height band, the first residual coordinate forces a
uniformly small periodic phase. This is still a physical-envelope fact. -/
theorem periodicMixedForward_small_coordinates_forces_sheet_or_phase_band
    (z : ℝ × ℝ)
    (hfirst : |(periodicMixedForward z).1| < 1 / 8)
    (hsecond : |(periodicMixedForward z).2| < 1 / 8) :
    |z.2| < 1 / 4 ∨
      (|z.2 - 1| < 1 / 4 ∧ |Real.sin (Real.pi * z.1)| < 1 / 4) := by
  rcases periodicMixedForward_small_second_forces_vertical_bands z hsecond with
    hsheet | hroot
  · exact Or.inl hsheet
  right
  refine ⟨hroot, ?_⟩
  have hy : (3 / 4 : ℝ) < z.2 := by
    have := (abs_lt.mp hroot).1
    linarith
  have hyabs : |z.2| = z.2 := abs_of_pos (by linarith)
  have hproduct : z.2 * |Real.sin (Real.pi * z.1)| < 1 / 8 := by
    simpa only [periodicMixedForward, abs_mul, hyabs] using hfirst
  by_contra hsin
  have hsinle : (1 / 4 : ℝ) ≤ |Real.sin (Real.pi * z.1)| := le_of_not_gt hsin
  have hnonneg := mul_nonneg (show 0 ≤ z.2 - 3 / 4 by linarith)
    (show 0 ≤ |Real.sin (Real.pi * z.1)| - 1 / 4 by linarith)
  nlinarith

/-- The same localization for the actual Euclidean NSR-S residual. -/
theorem periodicNSRSSkeleton_small_residual_forces_vertical_bands
    (x : Plane) (hsmall : ‖periodicNSRSSkeleton.residual x‖ < 1 / 8) :
    |(planeToPair x).2| < 1 / 4 ∨
      |(planeToPair x).2 - 1| < 1 / 4 := by
  have hcoordinate : |(periodicMixedForward (planeToPair x)).2| < 1 / 8 := by
    have hle := abs_planeToPair_snd_le_norm (periodicNSRSSkeleton.residual x)
    have hzero : periodicPlaneTarget = 0 := by
      simp [periodicPlaneTarget, pairToPlane]
    simpa only [NSRSFibreSkeleton.residual, periodicNSRSSkeleton,
      periodicPlaneForward, hzero, sub_zero, planeToPair_pairToPlane] using
        lt_of_le_of_lt hle hsmall
  exact periodicMixedForward_small_second_forces_vertical_bands
    (planeToPair x) hcoordinate

/-- The actual Euclidean residual localizes to a uniform sheet band or a
uniform isolated-height/phase band. -/
theorem periodicNSRSSkeleton_small_residual_forces_sheet_or_phase_band
    (x : Plane) (hsmall : ‖periodicNSRSSkeleton.residual x‖ < 1 / 8) :
    |(planeToPair x).2| < 1 / 4 ∨
      (|(planeToPair x).2 - 1| < 1 / 4 ∧
        |Real.sin (Real.pi * (planeToPair x).1)| < 1 / 4) := by
  have hzero : periodicPlaneTarget = 0 := by
    simp [periodicPlaneTarget, pairToPlane]
  have hfirst := abs_planeToPair_fst_le_norm (periodicNSRSSkeleton.residual x)
  have hsecond := abs_planeToPair_snd_le_norm (periodicNSRSSkeleton.residual x)
  have hf : |(periodicMixedForward (planeToPair x)).1| < 1 / 8 := by
    simpa only [NSRSFibreSkeleton.residual, periodicNSRSSkeleton,
      periodicPlaneForward, hzero, sub_zero, planeToPair_pairToPlane] using
        lt_of_le_of_lt hfirst hsmall
  have hs : |(periodicMixedForward (planeToPair x)).2| < 1 / 8 := by
    simpa only [NSRSFibreSkeleton.residual, periodicNSRSSkeleton,
      periodicPlaneForward, hzero, sub_zero, planeToPair_pairToPlane] using
        lt_of_le_of_lt hsecond hsmall
  exact periodicMixedForward_small_coordinates_forces_sheet_or_phase_band
    (planeToPair x) hf hs

/-- A uniform complete grid certificate on the sheet yields a uniform
physical ball around every point of that noncompact sheet. The antecedent is
the actual full canonical COV predicate, including its strict-IFT source. -/
theorem periodic_sheet_uniform_grid_certificate_gives_ball_cover
    (N : ℕ)
    (hcert : ∀ s : ℝ,
      IsReciprocalGridCanonicalOwnedCOVCell periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility (Sum.inl ())
        ⟨pairToPlane (s, 0), by
          change (planeToPair (pairToPlane (s, 0))).2 = 0
          simp [planeToPair_pairToPlane]⟩ N)
    (s : ℝ) (x : Plane)
    (hnear : dist x (pairToPlane (s, 0)) < 1 / ((N : ℝ) + 1)) :
    x ∈ canonicalPhysicalRegion periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership := by
  let center : periodicNSRSSkeleton.stratum (Sum.inl ()) :=
    ⟨pairToPlane (s, 0), by
      change (planeToPair (pairToPlane (s, 0))).2 = 0
      simp [planeToPair_pairToPlane]⟩
  have hindex := reciprocalGridCanonicalOwnedCOVCellIndex_le_of_certificate
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) center N (hcert s)
  have hden :
      (reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) center : ℝ) + 1
        ≤ (N : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ hindex
  have hradius : 1 / ((N : ℝ) + 1) ≤
      1 / ((reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ()) center : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) hden
  refine Set.mem_iUnion.mpr ⟨Sum.inl (), Set.mem_iUnion.mpr ⟨center, ?_⟩⟩
  change x ∈ Metric.ball (center : Plane) _
  exact (Metric.mem_ball.mpr (by simpa [dist_comm] using lt_of_lt_of_le hnear hradius))

/-- Exact remaining F-to-source gate. The premise concerns the literal
least-grid canonical union, not an independently chosen physical tube. -/
theorem periodic_nonescape_of_actual_canonical_phase_band_coverage
    (hcover : ∀ x : Plane,
      (|(planeToPair x).2| < 1 / 4 ∨
        (|(planeToPair x).2 - 1| < 1 / 4 ∧
          |Real.sin (Real.pi * (planeToPair x).1)| < 1 / 4)) →
      x ∈ canonicalPhysicalRegion periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership) :
    HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership := by
  refine ⟨1 / 8, by norm_num, ?_⟩
  intro x hx
  exact hcover x (periodicNSRSSkeleton_small_residual_forces_sheet_or_phase_band x hx)

/-- Compact-core nonescape is automatic for any continuous residual once its
zero set lies in an open physical region. This isolates the genuinely
noncompact part of the periodic problem. -/
theorem compact_core_residual_gap
    {X : Type*} [TopologicalSpace X]
    (K U : Set X) (f : X → Plane)
    (hK : IsCompact K) (hU : IsOpen U) (hf : Continuous f)
    (hzero : ∀ x ∈ K, f x = 0 → x ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ‖f x‖ < δ → x ∈ U := by
  have hcompact : IsCompact (K \ U) := hK.diff hU
  have hpositive : ∀ x ∈ K \ U, (0 : ℝ) < ‖f x‖ := by
    intro x hx
    have hxK : x ∈ K := hx.1
    have hxU : x ∉ U := hx.2
    have hne : f x ≠ 0 := fun heq => hxU (hzero x hxK heq)
    exact norm_pos_iff.mpr hne
  obtain ⟨δ, hδ, hbound⟩ :=
    hcompact.exists_forall_le' (continuous_norm.comp hf).continuousOn hpositive
  refine ⟨δ, hδ, ?_⟩
  intro x hx hsmall
  by_contra hxU
  exact (not_lt_of_ge (hbound x ⟨hx, hxU⟩)) hsmall

/-- Every compact piece of the literal periodic model already has a residual
barrier outside the actual canonical source union. -/
theorem periodic_compact_core_canonical_gap
    (K : Set Plane) (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K,
      ‖periodicNSRSSkeleton.residual x‖ < δ →
        x ∈ canonicalPhysicalRegion periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership := by
  apply compact_core_residual_gap K
    (canonicalPhysicalRegion periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    periodicNSRSSkeleton.residual hK
    (isOpen_canonicalPhysicalRegion periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
  · change Continuous (fun x => periodicPlaneForward x - periodicPlaneTarget)
    exact contDiff_periodicPlaneForward.continuous.sub continuous_const
  · intro x _ hx
    exact zeroFibre_subset_canonicalPhysicalRegion periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hx

/-- This is the exact compact-fundamental-domain gluing step. The open-region
equivariance hypothesis is separate from residual equivariance: selecting
strict-IFT source germs need not preserve the formula's periodicity. -/
theorem compact_core_gap_globalizes_under_source_equivariance
    {X : Type*} [TopologicalSpace X]
    (K U : Set X) (f : X → Plane) (T : ℤ → X → X)
    (hK : IsCompact K) (hU : IsOpen U) (hf : Continuous f)
    (hzero : ∀ x ∈ K, f x = 0 → x ∈ U)
    (hfundamental : ∀ x : X, ∃ k : ℤ, T k x ∈ K)
    (hfperiodic : ∀ (k : ℤ) (x : X), f (T k x) = f x)
    (hUback : ∀ (k : ℤ) (x : X), T k x ∈ U → x ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ‖f x‖ < δ → x ∈ U := by
  obtain ⟨δ, hδ, hgap⟩ := compact_core_residual_gap K U f hK hU hf hzero
  refine ⟨δ, hδ, ?_⟩
  intro x hx
  obtain ⟨k, hk⟩ := hfundamental x
  exact hUback k x (hgap (T k x) hk (by simpa [hfperiodic k x] using hx))

/-- Every horizontal coordinate has an integer two-shift into a fixed
closed fundamental interval. This step uses no canonical-source choice. -/
theorem exists_integer_two_shift_into_fundamental_interval (s : ℝ) :
    ∃ k : ℤ, 0 ≤ s + 2 * (k : ℝ) ∧ s + 2 * (k : ℝ) ≤ 2 := by
  let k : ℤ := -⌊s / 2⌋
  have hfloor : (⌊s / 2⌋ : ℝ) ≤ s / 2 := Int.floor_le _
  have hceil : s / 2 < (⌊s / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨k, ?_⟩
  dsimp [k]
  push_cast
  constructor <;> linarith

/-- The explicit compact rectangle that contains every sufficiently
low-residual point after a suitable horizontal two-shift. -/
def periodicFundamentalCompactCore : Set Plane :=
  pairToPlane '' ((Set.Icc (0 : ℝ) 2) ×ˢ (Set.Icc (-1 / 4 : ℝ) (5 / 4)))

theorem isCompact_periodicFundamentalCompactCore :
    IsCompact periodicFundamentalCompactCore := by
  exact (isCompact_Icc.prod isCompact_Icc).image contDiff_pairToPlane.continuous

end
end VPSP.N2PeriodicCanonicalNonescapeProducer20260927

#print axioms VPSP.N2PeriodicCanonicalNonescapeProducer20260927.periodicMixedForward_small_second_forces_vertical_bands
#print axioms VPSP.N2PeriodicCanonicalNonescapeProducer20260927.periodicMixedForward_small_coordinates_forces_sheet_or_phase_band
#print axioms VPSP.N2PeriodicCanonicalNonescapeProducer20260927.periodicNSRSSkeleton_small_residual_forces_vertical_bands
#print axioms VPSP.N2PeriodicCanonicalNonescapeProducer20260927.periodicNSRSSkeleton_small_residual_forces_sheet_or_phase_band
#print axioms VPSP.N2PeriodicCanonicalNonescapeProducer20260927.periodic_sheet_uniform_grid_certificate_gives_ball_cover
#print axioms VPSP.N2PeriodicCanonicalNonescapeProducer20260927.periodic_nonescape_of_actual_canonical_phase_band_coverage
#print axioms VPSP.N2PeriodicCanonicalNonescapeProducer20260927.compact_core_residual_gap
#print axioms VPSP.N2PeriodicCanonicalNonescapeProducer20260927.periodic_compact_core_canonical_gap
#print axioms VPSP.N2PeriodicCanonicalNonescapeProducer20260927.compact_core_gap_globalizes_under_source_equivariance
#print axioms VPSP.N2PeriodicCanonicalNonescapeProducer20260927.exists_integer_two_shift_into_fundamental_interval
#print axioms VPSP.N2PeriodicCanonicalNonescapeProducer20260927.isCompact_periodicFundamentalCompactCore
