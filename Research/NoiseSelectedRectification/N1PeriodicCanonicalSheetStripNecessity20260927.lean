import Research.NoiseSelectedRectification.N2PeriodicCanonicalNonescapeProducer20260927
import Research.NoiseSelectedRectification.P2NSRSPeriodicP1Calibration
import Research.NoiseSelectedRectification.P2NSRSPeriodicExplicitNonescape

/-!
The literal periodic residual is uniformly small on a thin strip around the
entire noncompact zero sheet.  Hence canonical near-level nonescape forces the
actual least-grid source union to contain one whole strip.  This is a necessary
condition on the original allocation, not a replacement allocation or an
additional nonescape assumption.
-/

namespace VPSP.N1PeriodicCanonicalSheetStripNecessity20260927

open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSPeriodicExplicitNonescape

noncomputable section

/-- On the whole sheet band the true squared residual has a uniform
quadratic upper bound, independent of the tangential coordinate. -/
theorem periodicMixedEnergy_le_four_mul_height_sq
    (s y : ℝ) (hy : |y| ≤ 1 / 4) :
    periodicMixedEnergy (s, y) ≤ 4 * y ^ 2 := by
  rw [periodicMixedEnergy_on_sheet]
  have hsin : Real.sin (Real.pi * s) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_le_one (Real.pi * s)]
  have hylo : -(1 / 4 : ℝ) ≤ y := (abs_le.mp hy).1
  have hyhi : y ≤ (1 / 4 : ℝ) := (abs_le.mp hy).2
  have hnormal : (y - 1) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (y + 1 / 4)]
  have hfactor : Real.sin (Real.pi * s) ^ 2 + (y - 1) ^ 2 ≤ 4 := by
    nlinarith
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hfactor (sq_nonneg y)

/-- A fixed vertical strip is a residual sublevel uniformly over the
noncompact sheet. -/
theorem periodicNSRS_sheetStrip_small_residual
    (s y level : ℝ)
    (hy : |y| < min (1 / 4) (level / 2)) :
    ‖periodicNSRSSkeleton.residual (pairToPlane (s, y))‖ < level := by
  have hyquarter : |y| ≤ (1 / 4 : ℝ) :=
    (lt_of_lt_of_le hy (min_le_left _ _)).le
  have hysmall : |y| < level / 2 := lt_of_lt_of_le hy (min_le_right _ _)
  have henergy := periodicMixedEnergy_le_four_mul_height_sq s y hyquarter
  have hsquare : ‖periodicNSRSSkeleton.residual (pairToPlane (s, y))‖ ^ 2 ≤
      4 * y ^ 2 := by
    simpa [VPSP.P2NSRSPromotedComplementTail.residualEnergy] using
      ((periodicNSRS_residualEnergy_pairToPlane (s, y)).trans_le henergy)
  have hnorm : 0 ≤ ‖periodicNSRSSkeleton.residual (pairToPlane (s, y))‖ := norm_nonneg _
  have hbound : ‖periodicNSRSSkeleton.residual (pairToPlane (s, y))‖ ≤ 2 * |y| := by
    apply (sq_le_sq₀ hnorm (by positivity)).mp
    nlinarith [sq_abs y]
  linarith

/-- The independently constructed explicit periodic physical region does
contain a fixed sheet strip. The corresponding statement for the original
canonical source union is the missing comparison. -/
theorem explicitPhysicalRegion_contains_sheet_strip
    (s y : ℝ) (hy : |y| < 1 / 8) :
    pairToPlane (s, y) ∈ periodicNSRSExplicitPhysicalRegion := by
  apply periodicNSRS_lowEnergy_mem_explicitPhysicalRegion
  have hbound := periodicMixedEnergy_le_four_mul_height_sq s y
    (show |y| ≤ (1 / 4 : ℝ) by linarith)
  rw [periodicNSRS_residualEnergy_pairToPlane]
  have hsq : y ^ 2 < (1 / 8 : ℝ) ^ 2 := by
    have hmul : 0 < ((1 / 8 : ℝ) - |y|) * ((1 / 8 : ℝ) + |y|) :=
      mul_pos (sub_pos.mpr hy) (by positivity)
    nlinarith [sq_abs y]
  linarith

/-- The claimed canonical nonescape certificate entails one uniform physical
sheet strip in the *actual* least reciprocal-grid source union. -/
theorem canonical_nonescape_forces_uniform_sheet_strip
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership) :
    ∃ r : ℝ, 0 < r ∧ ∀ s y : ℝ, |y| < r →
      pairToPlane (s, y) ∈ canonicalPhysicalRegion periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership := by
  let level := Classical.choose hnonescape
  have hlevel : 0 < level := (Classical.choose_spec hnonescape).1
  refine ⟨min (1 / 4) (level / 2), by positivity, ?_⟩
  intro s y hy
  exact (Classical.choose_spec hnonescape).2 _
    (periodicNSRS_sheetStrip_small_residual s y level hy)

/-- An arbitrarily thin uncovered point above the zero sheet is a precise
falsification criterion for the original canonical nonescape proposition. -/
theorem no_canonical_nonescape_of_uncovered_arbitrarily_thin_sheet_points
    (hholes : ∀ r : ℝ, 0 < r → ∃ s y : ℝ, |y| < r ∧
      pairToPlane (s, y) ∉ canonicalPhysicalRegion periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership) :
    ¬ HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership := by
  intro hnonescape
  obtain ⟨r, hr, hstrip⟩ := canonical_nonescape_forces_uniform_sheet_strip hnonescape
  obtain ⟨s, y, hy, houtside⟩ := hholes r hr
  exact houtside (hstrip s y hy)

end
end VPSP.N1PeriodicCanonicalSheetStripNecessity20260927

#print axioms VPSP.N1PeriodicCanonicalSheetStripNecessity20260927.periodicMixedEnergy_le_four_mul_height_sq
#print axioms VPSP.N1PeriodicCanonicalSheetStripNecessity20260927.periodicNSRS_sheetStrip_small_residual
#print axioms VPSP.N1PeriodicCanonicalSheetStripNecessity20260927.explicitPhysicalRegion_contains_sheet_strip
#print axioms VPSP.N1PeriodicCanonicalSheetStripNecessity20260927.canonical_nonescape_forces_uniform_sheet_strip
#print axioms VPSP.N1PeriodicCanonicalSheetStripNecessity20260927.no_canonical_nonescape_of_uncovered_arbitrarily_thin_sheet_points
