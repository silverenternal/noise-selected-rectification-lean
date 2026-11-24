import Research.NoiseSelectedRectification.N2PeriodicCanonicalTwoBranchNonescapeCriterion20260927
import Research.NoiseSelectedRectification.N1PeriodicActualIFTProductTranslation20260927
import Research.NoiseSelectedRectification.N1PeriodicActualIFTProductTranslation20260927
import Research.NoiseSelectedRectification.N2PeriodicIsolatedOriginalSourceUniformity20260927

/-! A conditional source-transport bridge for the periodic sheet branch.

The compact fundamental-interval strip supplied by the literal canonical
sources globalizes if (and only if, for this argument) the *literal* sheet
source union is stable under pulling back a two-shift.  This keeps the
`Classical.choose` allocation in the statement and does not infer source
equivariance from formula periodicity.
-/

namespace VPSP.N2PeriodicCanonicalSheetSourcePhaseCoverage20260927

open Set Metric
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.N1PeriodicCanonicalSheetOnlyLowerBand20260927
open VPSP.N2PeriodicCanonicalTwoBranchNonescapeCriterion20260927
open VPSP.N2PeriodicCanonicalNonescapeProducer20260927
open VPSP.N1PeriodicActualIFTProductTranslation20260927
open VPSP.N1PeriodicActualIFTProductTranslation20260927
open VPSP.N2PeriodicIsolatedOriginalSourceUniformity20260927
open VPSP.N2PeriodicFullCertificateEquivariance20260927

noncomputable section

def HasSheetSourceTwoShiftBack : Prop :=
  ∀ (k : ℤ) (x : Plane),
    periodicPlaneTwoShift k x ∈ periodicCanonicalSheetSourceUnion →
      x ∈ periodicCanonicalSheetSourceUnion

theorem global_sheet_strip_of_fundamental_strip_and_two_shift_back
    (hfund : ∃ r : ℝ, 0 < r ∧ ∀ s y : ℝ,
      s ∈ Set.Icc (0 : ℝ) 2 → |y| < r →
        pairToPlane (s, y) ∈ periodicCanonicalSheetSourceUnion)
    (hback : HasSheetSourceTwoShiftBack) :
    ∃ r : ℝ, 0 < r ∧ ∀ s y : ℝ, |y| < r →
      pairToPlane (s, y) ∈ periodicCanonicalSheetSourceUnion := by
  obtain ⟨r, hr, hfund⟩ := hfund
  refine ⟨r, hr, ?_⟩
  intro s y hy
  obtain ⟨k, hk0, hk2⟩ :=
    exists_integer_two_shift_into_fundamental_interval s
  apply hback k (pairToPlane (s, y))
  have hfundmem := hfund (s + 2 * (k : ℝ)) y
    ⟨hk0, hk2⟩ hy
  have heq : periodicPlaneTwoShift k (pairToPlane (s, y)) =
      pairToPlane (s + 2 * (k : ℝ), y) := by
    unfold periodicPlaneTwoShift
    rw [planeToPair_pairToPlane]
  rw [heq]
  exact hfundmem

theorem canonical_nonescape_of_sheet_phase_transport_and_root_bound
    (hfund : ∃ r : ℝ, 0 < r ∧ ∀ s y : ℝ,
      s ∈ Set.Icc (0 : ℝ) 2 → |y| < r →
        pairToPlane (s, y) ∈ periodicCanonicalSheetSourceUnion)
    (hback : HasSheetSourceTwoShiftBack)
    (hroot : ∃ ri : ℝ, 0 < ri ∧ ∀ n : ℤ,
      ri ≤ isolatedOriginalGridRadius n) :
    HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership := by
  obtain ⟨rs, hrs, hstrip⟩ :=
    global_sheet_strip_of_fundamental_strip_and_two_shift_back hfund hback
  obtain ⟨ri, hri, hri_bound⟩ := hroot
  exact canonical_nonescape_iff_uniform_sheet_and_isolated_grid_radius.mpr
    ⟨rs, ri, hrs, hri, hstrip, hri_bound⟩

#print axioms global_sheet_strip_of_fundamental_strip_and_two_shift_back
#print axioms canonical_nonescape_of_sheet_phase_transport_and_root_bound

end
end VPSP.N2PeriodicCanonicalSheetSourcePhaseCoverage20260927
