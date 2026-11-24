import Research.NoiseSelectedRectification.N2PeriodicActualChartRecenteredOverlap20260927
import Research.NoiseSelectedRectification.P2NSRSCanonicalGridCOV

/-! A concrete geometric restriction on the original least-grid sheet
sources. The actual rank-selected chart folds the unit ball at every even
integer sheet centre, so no complete radius-one COV certificate exists
there. This concerns Mathlib's literal chosen-source canonical atlas. -/

namespace VPSP.N1PeriodicActualEvenSheetGridRadiusUpper20260927

open Set Metric
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSPeriodicSheetDerivative
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.N2PeriodicActualSheetChartModelIdentification20260927
open VPSP.N2PeriodicActualChartRecenteredOverlap20260927
open VPSP.N2PeriodicSheetCenteredChartModelSupport20260927

noncomputable section

def evenSheetBase (n : ℤ) : Plane := pairToPlane (((2*n : ℤ) : ℝ), 0)

def evenSheetStratumPoint (n : ℤ) :
    periodicNSRSSkeleton.stratum (Sum.inl ()) :=
  ⟨evenSheetBase n, by
    change (planeToPair (evenSheetBase n)).2 = 0
    simp [evenSheetBase, planeToPair_pairToPlane]⟩

private theorem folded_chart_points (n : ℤ) :
    localCOVCellChart periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      (evenSheetBase n)
      (canonicalTargetToAmbient periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility (evenSheetBase n))
      (pairToPlane (((2*n : ℤ) : ℝ), 1/4)) =
    localCOVCellChart periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      (evenSheetBase n)
      (canonicalTargetToAmbient periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility (evenSheetBase n))
      (pairToPlane (((2*n : ℤ) : ℝ), 3/4)) := by
  have hleft := actual_periodic_sheet_chart_even_translation n 0 (1/4)
  have hright := actual_periodic_sheet_chart_even_translation n 0 (3/4)
  change _ = _
  rw [show localCOVCellChart periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility (evenSheetBase n)
      (canonicalTargetToAmbient periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility (evenSheetBase n))
      (pairToPlane (((2*n : ℤ) : ℝ), 1/4)) =
      localCOVCellChart periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        (pairToPlane (periodicSheetPoint 0))
        (canonicalTargetToAmbient periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          (pairToPlane (periodicSheetPoint 0)))
        (pairToPlane (0,1/4)) by simpa [evenSheetBase, periodicSheetPoint] using hleft]
  rw [show localCOVCellChart periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility (evenSheetBase n)
      (canonicalTargetToAmbient periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility (evenSheetBase n))
      (pairToPlane (((2*n : ℤ) : ℝ), 3/4)) =
      localCOVCellChart periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        (pairToPlane (periodicSheetPoint 0))
        (canonicalTargetToAmbient periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          (pairToPlane (periodicSheetPoint 0)))
        (pairToPlane (0,3/4)) by simpa [evenSheetBase, periodicSheetPoint] using hright]
  rw [periodic_actual_canonical_sheet_chart_eq_model,
    periodic_actual_canonical_sheet_chart_eq_model]
  norm_num [periodicSheetCenteredChartModel, pairToPlane]

private theorem folded_points_mem_unit_ball (n : ℤ) :
    pairToPlane (((2*n : ℤ) : ℝ), 1/4) ∈ Metric.ball (evenSheetBase n) 1 ∧
    pairToPlane (((2*n : ℤ) : ℝ), 3/4) ∈ Metric.ball (evenSheetBase n) 1 := by
  have hnorm (r : ℝ) (hr : 0 ≤ r) : ‖pairToPlane (0, r)‖ = r := by
    have hsq := norm_sq_pairToPlane 0 r
    nlinarith [norm_nonneg (pairToPlane (0, r))]
  have hsub (r : ℝ) :
      pairToPlane (((2*n : ℤ) : ℝ), r) - evenSheetBase n =
        pairToPlane (0,r) := by
    dsimp [evenSheetBase]
    rw [← pairToPlaneLinear_apply, ← pairToPlaneLinear_apply,
      ← pairToPlaneLinear_apply, ← map_sub]
    congr 1
    ext <;> simp
  constructor
  · change ‖pairToPlane (((2*n : ℤ) : ℝ), 1/4) - evenSheetBase n‖ < 1
    rw [hsub, hnorm]
    · norm_num
    · norm_num
  · change ‖pairToPlane (((2*n : ℤ) : ℝ), 3/4) - evenSheetBase n‖ < 1
    rw [hsub, hnorm]
    · norm_num
    · norm_num

theorem even_sheet_gridIndex_pos (n : ℤ) :
    0 < reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ())
      (evenSheetStratumPoint n) := by
  let j := reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ())
    (evenSheetStratumPoint n)
  by_contra hpos
  have hj : j = 0 := Nat.eq_zero_of_not_pos hpos
  have hcert := reciprocalGridCanonicalOwnedCOVCellIndex_spec
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ())
    (evenSheetStratumPoint n)
  change IsReciprocalGridCanonicalOwnedCOVCell periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility (Sum.inl ())
    (evenSheetStratumPoint n) j at hcert
  rw [hj] at hcert
  have hcert1 : IsCanonicalOwnedCOVCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility (Sum.inl ())
      (evenSheetStratumPoint n) 1 1 := by
    simpa [IsReciprocalGridCanonicalOwnedCOVCell] using hcert
  have hinj := hcert1.2.2.2.2.1
  change Set.InjOn
    (localCOVCellChart periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      (evenSheetBase n)
      (canonicalTargetToAmbient periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility (evenSheetBase n)))
    (Metric.ball (evenSheetBase n) 1) at hinj
  have hpair := folded_points_mem_unit_ball n
  have heq := hinj hpair.1 hpair.2 (folded_chart_points n)
  have hcoords := congrArg planeToPair heq
  norm_num [planeToPair_pairToPlane] at hcoords

theorem even_sheet_canonical_radius_le_half (n : ℤ) :
    1 / ((reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ())
      (evenSheetStratumPoint n) : ℝ) + 1) ≤ (1/2 : ℝ) := by
  have hpos := even_sheet_gridIndex_pos n
  have hden : (2 : ℝ) ≤
      (reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ())
        (evenSheetStratumPoint n) : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ hpos
  exact one_div_le_one_div_of_le (by norm_num) hden

/-- The actual even-centred source excludes its height-one-half boundary
point. This is an own-source statement; another sheet source may still cover
the point in the full canonical union. -/
theorem even_sheet_half_height_not_mem_own_source (n : ℤ) :
    pairToPlane (((2*n : ℤ) : ℝ), 1/2) ∉
      reciprocalGridCanonicalOwnedCOVCellSource periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inl ())
        (evenSheetStratumPoint n) := by
  intro hmem
  have hr := even_sheet_canonical_radius_le_half n
  have hdist : dist (pairToPlane (((2*n : ℤ) : ℝ), 1/2))
      (evenSheetBase n) < (1/2 : ℝ) := by
    exact lt_of_lt_of_le (by simpa [reciprocalGridCanonicalOwnedCOVCellSource,
      localCOVCellSource, evenSheetStratumPoint] using hmem) hr
  have hsub : pairToPlane (((2*n : ℤ) : ℝ), 1/2) - evenSheetBase n =
      pairToPlane (0,1/2) := by
    dsimp [evenSheetBase]
    rw [← pairToPlaneLinear_apply, ← pairToPlaneLinear_apply,
      ← pairToPlaneLinear_apply, ← map_sub]
    congr 1
    ext <;> simp
  rw [dist_eq_norm, hsub] at hdist
  have hsq := norm_sq_pairToPlane 0 (1/2)
  nlinarith [norm_nonneg (pairToPlane (0,1/2))]

end
end VPSP.N1PeriodicActualEvenSheetGridRadiusUpper20260927

#print axioms VPSP.N1PeriodicActualEvenSheetGridRadiusUpper20260927.even_sheet_gridIndex_pos
#print axioms VPSP.N1PeriodicActualEvenSheetGridRadiusUpper20260927.even_sheet_canonical_radius_le_half
#print axioms VPSP.N1PeriodicActualEvenSheetGridRadiusUpper20260927.even_sheet_half_height_not_mem_own_source
