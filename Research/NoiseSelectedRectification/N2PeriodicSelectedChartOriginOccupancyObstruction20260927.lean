import Research.NoiseSelectedRectification.N2PeriodicSelectedImageMultiplicityBridge20260927

/-! An obstruction to a pointwise uniform chart-image occupancy bound: every
selected cell that retains its own zero-fibre base sends that base to the same
chart point, the ambient origin. -/

namespace VPSP.N2PeriodicSelectedChartOriginOccupancyObstruction20260927

open Set MeasureTheory
open scoped ENNReal BigOperators
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1RankSelectedProductCoV
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSLocalCOVCell
open VPSP.N2SelectedCellGapGeometry20260926

noncomputable section

/-- At an original canonical allocation base, the actual selected square
coordinate is the ambient origin. This is the literal chart, with its
canonical derivative-derived target ambientization. -/
theorem periodicOriginalSelected_chart_maps_base_to_zero
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    localCOVCellChart periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      (nearLevelCanonicalAllocationBase periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n : Plane)
      (nearLevelCanonicalAllocationTargetToAmbient periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)
      (nearLevelCanonicalAllocationBase periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n : Plane) = 0 := by
  let x : Plane := nearLevelCanonicalAllocationBase periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  let e := nearLevelCanonicalAllocationTargetToAmbient periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  have hx : periodicNSRSSkeleton.forward x = 0 := by
    have h := forward_eq_target_of_mem_stratum periodicNSRSSkeleton
      (nearLevelCanonicalAllocationLabel periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)
      (nearLevelCanonicalAllocationBase periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).property
    convert h using 1
    ext i
    fin_cases i <;> simp [periodicNSRSSkeleton, periodicPlaneTarget, pairToPlane]
  have hprod : rankSelectedOrthogonalProductChart periodicNSRSSkeleton.forward
      (periodicNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x x = 0 := by
    apply Prod.ext
    · rw [rankSelectedOrthogonalProductChart_fst, hx]
      simp
    · rw [rankSelectedOrthogonalProductChart_snd]
      simp
  change e (rankSelectedOrthogonalProductChart periodicNSRSSkeleton.forward
    (periodicNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x x) = 0
  rw [hprod]
  exact e.map_zero

/-- The canonical source base is retained by least-index allocation precisely
when this predicate holds. It is not automatic from source membership. -/
def periodicOriginalSelectedSelfOwnedBase
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) : Prop :=
  (nearLevelCanonicalAllocationBase periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n : Plane) ∈
    nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n

/-- Every self-owned original centre contributes one unit of chart-image
occupancy at the same physical chart point, the origin. -/
theorem periodicOriginalSelected_zero_mem_chartImage_of_selfOwned
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    (hself : periodicOriginalSelectedSelfOwnedBase hnonescape hne n) :
    (0 : Plane) ∈ selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n := by
  unfold selectedCellChartImage
  exact ⟨_, hself,
    periodicOriginalSelected_chart_maps_base_to_zero hnonescape hne n⟩

/-- If infinitely many actual selected centres retain their own base, the
original selected chart-image occupancy at zero is infinite. In that case
no finite pointwise multiplicity constant can instantiate the integration
bridge. This theorem does not assert that self-ownership infinitude holds for
the opaque chosen enumeration. -/
theorem periodicOriginalSelected_chartImage_occupancy_top_of_infinite_selfOwned
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (hinfinite : ({n : ℕ | periodicOriginalSelectedSelfOwnedBase hnonescape hne n} : Set ℕ).Infinite) :
    (∑' n : ℕ,
      (selectedCellChartImage periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).indicator
          (fun _ => (1 : ℝ≥0∞)) (0 : Plane)) = ∞ := by
  let S : Set ℕ := {n | periodicOriginalSelectedSelfOwnedBase hnonescape hne n}
  letI : Infinite S := hinfinite.to_subtype
  have hsub : (∑' n : ℕ, S.indicator (fun _ => (1 : ℝ≥0∞)) n) = ∞ := by
    rw [← tsum_subtype]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  have hterm : ∀ n : ℕ,
      S.indicator (fun _ => (1 : ℝ≥0∞)) n ≤
        (selectedCellChartImage periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).indicator
            (fun _ => (1 : ℝ≥0∞)) (0 : Plane) := by
    intro n
    by_cases hn : n ∈ S
    · have hmem := periodicOriginalSelected_zero_mem_chartImage_of_selfOwned
        hnonescape hne n hn
      simp [Set.indicator, hn, hmem]
    · simp [Set.indicator, hn]
  have hle := ENNReal.tsum_le_tsum hterm
  rw [hsub] at hle
  exact top_unique hle


end
end VPSP.N2PeriodicSelectedChartOriginOccupancyObstruction20260927

#print axioms VPSP.N2PeriodicSelectedChartOriginOccupancyObstruction20260927.periodicOriginalSelected_chart_maps_base_to_zero

#print axioms VPSP.N2PeriodicSelectedChartOriginOccupancyObstruction20260927.periodicOriginalSelected_zero_mem_chartImage_of_selfOwned
#print axioms VPSP.N2PeriodicSelectedChartOriginOccupancyObstruction20260927.periodicOriginalSelected_chartImage_occupancy_top_of_infinite_selfOwned
