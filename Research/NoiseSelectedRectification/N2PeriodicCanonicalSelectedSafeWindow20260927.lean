import Research.NoiseSelectedRectification.N2PeriodicFrozenProjectionDistortion20260927
import Research.NoiseSelectedRectification.N2PeriodicCanonicalBallProjection20260927

/-! A conditional safe-window caller on the original periodic canonical
selected cells.  The radius is their actual least reciprocal-grid radius. -/

namespace VPSP.N2PeriodicCanonicalSelectedSafeWindow20260927

open Set Metric
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.N2PeriodicFrozenProjectionDistortion20260927

noncomputable section

/-- A physical Euclidean ball about a sheet centre gives both coordinate
inequalities needed by the local F-side normal comparison. -/
theorem periodic_sheetCentre_ball_coordinates
    {s₀ r : ℝ} {p : ℝ × ℝ}
    (hp : dist (pairToPlane p) (pairToPlane (s₀, 0)) < r) :
    |p.1 - s₀| < r ∧ |p.2| < r := by
  have hsub : pairToPlane p - pairToPlane (s₀, 0) =
      pairToPlane (p.1 - s₀, p.2) := by
    rw [← pairToPlaneLinear_apply, ← pairToPlaneLinear_apply,
      ← pairToPlaneLinear_apply, ← map_sub]
    congr 1
    ext <;> simp
  have hnorm : ‖pairToPlane (p.1 - s₀, p.2)‖ < r := by
    simpa [dist_eq_norm, hsub] using hp
  have hfst := abs_planeToPair_fst_le_norm (pairToPlane (p.1 - s₀, p.2))
  have hsnd := abs_planeToPair_snd_le_norm (pairToPlane (p.1 - s₀, p.2))
  have hfst' : |p.1 - s₀| ≤ ‖pairToPlane (p.1 - s₀, p.2)‖ := by
    simpa only [planeToPair_pairToPlane] using hfst
  have hsnd' : |p.2| ≤ ‖pairToPlane (p.1 - s₀, p.2)‖ := by
    simpa only [planeToPair_pairToPlane] using hsnd
  exact ⟨hfst'.trans_lt hnorm, hsnd'.trans_lt hnorm⟩

/-- The radius of the actual original selected source, with its least valid
grid index.  A radius chosen after refinement is a different source. -/
def periodicOriginalSelectedRadius
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) : ℝ :=
  let i := nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  1 / ((reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership i.1 i.2 : ℝ) + 1)

/-- The entirely explicit index condition `k≥15` is sufficient for this
original cell's radius to fit the F-side safe window.  The canonical least
index is not asserted to satisfy it. -/
theorem periodic_originalSelectedRadius_safe_of_index_ge_fifteen
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ)
    (hindex : 15 ≤
      reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership
        (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).1
        (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2) :
    periodicOriginalSelectedRadius hnonescape hne n ≤ 1 / 8 ∧
      periodicOriginalSelectedRadius hnonescape hne n ≤
        1 / (4 * Real.pi) := by
  let i := nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  let k := reciprocalGridCanonicalOwnedCOVCellIndex periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership i.1 i.2
  have hk : (16 : ℝ) ≤ (k : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ hindex
  have hr : periodicOriginalSelectedRadius hnonescape hne n ≤ 1 / 16 := by
    change 1 / ((k : ℝ) + 1) ≤ 1 / (16 : ℝ)
    exact one_div_le_one_div_of_le (by norm_num) hk
  have hπ : 4 * Real.pi ≤ (16 : ℝ) := by
    nlinarith [Real.pi_lt_four]
  refine ⟨hr.trans (by norm_num), hr.trans ?_⟩
  exact one_div_le_one_div_of_le (by positivity) hπ

/-- Every point of one original sheet-centred selected cell lies in the
explicit F-side safe window if that very source ball is small enough. -/
theorem periodic_originalSelectedSheetCell_fside_window
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀, 0))
    (hrheight : periodicOriginalSelectedRadius hnonescape hne n ≤ 1 / 8)
    (hrphase : periodicOriginalSelectedRadius hnonescape hne n ≤
      1 / (4 * Real.pi))
    {z : Plane}
    (hz : z ∈ nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) :
    |(planeToPair z).1 - s₀| ≤ 1 / (4 * Real.pi) ∧
      |(planeToPair z).2| ≤ 1 / 8 := by
  let i := nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
    periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
  have hsource := nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n hz
  change z ∈ Metric.ball (i.2 : Plane)
    (periodicOriginalSelectedRadius hnonescape hne n) at hsource
  have hdist : dist z (pairToPlane (s₀, 0)) <
      periodicOriginalSelectedRadius hnonescape hne n := by
    change (i.2 : Plane) = pairToPlane (s₀, 0) at hcentre
    rw [hcentre] at hsource
    exact hsource
  have hpair : pairToPlane (planeToPair z) = z := pairToPlane_planeToPair z
  have hcoords := periodic_sheetCentre_ball_coordinates
    (p := planeToPair z) (by simpa only [hpair] using hdist)
  exact ⟨(hcoords.1.trans_le hrphase).le,
    (hcoords.2.trans_le hrheight).le⟩

/-- On those same original selected cells, the physical projected-normal
Gaussian coefficient obeys the factor-two zero-section comparison.  This
does not yet identify the full selected inverse's moving tangent Jacobian. -/
theorem periodic_originalSelectedSheetCell_projectedNormal_coefficient
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀, 0))
    (hrheight : periodicOriginalSelectedRadius hnonescape hne n ≤ 1 / 8)
    (hrphase : periodicOriginalSelectedRadius hnonescape hne n ≤
      1 / (4 * Real.pi))
    {z : Plane}
    (hz : z ∈ nearLevelCanonicalAllocatedCell periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) :
    let p := planeToPair z
    periodicGaussianPrior p /
        periodicFrozenNormalProjectionNumerator s₀ p.1 p.2 ≤
      2 * periodicGaussianPrior (p.1, 0) /
        (1 + Real.sin (Real.pi * s₀) ^ 2) := by
  have hwindow := periodic_originalSelectedSheetCell_fside_window
    hnonescape hne n s₀ hcentre hrheight hrphase hz
  exact periodic_projectedNormal_gaussianCoefficient_le_two_zeroSection
    (by
      have hπ : 0 < Real.pi := Real.pi_pos
      calc
        |Real.sin (Real.pi * (planeToPair z).1) -
          Real.sin (Real.pi * s₀)| ≤
            |Real.pi * (planeToPair z).1 - Real.pi * s₀| :=
              Real.abs_sin_sub_sin_le _ _
        _ = Real.pi * |(planeToPair z).1 - s₀| := by
          rw [← mul_sub, abs_mul, abs_of_pos hπ]
        _ ≤ Real.pi * (1 / (4 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hwindow.1 hπ.le
        _ = 1 / 4 := by field_simp [hπ.ne']) hwindow.2

end
end VPSP.N2PeriodicCanonicalSelectedSafeWindow20260927

#print axioms VPSP.N2PeriodicCanonicalSelectedSafeWindow20260927.periodic_sheetCentre_ball_coordinates
#print axioms VPSP.N2PeriodicCanonicalSelectedSafeWindow20260927.periodic_originalSelectedSheetCell_fside_window
#print axioms VPSP.N2PeriodicCanonicalSelectedSafeWindow20260927.periodic_originalSelectedRadius_safe_of_index_ge_fifteen
#print axioms VPSP.N2PeriodicCanonicalSelectedSafeWindow20260927.periodic_originalSelectedSheetCell_projectedNormal_coefficient
