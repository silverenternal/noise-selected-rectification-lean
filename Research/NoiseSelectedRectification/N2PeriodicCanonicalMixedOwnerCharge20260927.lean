import Research.NoiseSelectedRectification.N2PeriodicIsolatedGaussianLatticeCharge20260927

/-! Two-scale prior charge for the sheet and isolated zero-owner parts of
the same original periodic canonical selected cells. -/
namespace VPSP.N2PeriodicCanonicalMixedOwnerCharge20260927

open Set MeasureTheory ProbabilityTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.N2PeriodicSelectedCompactCoreSourceTube20260927
open VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927
open VPSP.N2CanonicalSelectedBoundaryOwner20260927
open VPSP.N2PeriodicIsolatedCanonicalGridGeometry20260927
open VPSP.N2PeriodicIsolatedGaussianLatticeCharge20260927
open VPSP.N2GenericCommonFrameIncidenceCharge20260927
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924

noncomputable section

/-- Sheet and isolated traces are cut from one literal owner zero trace,
with the same selected-cell index. -/
def periodicMixedChartOwnerTrace
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) : Set (ℝ × ℝ) :=
  periodicSheetZeroOwnerTrace hnonescape hne n ∪
    periodicGridOwnerTrace hnonescape hne n

/-- The two chart branches partition the full canonical owner zero trace;
no alternative owner or selected allocation is introduced. -/
theorem periodicMixedChartOwnerTrace_eq_fullOwnerTrace
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    periodicMixedChartOwnerTrace hnonescape hne n =
      periodicPhysicalNormalTangent ⁻¹'
        selectedBoundaryOwnerZeroTrace periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n := by
  ext p
  constructor
  · intro hp
    rcases hp with hp | hp
    · exact hp.1
    · exact hp.1
  · intro hp
    by_cases hzero : p.1 = 0
    · exact Or.inl ⟨hp, hzero⟩
    · exact Or.inr ⟨hp, hzero⟩

/-- One physical incidence union, partitioned only by its zero-owner type. -/
theorem periodic_mixedIncidence_subset_sheet_union_isolated
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (N : ℕ) (r : ℝ) :
    commonFrameIncidenceTube
        (periodicSelectedRawSource hnonescape hne)
        (periodicMixedChartOwnerTrace hnonescape hne) N r ⊆
      commonFrameIncidenceTube
          (periodicSelectedRawSource hnonescape hne)
          (periodicSheetZeroOwnerTrace hnonescape hne) N r ∪
      commonFrameIncidenceTube
          (periodicSelectedRawSource hnonescape hne)
          (periodicGridOwnerTrace hnonescape hne) N r := by
  intro z hz
  obtain ⟨n, hn, hpair⟩ := Set.mem_iUnion₂.mp hz
  obtain ⟨hcell, hnear⟩ := hpair
  obtain ⟨p, hp, hdist⟩ := Metric.mem_thickening_iff.mp hnear
  rcases hp with hp | hp
  · left
    exact Set.mem_iUnion₂.mpr ⟨n, hn, ⟨hcell,
      Metric.mem_thickening_iff.mpr ⟨p, hp, hdist⟩⟩⟩
  · right
    exact Set.mem_iUnion₂.mpr ⟨n, hn, ⟨hcell,
      Metric.mem_thickening_iff.mpr ⟨p, hp, hdist⟩⟩⟩

/-- The actual mixed canonical owner incidence has an arbitrarily small
rank-one coefficient after an initial selected head. Sheet roots use the
compact-core one-time charge; isolated roots contribute a fixed rank-two
term absorbed by a smaller radius. -/
theorem exists_initial_periodic_mixedOwner_incidence_small_rankOne
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∃ delta : ℝ, 0 < delta ∧
      ∀ r : ℝ, 0 < r → r < delta →
        periodicStandardGaussianPrior.real
          (affineSheetGlobalProductCoordinate ⁻¹'
            commonFrameIncidenceTube
              (periodicSelectedRawSource hnonescape hne)
              (periodicMixedChartOwnerTrace hnonescape hne) N r) ≤
          eta * r := by
  let C : ℝ := (2 * gaussianPDFReal 0 1 0) *
    (2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32) *
      ∑' i : ℕ, periodicIsolatedGaussianBudget i)
  have hC : 0 ≤ C := by
    dsimp [C]
    have hpdf : 0 ≤ gaussianPDFReal 0 1 0 := gaussianPDFReal_nonneg 0 1 0
    have hbudget : 0 ≤ ∑' i : ℕ, periodicIsolatedGaussianBudget i :=
      tsum_nonneg periodicIsolatedGaussianBudget_nonneg
    positivity
  obtain ⟨N, delta0, hdelta0, hsheet⟩ :=
    exists_initial_periodicSheetZeroOwner_incidence_small_rankOne
      hnonescape hne (show 0 < eta / 2 by positivity)
  let delta := min delta0 (min (1 / 4 : ℝ) (eta / (2 * (C + 1))))
  have hdelta : 0 < delta := by
    dsimp [delta]
    exact lt_min hdelta0 (lt_min (by norm_num)
      (div_pos heta (by linarith)))
  refine ⟨N, delta, hdelta, ?_⟩
  intro r hr hrdelta
  have hrdelta0 : r < delta0 :=
    lt_of_lt_of_le hrdelta (min_le_left _ _)
  have hrsmall : r ≤ 1 / 4 :=
    (lt_of_lt_of_le hrdelta
      ((min_le_right _ _).trans (min_le_left _ _))).le
  have hrcoef : r ≤ eta / (2 * (C + 1)) :=
    (lt_of_lt_of_le hrdelta
      ((min_le_right _ _).trans (min_le_right _ _))).le
  have hsecond : C * r ^ 2 ≤ eta / 2 * r := by
    have hC1 : 0 < C + 1 := by linarith
    have hcr : C * r ≤ eta / 2 := by
      calc
        C * r ≤ (C + 1) * r :=
          mul_le_mul_of_nonneg_right (by linarith) hr.le
        _ ≤ (C + 1) * (eta / (2 * (C + 1))) :=
          mul_le_mul_of_nonneg_left hrcoef hC1.le
        _ = eta / 2 := by field_simp [ne_of_gt hC1]
    nlinarith [mul_le_mul_of_nonneg_right hcr hr.le]
  let S := affineSheetGlobalProductCoordinate ⁻¹'
    commonFrameIncidenceTube
      (periodicSelectedRawSource hnonescape hne)
      (periodicSheetZeroOwnerTrace hnonescape hne) N r
  let I := affineSheetGlobalProductCoordinate ⁻¹'
    commonFrameIncidenceTube
      (periodicSelectedRawSource hnonescape hne)
      (periodicGridOwnerTrace hnonescape hne) N r
  have hsubset : affineSheetGlobalProductCoordinate ⁻¹'
      commonFrameIncidenceTube
        (periodicSelectedRawSource hnonescape hne)
        (periodicMixedChartOwnerTrace hnonescape hne) N r ⊆ S ∪ I := by
    exact Set.preimage_mono
      (periodic_mixedIncidence_subset_sheet_union_isolated hnonescape hne N r)
  letI : IsProbabilityMeasure periodicStandardGaussianPrior :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  have hsheet' : periodicStandardGaussianPrior.real S ≤ eta / 2 * r :=
    hsheet r hr hrdelta0
  have hiso : periodicStandardGaussianPrior.real I ≤ C * r ^ 2 :=
    periodic_actualIsolatedOwner_incidence_rankTwo hnonescape hne N hr hrsmall
  calc
    periodicStandardGaussianPrior.real
        (affineSheetGlobalProductCoordinate ⁻¹'
          commonFrameIncidenceTube
            (periodicSelectedRawSource hnonescape hne)
            (periodicMixedChartOwnerTrace hnonescape hne) N r) ≤
      periodicStandardGaussianPrior.real (S ∪ I) := measureReal_mono hsubset
    _ ≤ periodicStandardGaussianPrior.real S +
      periodicStandardGaussianPrior.real I := measureReal_union_le S I
    _ ≤ eta / 2 * r + C * r ^ 2 := add_le_add hsheet' hiso
    _ ≤ eta * r := by linarith

end
end VPSP.N2PeriodicCanonicalMixedOwnerCharge20260927

#print axioms VPSP.N2PeriodicCanonicalMixedOwnerCharge20260927.periodic_mixedIncidence_subset_sheet_union_isolated

#print axioms VPSP.N2PeriodicCanonicalMixedOwnerCharge20260927.exists_initial_periodic_mixedOwner_incidence_small_rankOne

#print axioms VPSP.N2PeriodicCanonicalMixedOwnerCharge20260927.periodicMixedChartOwnerTrace_eq_fullOwnerTrace
