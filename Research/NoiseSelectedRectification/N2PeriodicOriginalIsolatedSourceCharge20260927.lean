import Research.NoiseSelectedRectification.N2PeriodicIsolatedOriginalSourceUniformity20260927
import Research.NoiseSelectedRectification.N2PeriodicIsolatedGaussianLatticeCharge20260927

/-! Countable physical Gaussian charge on the literal least-grid isolated-root
sources, truncated at an arbitrary common observation radius. -/

namespace VPSP.N2PeriodicOriginalIsolatedSourceCharge20260927

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.N2PeriodicIsolatedOriginalSourceUniformity20260927
open VPSP.N2PeriodicIsolatedGaussianLatticeCharge20260927
open VPSP.N2PeriodicSelectedCompactCoreSourceTube20260927
open VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927
open VPSP.N2CurvedChartOwnerIncidenceTransfer20260927
open VPSP.N2GenericCommonFrameIncidenceCharge20260927
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924

noncomputable section

/-- The actual original least-grid source at every isolated root, intersected
with an `r`-ball around that same root. -/
def originalIsolatedGridTruncatedTube (r : ℝ) : Set Plane :=
  ⋃ n : ℤ,
    reciprocalGridCanonicalOwnedCOVCellSource periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership (Sum.inr n)
      (isolatedRootStratumPoint n) ∩
    Metric.ball (pairToPlane (periodicIsolatedPoint n)) r

theorem originalIsolatedGridTruncatedTube_subset_canonicalRegion (r : ℝ) :
    originalIsolatedGridTruncatedTube r ⊆
      canonicalPhysicalRegion periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership := by
  intro z hz
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
  apply isolated_original_source_ball_subset_region n
  simpa only [reciprocalGridCanonicalOwnedCOVCellSource,
    localCOVCellSource, isolatedOriginalGridRadius,
    isolatedRootStratumPoint] using hn.1

/-- The physical coordinates of each truncated original source lie in one
normal interval and one interval around the corresponding integer root. -/
theorem originalIsolatedGridTruncatedTube_subset_gridEnvelope (r : ℝ) :
    originalIsolatedGridTruncatedTube r ⊆
      affineSheetGlobalProductCoordinate ⁻¹'
        (Metric.ball (1 : ℝ) r ×ˢ
          (⋃ n : ℤ, Metric.ball (n : ℝ) r)) := by
  intro z hz
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
  have hball := hn.2
  have hnorm : ‖z - pairToPlane (periodicIsolatedPoint n)‖ < r := by
    simpa [dist_eq_norm] using (Metric.mem_ball.mp hball)
  have hfirst := abs_planeToPair_fst_le_norm
    (z - pairToPlane (periodicIsolatedPoint n))
  have hsecond := abs_planeToPair_snd_le_norm
    (z - pairToPlane (periodicIsolatedPoint n))
  have ht : dist (planeToPair z).1 (n : ℝ) < r := by
    rw [Real.dist_eq]
    have heq : (planeToPair (z - pairToPlane (periodicIsolatedPoint n))).1 =
        (planeToPair z).1 - (n : ℝ) := by
      rw [← planeToPairLinear_apply, map_sub,
        planeToPairLinear_apply, planeToPairLinear_apply,
        planeToPair_pairToPlane]
      rfl
    exact (heq ▸ hfirst).trans_lt hnorm
  have hnrm : dist (planeToPair z).2 (1 : ℝ) < r := by
    rw [Real.dist_eq]
    have heq : (planeToPair (z - pairToPlane (periodicIsolatedPoint n))).2 =
        (planeToPair z).2 - 1 := by
      rw [← planeToPairLinear_apply, map_sub,
        planeToPairLinear_apply, planeToPairLinear_apply,
        planeToPair_pairToPlane]
      rfl
    exact (heq ▸ hsecond).trans_lt hnorm
  exact ⟨hnrm, Set.mem_iUnion.mpr ⟨n, ht⟩⟩

/-- A rank-two countable Gaussian charge on the literal original isolated
root sources. The source radii may shrink without a uniform lower bound. -/
theorem originalIsolatedGridTruncatedTube_gaussian_rankTwo
    {r : ℝ} (hr : 0 < r) (hrsmall : r ≤ 1 / 4) :
    periodicStandardGaussianPrior.real (originalIsolatedGridTruncatedTube r) ≤
      ((2 * gaussianPDFReal 0 1 0) *
        (2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32) *
          ∑' i : ℕ, periodicIsolatedGaussianBudget i)) * r ^ 2 := by
  let E : Set (ℝ × ℝ) := Metric.ball (1 : ℝ) r ×ˢ
    (⋃ n : ℤ, Metric.ball (n : ℝ) r)
  have hE : MeasurableSet E :=
    Metric.isOpen_ball.measurableSet.prod
      (MeasurableSet.iUnion fun _ => Metric.isOpen_ball.measurableSet)
  have hnormal := gaussianReal_isolated_normalBall_le hr
  have hlattice := gaussianReal_integer_grid_ballUnion_le hr hrsmall
  have hDn : 0 ≤ 2 * gaussianPDFReal 0 1 0 := by
    exact mul_nonneg (by norm_num) (gaussianPDFReal_nonneg 0 1 0)
  have hDt : 0 ≤ 2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32) *
      ∑' i : ℕ, periodicIsolatedGaussianBudget i := by
    exact mul_nonneg
      (mul_nonneg hDn (Real.exp_nonneg _))
      (tsum_nonneg periodicIsolatedGaussianBudget_nonneg)
  letI : IsProbabilityMeasure periodicStandardGaussianPrior :=
    standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
  have htransfer := chart_preimage_measureReal_le_product
    periodicStandardGaussianPrior (gaussianReal 0 1) (gaussianReal 0 1)
    affineSheetGlobalProductCoordinate
    continuous_affineSheetGlobalProductCoordinate.measurable
    1 (by norm_num) (by
      rw [map_periodicStandardGaussianPrior_sheetChart]
      simp) E hE
  have hprod : ((gaussianReal 0 1).prod (gaussianReal 0 1)) E ≤
      ENNReal.ofReal ((2 * gaussianPDFReal 0 1 0) * r) *
      ENNReal.ofReal
        ((2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32) *
          ∑' i : ℕ, periodicIsolatedGaussianBudget i) * r) := by
    rw [show E = Metric.ball (1 : ℝ) r ×ˢ
      (⋃ n : ℤ, Metric.ball (n : ℝ) r) by rfl, Measure.prod_prod]
    exact mul_le_mul hnormal hlattice (by positivity) (by positivity)
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hprod
  have hreal' : ((gaussianReal 0 1).prod (gaussianReal 0 1)).real E ≤
      ((2 * gaussianPDFReal 0 1 0) * r) *
      ((2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32) *
        ∑' i : ℕ, periodicIsolatedGaussianBudget i) * r) := by
    simpa only [Measure.real, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg hDn hr.le),
      ENNReal.toReal_ofReal (mul_nonneg hDt hr.le)] using hreal
  calc
    periodicStandardGaussianPrior.real (originalIsolatedGridTruncatedTube r) ≤
      periodicStandardGaussianPrior.real
        (affineSheetGlobalProductCoordinate ⁻¹' E) :=
          measureReal_mono (originalIsolatedGridTruncatedTube_subset_gridEnvelope r)
    _ ≤ ((gaussianReal 0 1).prod (gaussianReal 0 1)).real E := by
      simpa using htransfer
    _ ≤ ((2 * gaussianPDFReal 0 1 0) * r) *
      ((2 * gaussianPDFReal 0 1 0 * Real.exp (1 / 32) *
        ∑' i : ℕ, periodicIsolatedGaussianBudget i) * r) := hreal'
    _ = _ := by ring

#print axioms originalIsolatedGridTruncatedTube_subset_canonicalRegion
#print axioms originalIsolatedGridTruncatedTube_gaussian_rankTwo

end
end VPSP.N2PeriodicOriginalIsolatedSourceCharge20260927
