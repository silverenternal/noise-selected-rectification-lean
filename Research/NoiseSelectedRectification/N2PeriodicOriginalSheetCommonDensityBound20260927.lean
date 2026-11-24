import Research.NoiseSelectedRectification.N2PeriodicOriginalSheetProjectionOwnerTransfer20260927
import Research.NoiseSelectedRectification.P2NSRSPeriodicSheetEnvelope

/-! A numerical common bound for the genuine original selected sheet-chart
inverse densities. This removes the cell index from the scalar density, while
retaining the still necessary common-image support and overlap questions. -/

namespace VPSP.N2PeriodicOriginalSheetCommonDensityBound20260927

open Set MeasureTheory Metric
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.N2PeriodicCanonicalSelectedSafeWindow20260927
open VPSP.N2PeriodicCanonicalSelectedGqDeterminantInterface20260927
open VPSP.N2PeriodicOriginalSelectedSheetGqPointwise20260927
open VPSP.N2SelectedCellGapGeometry20260926
open VPSP.P2NSRSPeriodicSheetEnvelope
open VPSP.P2NSRSPeriodicBudgetReduction
open VPSP.P2NSRSClosedGridTaylor

noncomputable section

def periodicSheetCommonGqConstant (q : ℕ) : ℝ :=
  4 * (1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q)

theorem periodicSheetCommonGqConstant_nonneg (q : ℕ) :
    0 ≤ periodicSheetCommonGqConstant q := by
  unfold periodicSheetCommonGqConstant
  positivity

/-- On every original sheet-centred selected chart satisfying its actual
least-grid safe-window inequalities, the physical inverse density is bounded
by one numerical constant independent of the cell and chart point. -/
theorem originalSelectedSheet_jacobian_gaussian_le_common_constant
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀, 0))
    (hrheight : periodicOriginalSelectedRadius hnonescape hne n ≤ 1 / 8)
    (hrphase : periodicOriginalSelectedRadius hnonescape hne n ≤
      1 / (4 * Real.pi))
    {w : Plane}
    (hw : w ∈ selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) :
    periodicOriginalSelectedJacobian hnonescape hne n w *
      periodicNSRSSkeleton.gaussianWeight
        (periodicOriginalSelectedInverse hnonescape hne n w) ≤
      periodicSheetCommonGqConstant q := by
  let s := (planeToPair (periodicOriginalSelectedInverse hnonescape hne n w)).1
  have hpoint := originalSelectedSheet_jacobian_gaussian_le_four_Gq_of_radius
    (periodicNSRSSkeleton_contDiff := periodicNSRSSkeleton_contDiff)
    q hnonescape hne n s₀ hcentre hrheight hrphase hw
  have hGq := periodicSheet_closedGridIntrinsicGq_le_gaussianEnvelope q s
  have hexp : Real.exp (-(s ^ 2) / 2) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg s])
  have hC : 0 ≤ (1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) := by
    positivity
  have hbound :
      (1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) *
        Real.exp (-(s ^ 2) / 2) ≤
      (1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) := by
    exact (mul_le_mul_of_nonneg_left hexp hC).trans_eq (by ring)
  dsimp [s] at hGq hpoint
  simp only [periodicSheetPoint] at hGq
  unfold periodicSheetCommonGqConstant
  calc
    _ ≤ 4 * closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
      periodicNSRSSkeleton_contDiff
        (pairToPlane ((planeToPair
          (periodicOriginalSelectedInverse hnonescape hne n w)).1, 0)) := hpoint
    _ ≤ 4 * ((1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) *
      Real.exp (-((planeToPair
        (periodicOriginalSelectedInverse hnonescape hne n w)).1 ^ 2) / 2)) :=
        mul_le_mul_of_nonneg_left hGq (by norm_num)
    _ ≤ 4 * (1 + (108 : ℝ) ^ q + (54 : ℝ) ^ q + (162 : ℝ) ^ q) :=
      mul_le_mul_of_nonneg_left hbound (by norm_num)

/-- A shared finite-volume support turns the established numerical bound
into one integrable function on the actual common image space. The support
inclusion remains an explicit geometric premise. -/
def periodicSheetCommonImageMajorant (q : ℕ) (R : ℝ) (w : Plane) : ℝ :=
  (Metric.closedBall (0 : Plane) R).indicator
    (fun _ => periodicSheetCommonGqConstant q) w

theorem integrable_periodicSheetCommonImageMajorant (q : ℕ) (R : ℝ) :
    Integrable (periodicSheetCommonImageMajorant q R) volume := by
  unfold periodicSheetCommonImageMajorant
  exact (integrableOn_const (s := Metric.closedBall (0 : Plane) R)
    measure_closedBall_lt_top.ne).integrable_indicator
      Metric.isClosed_closedBall.measurableSet

theorem originalSelectedSheet_jacobian_gaussian_le_commonImageMajorant
    (q : ℕ) (R : ℝ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀, 0))
    (hrheight : periodicOriginalSelectedRadius hnonescape hne n ≤ 1 / 8)
    (hrphase : periodicOriginalSelectedRadius hnonescape hne n ≤
      1 / (4 * Real.pi))
    (himage : selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n ⊆
        Metric.closedBall (0 : Plane) R)
    {w : Plane}
    (hw : w ∈ selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) :
    periodicOriginalSelectedJacobian hnonescape hne n w *
      periodicNSRSSkeleton.gaussianWeight
        (periodicOriginalSelectedInverse hnonescape hne n w) ≤
      periodicSheetCommonImageMajorant q R w := by
  rw [periodicSheetCommonImageMajorant, Set.indicator_of_mem (himage hw)]
  exact originalSelectedSheet_jacobian_gaussian_le_common_constant
    q hnonescape hne n s₀ hcentre hrheight hrphase hw

#print axioms originalSelectedSheet_jacobian_gaussian_le_common_constant
#print axioms integrable_periodicSheetCommonImageMajorant
#print axioms originalSelectedSheet_jacobian_gaussian_le_commonImageMajorant

end
end VPSP.N2PeriodicOriginalSheetCommonDensityBound20260927
