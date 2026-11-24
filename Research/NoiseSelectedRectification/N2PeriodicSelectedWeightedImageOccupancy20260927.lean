import Research.NoiseSelectedRectification.N2PeriodicSelectedImageMultiplicityBridge20260927

/-! Exact weighted image occupancy accounting. A finite pointwise
multiplicity bound is unnecessary if the weighted occupancy itself is
integrable. -/

namespace VPSP.N2PeriodicSelectedWeightedImageOccupancy20260927

open Set MeasureTheory
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.N2SelectedCellGapGeometry20260926

noncomputable section

/-- A countable family of images is charged exactly by its pointwise
multiplicity weighted by the common ambient density. The equality allows
infinite overlap on a null set. -/
theorem tsum_lintegral_restrict_eq_weighted_occupancy
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (I : ℕ → Set X) (hI : ∀ n, MeasurableSet (I n))
    (g : X → ℝ≥0∞) (hg : Measurable g) :
    (∑' n : ℕ, ∫⁻ x in I n, g x ∂μ) =
      ∫⁻ x, (∑' n : ℕ, (I n).indicator (fun _ => (1 : ℝ≥0∞)) x) * g x ∂μ := by
  have hmeas : ∀ n : ℕ, AEMeasurable ((I n).indicator g) μ := by
    intro n
    exact (hg.indicator (hI n)).aemeasurable
  calc
    (∑' n : ℕ, ∫⁻ x in I n, g x ∂μ) =
        ∫⁻ x, ∑' n : ℕ, (I n).indicator g x ∂μ := by
          rw [lintegral_tsum hmeas]
          congr 1
          funext n
          exact (lintegral_indicator (hI n) g).symm
    _ = _ := by
      congr 1
      funext x
      calc
        (∑' n : ℕ, (I n).indicator g x) =
            ∑' n : ℕ, (I n).indicator (fun _ => (1 : ℝ≥0∞)) x * g x := by
              apply tsum_congr
              intro n
              by_cases hx : x ∈ I n <;> simp [Set.indicator, hx]
        _ = _ := ENNReal.tsum_mul_right

/-- Exact original canonical selected chart-image occupancy, without an
unproved uniform bound. -/
def originalSelectedChartImageOccupancy
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (w : Plane) : ℝ≥0∞ :=
  ∑' n : ℕ,
    (selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).indicator
      (fun _ => (1 : ℝ≥0∞)) w

/-- Actual chart-image integration is precisely an integral of the genuine
occupancy function. This does not assert the weighted integral is finite. -/
theorem originalSelected_chartImage_tsum_eq_weighted_occupancy
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (g : Plane → ℝ≥0∞) (hg : Measurable g) :
    (∑' n : ℕ,
      ∫⁻ w in selectedCellChartImage periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
        g w ∂volume) =
      ∫⁻ w, originalSelectedChartImageOccupancy hnonescape hne w * g w ∂volume := by
  exact tsum_lintegral_restrict_eq_weighted_occupancy volume
    (fun n => selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)
    (fun n => VPSP.N2NearLevelCanonicalSubcellCOVAssembly20260926.measurableSet_nearLevelCanonicalAllocatedCell_chart_image
      periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)
    g hg

/-- A usable replacement for finite occupancy: if the actual weighted
occupancy integral has a finite numerical budget, any selected cell density
bounded by the common density inherits the corresponding likelihood charge.
The existence of a suitable physical common density and its budget remains
a separate analytic obligation. -/
theorem originalSelected_chartImage_tsum_le_weighted_budget
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty)
    (f : ℕ → Plane → ℝ≥0∞) (g : Plane → ℝ≥0∞)
    (hg : Measurable g) (C B : ℝ≥0∞)
    (hdom : ∀ n w,
      w ∈ selectedCellChartImage periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n →
      f n w ≤ C * g w)
    (hbudget : (∫⁻ w,
      originalSelectedChartImageOccupancy hnonescape hne w * g w ∂volume) ≤ B) :
    (∑' n : ℕ,
      ∫⁻ w in selectedCellChartImage periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
        f n w ∂volume) ≤ C * B := by
  have hcell : ∀ n : ℕ,
      (∫⁻ w in selectedCellChartImage periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
        f n w ∂volume) ≤
      C * (∫⁻ w in selectedCellChartImage periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
        g w ∂volume) := by
    intro n
    have hI := VPSP.N2NearLevelCanonicalSubcellCOVAssembly20260926.measurableSet_nearLevelCanonicalAllocatedCell_chart_image
      periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n
    calc
      _ ≤ ∫⁻ w in selectedCellChartImage periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
          C * g w ∂volume := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem hI] with w hw
            exact hdom n w hw
      _ = C * _ := lintegral_const_mul C hg
  calc
    _ ≤ ∑' n : ℕ, C * (∫⁻ w in selectedCellChartImage periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
        g w ∂volume) := ENNReal.tsum_le_tsum hcell
    _ = C * (∑' n : ℕ, ∫⁻ w in selectedCellChartImage periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n,
        g w ∂volume) := ENNReal.tsum_mul_left
    _ = C * (∫⁻ w, originalSelectedChartImageOccupancy hnonescape hne w * g w ∂volume) := by
      rw [originalSelected_chartImage_tsum_eq_weighted_occupancy hnonescape hne g hg]
    _ ≤ C * B := mul_le_mul_right hbudget C

end
end VPSP.N2PeriodicSelectedWeightedImageOccupancy20260927

#print axioms VPSP.N2PeriodicSelectedWeightedImageOccupancy20260927.tsum_lintegral_restrict_eq_weighted_occupancy
#print axioms VPSP.N2PeriodicSelectedWeightedImageOccupancy20260927.originalSelected_chartImage_tsum_eq_weighted_occupancy
#print axioms VPSP.N2PeriodicSelectedWeightedImageOccupancy20260927.originalSelected_chartImage_tsum_le_weighted_budget
