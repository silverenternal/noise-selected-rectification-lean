import Research.NoiseSelectedRectification.N2PeriodicActualSheetChartModelIdentification20260927

/-! The actual original sheet-selected chart family has one compactly
supported integrable image-space density majorant. Summing cells still needs
a weighted image occupancy budget. -/

namespace VPSP.N2PeriodicOriginalSheetActualIntegrableMajorant20260927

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
open VPSP.N2PeriodicOriginalSheetCommonDensityBound20260927
open VPSP.N2PeriodicActualSheetChartModelIdentification20260927
open VPSP.N2SelectedCellGapGeometry20260926

noncomputable section

/-- One fixed integrable common-plane majorant, with the literal periodic
`G_q` envelope constant. -/
theorem integrable_actualOriginalSheetCommonMajorant (q : ℕ) :
    Integrable (periodicSheetCommonImageMajorant q 4) volume :=
  integrable_periodicSheetCommonImageMajorant q 4

/-- On every actual original sheet-selected source whose least-grid radius
lies in the live safe window, its inverse Jacobian times physical Gaussian
density is dominated by the *same* compactly supported integrable function. -/
theorem actualOriginalSelectedSheet_jacobian_gaussian_le_integrableMajorant
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀,0))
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
      periodicSheetCommonImageMajorant q 4 w := by
  apply originalSelectedSheet_jacobian_gaussian_le_commonImageMajorant
    q 4 hnonescape hne n s₀ hcentre hrheight hrphase
  · exact (periodic_originalSelectedSheet_chartImage_subset_ball_four
      hnonescape hne n s₀ hcentre).trans Metric.ball_subset_closedBall
  · exact hw

#print axioms integrable_actualOriginalSheetCommonMajorant
#print axioms actualOriginalSelectedSheet_jacobian_gaussian_le_integrableMajorant

end
end VPSP.N2PeriodicOriginalSheetActualIntegrableMajorant20260927
