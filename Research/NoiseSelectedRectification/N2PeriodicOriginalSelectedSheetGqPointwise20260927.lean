import Research.NoiseSelectedRectification.N2PeriodicCanonicalChartDetGerm20260927
import Research.NoiseSelectedRectification.G2_2LocalIntrinsicGqDensityFloor20260923
import Research.NoiseSelectedRectification.P2NSRSPeriodicP1Calibration

/-! A physical same-horizontal-point Gq comparison on an original selected
sheet cell. The selected inverse and its Jacobian are those of the canonical
least-grid allocation, not of a separately chosen projected chart. -/

namespace VPSP.N2PeriodicOriginalSelectedSheetGqPointwise20260927

open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSPeriodicSheetDerivative
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSClosedGridTaylor
open VPSP.G2_2LocalIntrinsicGqDensityFloor20260923
open VPSP.N2PeriodicFrozenProjectionDistortion20260927
open VPSP.N2PeriodicCanonicalSelectedGqDeterminantInterface20260927
open VPSP.N2PeriodicCanonicalChartDetGerm20260927
open VPSP.N2PeriodicCanonicalSelectedSafeWindow20260927
open VPSP.N2SelectedCellPhysicalInverseCOV20260926
open VPSP.N2SelectedCellGapGeometry20260926

noncomputable section

/-- A selected point on the sheet-centred canonical chart is charged by the
literal project `G_q` at its horizontal projection to the zero sheet. The
constant `4` follows from the actual chart determinant (`G₀/D`), the live
normal safe window (`G₀/D ≤ 2`), and the sheet Gram ceiling (`≤ 2`). -/
theorem originalSelectedSheet_jacobian_gaussian_le_four_Gq
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) (s₀ : ℝ)
    (hcentre : (nearLevelCanonicalAllocationIndex periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n).2 =
        pairToPlane (s₀, 0))
    {w : Plane}
    (hw : w ∈ selectedCellChartImage periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)
    (hphase : |Real.sin (Real.pi *
      (planeToPair (periodicOriginalSelectedInverse hnonescape hne n w)).1) -
        Real.sin (Real.pi * s₀)| ≤ 1 / 4)
    (hheight : |(planeToPair
      (periodicOriginalSelectedInverse hnonescape hne n w)).2| ≤ 1 / 8) :
    periodicOriginalSelectedJacobian hnonescape hne n w *
      periodicNSRSSkeleton.gaussianWeight
        (periodicOriginalSelectedInverse hnonescape hne n w) ≤
      4 * closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff
        (pairToPlane ((planeToPair
          (periodicOriginalSelectedInverse hnonescape hne n w)).1, 0)) := by
  let z := periodicOriginalSelectedInverse hnonescape hne n w
  let s := (planeToPair z).1
  let y := pairToPlane (periodicSheetPoint s)
  let D := periodicFrozenNormalProjectionNumerator s₀ s (planeToPair z).2
  let G := 1 + Real.sin (Real.pi * s₀) ^ 2
  have hD : 0 < D :=
    (periodic_frozenNormalProjection_pos_and_reciprocal_le_two hphase hheight).1
  have hJ : periodicOriginalSelectedJacobian hnonescape hne n w ≤ 2 := by
    rw [periodicOriginalSelectedJacobian_eq_G_div_D_of_sheet_centre
      hnonescape hne n s₀ hcentre hw]
    exact (periodic_frozenNormalProjection_pos_and_reciprocal_le_two
      hphase hheight).2
  have hweight : periodicNSRSSkeleton.gaussianWeight z ≤
      periodicNSRSSkeleton.gaussianWeight y := by
    rw [show z = pairToPlane (planeToPair z) from (pairToPlane_planeToPair z).symm,
      periodicNSRS_gaussianWeight_pairToPlane,
      periodicNSRS_gaussianWeight_pairToPlane]
    exact periodic_gaussianPrior_le_same_sheet_point s (planeToPair z).2
  have hweight0 : 0 ≤ periodicNSRSSkeleton.gaussianWeight y := by
    unfold NSRSFibreSkeleton.gaussianWeight
    positivity
  have hJnonneg : 0 ≤ periodicOriginalSelectedJacobian hnonescape hne n w := by
    rw [periodicOriginalSelectedJacobian_eq_G_div_D_of_sheet_centre
      hnonescape hne n s₀ hcentre hw]
    positivity
  have hGram : 0 < periodicNSRSSkeleton.normalGram y := by
    have h := one_le_periodicNSRSSkeleton_normalGram_on_sheet s
    simpa only [y] using (show 0 < periodicNSRSSkeleton.normalGram
      (pairToPlane (periodicSheetPoint s)) by linarith)
  have hGram2 : periodicNSRSSkeleton.normalGram y ≤ 2 := by
    have h := periodicNSRSSkeleton_normalGram_on_sheet_le_sqrt_two s
    have hsqrt : Real.sqrt (2 : ℝ) ≤ 2 := by
      have hsq : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hnonneg := Real.sqrt_nonneg (2 : ℝ)
      nlinarith
    exact h.trans hsqrt
  have hGq := gaussian_div_normalGram_le_closedGridDerivedIntrinsicGqIntegrand
    q periodicNSRSSkeleton periodicNSRSSkeleton_contDiff y hGram
  have hweightGq : periodicNSRSSkeleton.gaussianWeight y ≤
      2 * closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff y := by
    have hle : periodicNSRSSkeleton.gaussianWeight y ≤
        2 * (periodicNSRSSkeleton.gaussianWeight y /
          periodicNSRSSkeleton.normalGram y) := by
      calc
        periodicNSRSSkeleton.gaussianWeight y ≤
            (2 * periodicNSRSSkeleton.gaussianWeight y) /
              periodicNSRSSkeleton.normalGram y :=
          (le_div_iff₀ hGram).2 (by nlinarith)
        _ = _ := by ring
    nlinarith [hGq]
  calc
    periodicOriginalSelectedJacobian hnonescape hne n w *
        periodicNSRSSkeleton.gaussianWeight z ≤
      periodicOriginalSelectedJacobian hnonescape hne n w *
        periodicNSRSSkeleton.gaussianWeight y :=
          mul_le_mul_of_nonneg_left hweight hJnonneg
    _ ≤ 2 * periodicNSRSSkeleton.gaussianWeight y :=
      mul_le_mul_of_nonneg_right hJ hweight0
    _ ≤ 4 * closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff y := by nlinarith [hweightGq]

/-- The same comparison with the safe-window condition discharged by this
original cell's actual reciprocal-grid radius. -/
theorem originalSelectedSheet_jacobian_gaussian_le_four_Gq_of_radius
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
      4 * closedGridDerivedIntrinsicGqIntegrand q periodicNSRSSkeleton
        periodicNSRSSkeleton_contDiff
        (pairToPlane ((planeToPair
          (periodicOriginalSelectedInverse hnonescape hne n w)).1, 0)) := by
  have hz := periodicOriginalSelectedInverse_mem_cell hnonescape hne n hw
  have hwindow := periodic_originalSelectedSheetCell_fside_window
    hnonescape hne n s₀ hcentre hrheight hrphase hz
  have hπ : 0 < Real.pi := Real.pi_pos
  have hphase : |Real.sin (Real.pi *
      (planeToPair (periodicOriginalSelectedInverse hnonescape hne n w)).1) -
        Real.sin (Real.pi * s₀)| ≤ 1 / 4 := by
    calc
      _ ≤ |Real.pi *
          (planeToPair (periodicOriginalSelectedInverse hnonescape hne n w)).1 -
          Real.pi * s₀| := Real.abs_sin_sub_sin_le _ _
      _ = Real.pi * |(planeToPair
          (periodicOriginalSelectedInverse hnonescape hne n w)).1 - s₀| := by
        rw [← mul_sub, abs_mul, abs_of_pos hπ]
      _ ≤ Real.pi * (1 / (4 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hwindow.1 hπ.le
      _ = 1 / 4 := by field_simp [hπ.ne']
  exact originalSelectedSheet_jacobian_gaussian_le_four_Gq q
    hnonescape hne n s₀ hcentre hw hphase hwindow.2

#print axioms originalSelectedSheet_jacobian_gaussian_le_four_Gq
#print axioms originalSelectedSheet_jacobian_gaussian_le_four_Gq_of_radius

end
end VPSP.N2PeriodicOriginalSelectedSheetGqPointwise20260927
