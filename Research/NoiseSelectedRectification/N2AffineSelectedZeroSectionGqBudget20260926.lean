import Research.NoiseSelectedRectification.N2LiveNormalGramFsideBound20260926
import Research.NoiseSelectedRectification.G2_2AffineActualTangentUnitArea20260924
import Research.NoiseSelectedRectification.N1AffineClosedGridGqBudget20260924

/-! Concrete affine instantiation of the same-allocation weighted selected
zero-section budget. -/

namespace VPSP.N2AffineSelectedZeroSectionGqBudget20260926

open MeasureTheory
open scoped ENNReal BigOperators
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSIntrinsicGqBudget
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineActualTangentUnitArea20260924
open VPSP.N2LiveNormalGramFsideBound20260926
open VPSP.N2SelectedZeroSectionWeightedGqBudget20260926
open VPSP.N1AffineClosedGridGqBudget20260924
open VPSP.G2_2AffineSheetCanonicalLabelDimension20260924

noncomputable section

/-- The actual affine promoted allocation has a countable Gaussian-weighted
selected inverse area budget with no additional normal-Gram hypothesis. -/
theorem affine_selectedZeroCellGaussianArea_tsum_le_ownerGq
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    (∑' n, selectedZeroCellGaussianArea affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) ≤
      ∑' alpha : Unit, closedGridIntrinsicGqStratumMass q affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1
        (fun _ => 1) alpha := by
  have hdim : ∀ alpha : Unit, (fun _ : Unit => (1 : ℕ)) alpha = 1 := by simp
  have hcellDim : ∀ n, Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual affineSheetNSRSSkeleton.forward
        (nearLevelCanonicalAllocationBase affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n :
            NSRSAmbient 2))
        (nearLevelCanonicalAllocationBase affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n :
            NSRSAmbient 2)).toLinearMap.ker = 1 := by
    intro n
    exact affineSheet_tangent_finrank_eq_one _
  have h := tsum_selectedZeroCellGaussianArea_le_ownerGq_of_normalGram_bound
    q 1 affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
    (fun _ : Unit => 1) hdim hcellDim (C := 1) (by norm_num)
    (affine_allocatedStratumSlice_normalGram_le_one hnonescape hne)
  simpa using h

/-- The concrete affine witness has a finite head with arbitrarily small
Gaussian-weighted selected zero-cell area tail. -/
theorem affine_exists_finset_selectedZeroCellGaussianArea_tail_lt
    (q : ℕ)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {δ : ENNReal} (hδ : 0 < δ) :
    ∃ head : Finset ℕ,
      (∑' n : {n : ℕ // n ∉ head},
        selectedZeroCellGaussianArea affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n) < δ := by
  have hdim : ∀ alpha : Unit, (fun _ : Unit => (1 : ℕ)) alpha = 1 := by simp
  have hcellDim : ∀ n, Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual affineSheetNSRSSkeleton.forward
        (nearLevelCanonicalAllocationBase affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n :
            NSRSAmbient 2))
        (nearLevelCanonicalAllocationBase affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n :
            NSRSAmbient 2)).toLinearMap.ker = 1 := by
    intro n
    exact affineSheet_tangent_finrank_eq_one _
  have hbudget : HasClosedGridIntrinsicGqBudget q affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1
      (fun _ : Unit => 1) := by
    change HasClosedGridIntrinsicGqBudget q affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1 affineSheetStratumDim
    exact affineSheet_hasClosedGridIntrinsicGqBudget q
  exact exists_finset_selectedZeroCellGaussianArea_tail_lt_of_gq
    q 1 affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
    (fun _ : Unit => 1) hdim hcellDim hbudget (C := 1) (by norm_num)
    (affine_allocatedStratumSlice_normalGram_le_one hnonescape hne) hδ

end
end VPSP.N2AffineSelectedZeroSectionGqBudget20260926

#print axioms VPSP.N2AffineSelectedZeroSectionGqBudget20260926.affine_selectedZeroCellGaussianArea_tsum_le_ownerGq
#print axioms VPSP.N2AffineSelectedZeroSectionGqBudget20260926.affine_exists_finset_selectedZeroCellGaussianArea_tail_lt
