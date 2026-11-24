import Research.NoiseSelectedRectification.N2LiveNormalGramFsideBound20260926

/-! A literal F-side derivative certificate supplies the complete selected
zero-section weighted area tail on the original physical allocation. -/

namespace VPSP.N1N2FsideDerivativeWeightedZeroSectionTail20260926

set_option maxHeartbeats 800000

open Set MeasureTheory
open scoped ENNReal BigOperators
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSIntrinsicGqBudget
open VPSP.N2SelectedZeroSectionWeightedGqBudget20260926
open VPSP.N2LiveNormalGramFsideBound20260926

noncomputable section

/-- A uniform bound on the actual derivative along the allocated zero slices
controls the entire Gaussian-weighted selected zero-section area sum by the
literal owner `G_q` budget. The Gram bound is derived, not a caller field. -/
theorem tsum_selectedZeroCellGaussianArea_le_ownerGq_of_fside_derivative
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q k : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (stratumDim : ι → ℕ) (hdim : ∀ alpha, stratumDim alpha = k)
    (hcellDim : ∀ n, Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d))
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).toLinearMap.ker = k)
    (M : ℝ) (hM : 1 ≤ M)
    (hderiv : ∀ n z, z ∈ nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne n →
      ∀ v, ‖fderiv ℝ data.forward z v‖ ≤ M * ‖v‖) :
    (∑' n, selectedZeroCellGaussianArea data hclean howner hnonescape hne n) ≤
      ENNReal.ofReal (M ^ d) *
        (∑' alpha, closedGridIntrinsicGqStratumMass q data hclean.1 stratumDim alpha) := by
  exact tsum_selectedZeroCellGaussianArea_le_ownerGq_of_normalGram_bound
    q k data hclean howner hnonescape hne stratumDim hdim hcellDim
    (by positivity : 0 ≤ M ^ d)
    (allocatedStratumSlices_normalGram_le_of_bounded_derivative
      data hclean howner hnonescape hne M hM hderiv)

/-- A finite intrinsic owner budget and a uniform F-side derivative bound
give an arbitrarily small finite-head tail for the actual selected weighted
zero sections. This is an intrinsic zero-fibre tail, not a finite-noise
ambient likelihood bound. -/
theorem exists_finset_selectedZeroCellGaussianArea_tail_lt_of_fside_derivative
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q k : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (stratumDim : ι → ℕ) (hdim : ∀ alpha, stratumDim alpha = k)
    (hcellDim : ∀ n, Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d))
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne n : NSRSAmbient d)).toLinearMap.ker = k)
    (hbudget : HasClosedGridIntrinsicGqBudget q data hclean.1 stratumDim)
    (M : ℝ) (hM : 1 ≤ M)
    (hderiv : ∀ n z, z ∈ nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne n →
      ∀ v, ‖fderiv ℝ data.forward z v‖ ≤ M * ‖v‖)
    {δ : ENNReal} (hδ : 0 < δ) :
    ∃ head : Finset ℕ,
      (∑' n : {n : ℕ // n ∉ head},
        selectedZeroCellGaussianArea data hclean howner hnonescape hne n) < δ := by
  exact exists_finset_selectedZeroCellGaussianArea_tail_lt_of_gq
    q k data hclean howner hnonescape hne stratumDim hdim hcellDim hbudget
    (by positivity : 0 ≤ M ^ d)
    (allocatedStratumSlices_normalGram_le_of_bounded_derivative
      data hclean howner hnonescape hne M hM hderiv) hδ

end
end VPSP.N1N2FsideDerivativeWeightedZeroSectionTail20260926

#print axioms VPSP.N1N2FsideDerivativeWeightedZeroSectionTail20260926.tsum_selectedZeroCellGaussianArea_le_ownerGq_of_fside_derivative
#print axioms VPSP.N1N2FsideDerivativeWeightedZeroSectionTail20260926.exists_finset_selectedZeroCellGaussianArea_tail_lt_of_fside_derivative
