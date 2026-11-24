import Research.NoiseSelectedRectification.N2FiniteHeadOwnerBudget20260926
import Research.NoiseSelectedRectification.N2NSRSPhysicalGqSliceFiniteHeadInstance20260925

namespace VPSP.N2NSRSFiniteHeadOwnerBudget20260926

open Set MeasureTheory
open scoped BigOperators ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSIntrinsicGqBudget VPSP.P2NSRSClosedGridTaylor
open VPSP.N2FiniteHeadOwnerBudget20260926
open VPSP.N2NSRSPhysicalGqSliceFiniteHeadInstance20260925
open VPSP.P2NSRSPhysicalGqSliceBridge20260925

noncomputable section

/-- Finite-head physical `G_q` budget for the actual NSR labelled slices.  No
label injectivity is required; the explicit factor is the head cardinality. -/
theorem finset_allocatedStratumSlice_gq_lintegral_le_card_owner_budget
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (q k : ℕ) (hC2 : ContDiff ℝ 2 data.forward)
    (stratumDim : ι → ℕ) (hdim : ∀ alpha, stratumDim alpha = k)
    (head : Finset ℕ) :
    head.sum (fun n =>
      ∫⁻ x in nearLevelCanonicalAllocatedStratumSlice data hclean howner
        hnonescape hne n,
        ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hC2 x)
          ∂ Measure.euclideanHausdorffMeasure k) ≤
      (head.card : ℝ≥0∞) *
        (∑' alpha, closedGridIntrinsicGqStratumMass q data hC2 stratumDim alpha) := by
  apply finset_sum_le_card_mul_owner_tsum head
    (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne)
    (fun n => ∫⁻ x in nearLevelCanonicalAllocatedStratumSlice data hclean howner
      hnonescape hne n,
      ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hC2 x)
        ∂ Measure.euclideanHausdorffMeasure k)
    (closedGridIntrinsicGqStratumMass q data hC2 stratumDim)
  intro n hn
  exact allocatedStratumSlice_gq_lintegral_le_stratumMass
    data hclean howner hnonescape hne q k hC2 stratumDim hdim n

end
end VPSP.N2NSRSFiniteHeadOwnerBudget20260926

#print axioms VPSP.N2NSRSFiniteHeadOwnerBudget20260926.finset_allocatedStratumSlice_gq_lintegral_le_card_owner_budget
