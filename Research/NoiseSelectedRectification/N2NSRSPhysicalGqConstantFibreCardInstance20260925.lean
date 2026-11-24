import Research.NoiseSelectedRectification.N2MultiplicityWeightedGqBudget20260925

namespace VPSP.N2NSRSPhysicalGqConstantFibreCardInstance20260925

open Set MeasureTheory
open scoped BigOperators ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSIntrinsicGqBudget VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSPhysicalGqSliceBridge20260925
open VPSP.N2MultiplicityWeightedGqBudget20260925

noncomputable section

/--
Constant-fibre-card instance for the actual NSR labelled physical zero-slice
`G_q` family.  The cardinal bound is intentionally an explicit caller premise:
the physical disjointness of allocation cells does not by itself imply
injectivity or a bound on repeated owner labels.
-/
theorem tsum_allocatedStratumSlice_gq_lintegral_le_constant_owner_budget
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (q k : ℕ) (hC2 : ContDiff ℝ 2 data.forward)
    (stratumDim : ι → ℕ) (hdim : ∀ alpha, stratumDim alpha = k)
    (C : ℝ≥0∞)
    (hfibre : ∀ alpha,
      (∑' _b : ((nearLevelCanonicalAllocationLabel data hclean howner
          hnonescape hne) ⁻¹' ({alpha} : Set ι)), (1 : ℝ≥0∞)) ≤ C) :
    (∑' n, ∫⁻ x in nearLevelCanonicalAllocatedStratumSlice data hclean
      howner hnonescape hne n,
      ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hC2 x)
        ∂ Measure.euclideanHausdorffMeasure k) ≤
      C * (∑' alpha, closedGridIntrinsicGqStratumMass q data hC2 stratumDim alpha) := by
  apply tsum_le_constant_owner_budget_of_fiber_card
    (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne)
    (fun n => ∫⁻ x in nearLevelCanonicalAllocatedStratumSlice data hclean
      howner hnonescape hne n,
      ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hC2 x)
        ∂ Measure.euclideanHausdorffMeasure k)
    (closedGridIntrinsicGqStratumMass q data hC2 stratumDim) C
    ?_ hfibre
  intro n
  exact allocatedStratumSlice_gq_lintegral_le_stratumMass
    data hclean howner hnonescape hne q k hC2 stratumDim hdim n

end
end VPSP.N2NSRSPhysicalGqConstantFibreCardInstance20260925

#print axioms VPSP.N2NSRSPhysicalGqConstantFibreCardInstance20260925.tsum_allocatedStratumSlice_gq_lintegral_le_constant_owner_budget
