import Research.NoiseSelectedRectification.N2NSRSPhysicalGqSliceFiniteHeadInstance20260925

namespace VPSP.N2CountableGqBudget20260925

open Set MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

/-- An injective countable label family can charge its total nonnegative slice
mass to the corresponding owner budget.  The owner budget is explicit as a
countable `tsum`; injectivity is global and therefore prevents multiplicity
inflation. -/
theorem tsum_le_owner_budget_of_injective
    {ι : Type*} [Countable ι]
    (label : ℕ → ι)
    (sliceMass : ℕ → ℝ≥0∞)
    (ownerMass : ι → ℝ≥0∞)
    (hbound : ∀ n, sliceMass n ≤ ownerMass (label n))
    (hinj : Function.Injective label) :
    (∑' n, sliceMass n) ≤ ∑' alpha, ownerMass alpha := by
  calc
    (∑' n, sliceMass n) ≤ ∑' n, ownerMass (label n) :=
      ENNReal.tsum_le_tsum hbound
    _ = ∑' x : (Set.range label), ownerMass (x : ι) := by
      symm
      exact tsum_range ownerMass hinj
    _ = ∑' alpha : ι, (Set.range label).indicator ownerMass alpha := by
      rw [tsum_subtype]
    _ ≤ ∑' alpha : ι, ownerMass alpha := by
      apply ENNReal.tsum_le_tsum
      intro alpha
      exact Set.indicator_le_self _ _ alpha

end
end VPSP.N2CountableGqBudget20260925

#print axioms VPSP.N2CountableGqBudget20260925.tsum_le_owner_budget_of_injective

namespace VPSP.N2CountableGqBudget20260925

open Set MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSIntrinsicGqBudget VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSPhysicalGqSliceBridge20260925
open VPSP.N2NSRSPhysicalGqSliceFiniteHeadInstance20260925

noncomputable section

/-- Countable global-label instance of the physical zero-slice `G_q` budget.
The theorem retains the common-dimensionality and global injectivity premises;
it therefore supplies a certified countable budget interface without claiming
the generic promoted physical-cell `Spec`. -/
theorem tsum_allocatedStratumSlice_gq_lintegral_le_owner_budget
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (q k : ℕ) (hC2 : ContDiff ℝ 2 data.forward)
    (stratumDim : ι → ℕ) (hdim : ∀ alpha, stratumDim alpha = k)
    (hinj : Function.Injective
      (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne)) :
    (∑' n, ∫⁻ x in nearLevelCanonicalAllocatedStratumSlice data hclean howner
      hnonescape hne n,
      ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hC2 x)
        ∂ Measure.euclideanHausdorffMeasure k) ≤
      ∑' alpha, closedGridIntrinsicGqStratumMass q data hC2 stratumDim alpha := by
  apply tsum_le_owner_budget_of_injective
    (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne)
    (fun n => ∫⁻ x in nearLevelCanonicalAllocatedStratumSlice data hclean howner
      hnonescape hne n,
      ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hC2 x)
        ∂ Measure.euclideanHausdorffMeasure k)
    (closedGridIntrinsicGqStratumMass q data hC2 stratumDim)
    ?_ hinj
  intro n
  exact allocatedStratumSlice_gq_lintegral_le_stratumMass
    data hclean howner hnonescape hne q k hC2 stratumDim hdim n

end
end VPSP.N2CountableGqBudget20260925

#print axioms VPSP.N2CountableGqBudget20260925.tsum_allocatedStratumSlice_gq_lintegral_le_owner_budget
