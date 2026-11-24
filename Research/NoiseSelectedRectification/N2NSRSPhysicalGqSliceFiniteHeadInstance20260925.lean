import Research.NoiseSelectedRectification.P2NSRSPhysicalGqSliceBridge20260925
import Research.NoiseSelectedRectification.N2PhysicalGqSliceFiniteHeadAssembly20260925

namespace VPSP.N2NSRSPhysicalGqSliceFiniteHeadInstance20260925

open Set MeasureTheory
open scoped BigOperators ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSIntrinsicGqBudget VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSPhysicalGqSliceBridge20260925
open VPSP.N2PhysicalGqSliceFiniteHeadAssembly20260925

noncomputable section

/-- Finite-head instance of the labelled physical zero-slice bridge.  The
label-injectivity premise is exactly what prevents repeated allocation owners
from being charged repeatedly to the same intrinsic stratum budget. -/
theorem finset_allocatedStratumSlice_gq_lintegral_le_image_stratumMass
    {d m : ℕ} {ι : Type*} [Countable ι] [DecidableEq ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (q k : ℕ) (hC2 : ContDiff ℝ 2 data.forward)
    (stratumDim : ι → ℕ) (hdim : ∀ alpha, stratumDim alpha = k)
    (head : Finset ℕ)
    (hinj : Set.InjOn
      (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne)
      (head : Set ℕ)) :
    head.sum (fun n =>
      ∫⁻ x in nearLevelCanonicalAllocatedStratumSlice data hclean howner
        hnonescape hne n,
        ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hC2 x)
          ∂ Measure.euclideanHausdorffMeasure k) ≤
      (head.image (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne)).sum
        (fun alpha => closedGridIntrinsicGqStratumMass q data hC2 stratumDim alpha) := by
  apply finset_slice_mass_le_image_stratum_mass head
    (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne)
    (fun n => ∫⁻ x in nearLevelCanonicalAllocatedStratumSlice data hclean howner
      hnonescape hne n,
      ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hC2 x)
        ∂ Measure.euclideanHausdorffMeasure k)
    (closedGridIntrinsicGqStratumMass q data hC2 stratumDim)
    ?_ hinj
  intro n hn
  exact allocatedStratumSlice_gq_lintegral_le_stratumMass
    data hclean howner hnonescape hne q k hC2 stratumDim hdim n

end
end VPSP.N2NSRSPhysicalGqSliceFiniteHeadInstance20260925

#print axioms VPSP.N2NSRSPhysicalGqSliceFiniteHeadInstance20260925.finset_allocatedStratumSlice_gq_lintegral_le_image_stratumMass
