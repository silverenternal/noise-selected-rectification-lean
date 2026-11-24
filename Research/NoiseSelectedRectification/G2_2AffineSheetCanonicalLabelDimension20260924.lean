import Research.NoiseSelectedRectification.G2_2AffineSheetSkeleton20260923
import Research.NoiseSelectedRectification.P2NSRSCanonicalSliceCharge
import Research.NoiseSelectedRectification.P2NSRSNearLevelFrozenGramInterface

/-! Affine-sheet canonical allocation label dimension. -/
namespace VPSP.G2_2AffineSheetCanonicalLabelDimension20260924

open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface
noncomputable section

def affineSheetStratumDim : Unit → ℕ := fun _ => 1

theorem affineSheet_canonicalAllocationLabel_dimension
    (hclean : HasCleanStratumCompatibility affineSheetNSRSSkeleton)
    (howner : HasLocalStratumOwnership affineSheetNSRSSkeleton)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton hclean howner)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (k : ℕ) :
    affineSheetStratumDim
      (nearLevelCanonicalAllocationLabel affineSheetNSRSSkeleton hclean howner hnonescape hne k) = 1 := by
  simp [affineSheetStratumDim]

end
end VPSP.G2_2AffineSheetCanonicalLabelDimension20260924

#print axioms VPSP.G2_2AffineSheetCanonicalLabelDimension20260924.affineSheet_canonicalAllocationLabel_dimension
