import Research.NoiseSelectedRectification.G2_2AffineSheetSkeleton20260923
import Research.NoiseSelectedRectification.P2NSRSCanonicalSliceCharge

/-!
# Affine-sheet canonical allocation label dimension

The affine calibration has exactly one stratum label, of type `Unit`.  This
small atom supplies the dimension equality requested by canonical
area-to-charge results after a canonical child has separately been obtained.
It supplies neither that child nor any canonical/anchored containment.
-/
namespace VPSP.G2_2AffineSheetCanonicalLabelDimension20260924

open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCanonicalSliceCharge
noncomputable section

/-- The unique affine sheet stratum has intrinsic dimension one. -/
def affineSheetStratumDim : Unit → ℕ := fun _ => 1

/-- Any canonical allocated child of the affine sheet carries the declared
one-dimensional label.  All geometric existence/containment data remain
explicit assumptions in later theorems. -/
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
