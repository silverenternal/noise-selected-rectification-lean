import Research.NoiseSelectedRectification.P2NSRSMinimalSingleCellImageRealization20260918
import Research.NoiseSelectedRectification.P2NSRSNearLevelPhysicalAllocation
import Research.NoiseSelectedRectification.P1ProjectedDerivativeRankChart

/-!
# Minimal normal-window / owner-cell bridge

The allocation-to-slice step has two logically separate directions.  A
normal-window certificate says that every slice point in the tangent cell is
owned by the allocated ambient piece.  An owner-cell certificate says that
every *fibre point* of the allocated piece is represented by that same slice.
Together they identify the zero-fibre restriction, without assuming that the
ambient allocated piece is fibre-pure.  Fibre purity is exactly the additional
assumption needed to upgrade this restriction identity to an identity for the
whole allocated piece.
-/

namespace VPSP.G1_2NormalWindowOwnerCellBridge20260918

open Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSAllocatedRectangleIntersection
open VPSP.P2NSRSMinimalSingleCellImageRealization
open VPSP.P2ActualTangentSliceArea
open VPSP.P1ProjectedDerivativeRankChart

noncomputable section

set_option maxHeartbeats 800000

variable {Y T : Type*}

/- The weakest set-level form used by the NSR-S bridge. -/
theorem restriction_eq_image_of_ownerCell_and_normalWindow
    (A fibre : Set Y) (g : T → Y) (cell : Set T)
    (hownerCell : A ∩ fibre ⊆ g '' cell)
    (hnormalWindow : g '' cell ⊆ A)
    (himageFibre : g '' cell ⊆ fibre) :
    A ∩ fibre = g '' cell := by
  apply Set.Subset.antisymm
  · exact hownerCell
  · intro y hy
    exact ⟨hnormalWindow hy, himageFibre hy⟩

theorem eq_image_of_ownerCell_normalWindow_and_fibrePure
    (A fibre : Set Y) (g : T → Y) (cell : Set T)
    (hfibrePure : A ⊆ fibre)
    (hownerCell : A ∩ fibre ⊆ g '' cell)
    (hnormalWindow : g '' cell ⊆ A)
    (himageFibre : g '' cell ⊆ fibre) :
    A = g '' cell := by
  rw [← inter_eq_left.mpr hfibrePure]
  exact restriction_eq_image_of_ownerCell_and_normalWindow A fibre g cell
    hownerCell hnormalWindow himageFibre

/-- NSR-S specialization: normal-window ownership and owner-cell realization
identify the zero-fibre restriction of one promoted rectangle piece.  The
premises are intentionally explicit and do not claim that current allocation
definitions provide them. -/
theorem nearLevelAllocatedRectanglePiece_inter_zeroFibre_eq_actualZeroSlice_image
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d)) (i : ℕ)
    (x : NSRSAmbient d)
    (cell : Set ((fderiv ℝ
      (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (hownerCell : nearLevelAllocatedRectanglePiece data hclean howner
      hnonescape hne rectangle i ∩ data.zeroFibre ⊆
      actualZeroSlice data hclean x '' cell)
    (hnormalWindow : actualZeroSlice data hclean x '' cell ⊆
      nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i)
    (himageFibre : actualZeroSlice data hclean x '' cell ⊆ data.zeroFibre) :
    nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i ∩
      data.zeroFibre = actualZeroSlice data hclean x '' cell := by
  apply restriction_eq_image_of_ownerCell_and_normalWindow
    (A := nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i)
    (fibre := data.zeroFibre) (g := actualZeroSlice data hclean x) (cell := cell)
    hownerCell hnormalWindow
  exact himageFibre

end
end VPSP.G1_2NormalWindowOwnerCellBridge20260918

#print axioms VPSP.G1_2NormalWindowOwnerCellBridge20260918.restriction_eq_image_of_ownerCell_and_normalWindow
#print axioms VPSP.G1_2NormalWindowOwnerCellBridge20260918.eq_image_of_ownerCell_normalWindow_and_fibrePure
#print axioms VPSP.G1_2NormalWindowOwnerCellBridge20260918.nearLevelAllocatedRectanglePiece_inter_zeroFibre_eq_actualZeroSlice_image
