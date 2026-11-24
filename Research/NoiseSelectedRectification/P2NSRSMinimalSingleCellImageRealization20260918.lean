import Research.NoiseSelectedRectification.P2NSRSCountableActualZeroSliceAreaAssembly
import Research.NoiseSelectedRectification.P2NSRSCanonicalPhysicalRegion
import Research.NoiseSelectedRectification.P1ProjectedDerivativeRankChart

/-!
# Minimal single-cell image realization interface

The allocation API supplies ambient rectangle pieces, while an actual inverse
slice takes values in the literal zero fibre.  This file records the weakest
usable bridge for one cell: an ambient piece must first be known to have no
off-fibre points, and then the two pointwise inclusions identify it with the
slice image.  The result is deliberately conditional; it does not infer the
off-fibre containment from compact-core coverage or disjointification.
-/

namespace VPSP.P2NSRSMinimalSingleCellImageRealization

open Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSAllocatedRectangleIntersection
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2ActualTangentSliceArea

noncomputable section

set_option maxHeartbeats 800000

theorem image_eq_of_subset_zeroFibre_and_pointwise_slice_membership
    {Y T : Type*} (A fibre : Set Y) (g : T → Y) (cell : Set T)
    (hA : A ⊆ fibre)
    (hforward : ∀ y ∈ A, ∃ t ∈ cell, g t = y)
    (hbackward : ∀ t ∈ cell, g t ∈ A) :
    A = g '' cell := by
  have hAfibre : A ∩ fibre = A := inter_eq_left.mpr hA
  rw [← hAfibre]
  apply Set.Subset.antisymm
  · rintro y ⟨hy, _⟩
    obtain ⟨t, ht, hty⟩ := hforward y hy
    exact ⟨t, ht, hty⟩
  · rintro y ⟨t, ht, rfl⟩
    exact ⟨hbackward t ht, hA (hbackward t ht)⟩

/-- A single allocated rectangle piece is an actual zero-slice image once
the piece is fibre-pure and both pointwise realization directions are given.
The hypotheses expose exactly the missing allocation-to-chart witness. -/
theorem nearLevelAllocatedRectanglePiece_eq_actualZeroSlice_image_of_fibre_pure
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d)) (i : ℕ)
    (x : NSRSAmbient d) (cell : Set ((fderiv ℝ
      (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (hfibre : nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i ⊆
      data.zeroFibre)
    (hforward : ∀ y ∈ nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i,
      ∃ t ∈ cell, actualZeroSlice data hclean x t = y)
    (hbackward : ∀ t ∈ cell,
      actualZeroSlice data hclean x t ∈
        nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i) :
    nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i =
      actualZeroSlice data hclean x '' cell := by
  apply image_eq_of_subset_zeroFibre_and_pointwise_slice_membership
    (A := nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i)
    (fibre := data.zeroFibre) (g := actualZeroSlice data hclean x) (cell := cell)
    hfibre hforward hbackward

end
end VPSP.P2NSRSMinimalSingleCellImageRealization

#print axioms VPSP.P2NSRSMinimalSingleCellImageRealization.image_eq_of_subset_zeroFibre_and_pointwise_slice_membership
#print axioms VPSP.P2NSRSMinimalSingleCellImageRealization.nearLevelAllocatedRectanglePiece_eq_actualZeroSlice_image_of_fibre_pure
