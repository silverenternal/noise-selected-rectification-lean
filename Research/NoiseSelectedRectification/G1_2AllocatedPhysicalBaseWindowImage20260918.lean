import Research.NoiseSelectedRectification.G1_2CommonWindowAllocatedRestrictionConditional
import Research.NoiseSelectedRectification.P2NSRSAllocatedPieceZeroFibreRestriction

/-!
# Allocated physical-base / fixed-window image bridge

The promoted allocation has a canonical physical base equal to the literal
zero-fibre restriction of the allocated ambient piece.  This file packages
the exact next step needed by G1-2: if that physical base is certified to lie
in one fixed actual zero-slice window, the common-window pullback theorem
recovers it as an actual slice image.

The image-subset certificate is deliberately an explicit hypothesis.  The
current allocation API proves measurability and zero-fibre restriction, but
does not derive this fixed-source geometric containment.
-/

namespace VPSP.G1_2AllocatedPhysicalBaseWindowImage20260918

open Set Topology MeasureTheory
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSAllocatedRectangleIntersection
open VPSP.P2NSRSAllocatedPieceZeroFibreRestriction
open VPSP.P2NSRSFixedSourceWindowImageSubset

noncomputable section

/-- The fixed-window image certificate is logically necessary for any exact
pullback realization: an image of a restricted preimage is automatically
contained in the unrestricted window image.  Thus an exact allocated-image
claim cannot bypass the allocated-to-window containment obligation. -/
theorem exact_window_pullback_implies_window_image_subset
    {T X : Type*} (actual : T → X) (C : Set T) (B : Set X)
    (hEq : B = actual '' (C ∩ actual ⁻¹' B)) :
    B ⊆ actual '' C := by
  rw [hEq]
  exact Set.image_mono inter_subset_left

theorem canonicalOwnedPhysicalBase_eq_actual_image_pullback_of_window_subset
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d))
    (hrectangle : ∀ n, MeasurableSet (rectangle n))
    (n : ℕ)
    {T Q : Type*}
    [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T]
    [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    (C : Set Q) [DecidablePred (fun q => q ∈ C)]
    (hC : MeasurableSet C)
    (coordinate : T → Q) (hcoordinate : Continuous coordinate)
    (localInverse fallback : Q → NSRSAmbient d)
    (hlocal : ContinuousOn localInverse C)
    (hfallback : ContinuousOn fallback Cᶜ)
    (actual : T → NSRSAmbient d)
    (hactual : ∀ t, coordinate t ∈ C → actual t = localInverse (coordinate t))
    (hbaseSubset : canonicalOwnedPhysicalBase data
        (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n) ⊆
      actual '' (coordinate ⁻¹' C)) :
    canonicalOwnedPhysicalBase data
        (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n) =
      actual '' (coordinate ⁻¹' C ∩ actual ⁻¹'
        (canonicalOwnedPhysicalBase data
          (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n))) := by
  let A := nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n
  let Z := data.zeroFibre
  let B := canonicalOwnedPhysicalBase data A
  have hA : MeasurableSet A := measurableSet_nearLevelAllocatedRectanglePiece
    data hclean howner hnonescape hne rectangle hrectangle n
  have hZ : MeasurableSet Z := by
    change MeasurableSet data.zeroFibre
    rw [NSRSFibreSkeleton.zeroFibre_eq_iUnion]
    exact MeasurableSet.iUnion (fun alpha => data.stratum_measurable alpha)
  have hB : MeasurableSet B := by
    change MeasurableSet (canonicalOwnedPhysicalBase data A)
    rw [canonicalOwnedPhysicalBase_nearLevelAllocatedRectanglePiece_eq_zeroFibre_restriction
      data hclean howner hnonescape hne rectangle n]
    exact hA.inter hZ
  have halloc : A ∩ Z = B := by
    change nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n ∩
      data.zeroFibre =
      canonicalOwnedPhysicalBase data
        (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n)
    exact (canonicalOwnedPhysicalBase_nearLevelAllocatedRectanglePiece_eq_zeroFibre_restriction
      data hclean howner hnonescape hne rectangle n).symm
  have hpull := allocated_zero_restriction_eq_actual_image_pullback_of_common_window
    (C := C) hC coordinate hcoordinate localInverse fallback hlocal hfallback
    actual hactual A Z B halloc hB (by simpa [B] using hbaseSubset)
  have hbase : B = actual '' (coordinate ⁻¹' C ∩ actual ⁻¹' B) :=
    halloc.symm.trans hpull
  simpa [A, B] using hbase

end
end VPSP.G1_2AllocatedPhysicalBaseWindowImage20260918

#print axioms VPSP.G1_2AllocatedPhysicalBaseWindowImage20260918.canonicalOwnedPhysicalBase_eq_actual_image_pullback_of_window_subset
