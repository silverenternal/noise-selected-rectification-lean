import Research.NoiseSelectedRectification.G1_2CommonWindowAllocatedRestrictionConditional
import Research.NoiseSelectedRectification.P2NSRSAllocatedPieceZeroFibreRestriction
import Research.NoiseSelectedRectification.P2NSRSCleanStratumCompatibility
import Research.NoiseSelectedRectification.P2NSRSStratumOwnership

/-!
# Pointwise witness bridge for an allocated zero-fibre restriction

The existing allocation API proves measurability of an allocated rectangle
piece and identifies its physical base with its zero-fibre restriction.  It
does not prove that this restriction lies in one fixed-source chart image.
This atom isolates the exact missing input as a pointwise tangent witness;
under that certificate the common-window bridge applies with no additional
measurability premise.
-/

namespace VPSP.P2NSRSFixedSourceWindowImageSubset

open Set Topology MeasureTheory
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSAllocatedRectangleIntersection
open VPSP.P2NSRSAllocatedPieceZeroFibreRestriction

noncomputable section

theorem allocated_zero_restriction_eq_actual_image_pullback_of_pointwise_witness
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
    (hpoint : ∀ y : NSRSAmbient d,
      y ∈ nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n ∩
        data.zeroFibre →
      ∃ t : T, t ∈ coordinate ⁻¹' C ∧ actual t = y) :
    nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n ∩
        data.zeroFibre =
      actual '' (coordinate ⁻¹' C ∩ actual ⁻¹'
        (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n ∩
          data.zeroFibre)) := by
  let A := nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n
  let Z := data.zeroFibre
  let B := A ∩ Z
  have hA : MeasurableSet A := measurableSet_nearLevelAllocatedRectanglePiece
    data hclean howner hnonescape hne rectangle hrectangle n
  have hZ : MeasurableSet Z := by
    change MeasurableSet data.zeroFibre
    rw [NSRSFibreSkeleton.zeroFibre_eq_iUnion]
    exact MeasurableSet.iUnion (fun alpha => data.stratum_measurable alpha)
  have hB : MeasurableSet B := hA.inter hZ
  have hBsub : B ⊆ actual '' (coordinate ⁻¹' C) := by
    intro y hy
    exact hpoint y hy
  have hbridge := allocated_zero_restriction_eq_actual_image_pullback_of_common_window
    (C := C) hC coordinate hcoordinate localInverse fallback hlocal hfallback
    actual hactual A Z B rfl hB hBsub
  simpa [A, Z, B] using hbridge

end
end VPSP.P2NSRSFixedSourceWindowImageSubset

#print axioms VPSP.P2NSRSFixedSourceWindowImageSubset.allocated_zero_restriction_eq_actual_image_pullback_of_pointwise_witness
