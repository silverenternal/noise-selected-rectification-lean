import Research.NoiseSelectedRectification.P2NSRSCompactCoreLocalProductRectangles
import Research.NoiseSelectedRectification.P2NSRSAllocatedRectangleIntersection

/-!
# Conditional allocated-to-rectangle witness on a compact core

The finite physical-rectangle cover of a compact literal stratum core is not
itself an allocation theorem.  This atom isolates the exact additional
hypothesis needed for an allocated-to-image witness: if the allocated
zero-fibre restriction is known to lie in the finite rectangle union, then
one can choose a finite rectangle index pointwise.  The result is purely
set-theoretic and kernel checked; it carries no hidden measure or coarea
claim.
-/

namespace VPSP.P2NSRSCompactCoreLocalProductRectangles

open Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSAllocatedRectangleIntersection

noncomputable section

/-- A finite rectangle cover yields an explicit pointwise rectangle witness
for every point of an allocated zero-fibre restriction, provided the missing
allocation-to-rectangle containment is supplied as a hypothesis. -/
theorem allocated_zeroFibre_pointwise_finset_rectangle_witness
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι}
    {K : Set (NSRSAmbient d)}
    (R : K → Set (NSRSAmbient d)) (t : Finset K)
    (A : Set (NSRSAmbient d))
    (halloc : A ∩ data.zeroFibre ⊆ ⋃ y ∈ (t : Set K), R y) :
    ∀ z ∈ A ∩ data.zeroFibre,
      ∃ y : K, y ∈ (t : Set K) ∧ z ∈ R y := by
  intro z hz
  have hzUnion : z ∈ ⋃ y ∈ (t : Set K), R y := halloc hz
  rcases Set.mem_iUnion.1 hzUnion with ⟨y, hy⟩
  rcases Set.mem_iUnion.1 hy with ⟨hyt, hzR⟩
  exact ⟨y, hyt, hzR⟩

/-- Same witness specialized to the canonical near-level allocated rectangle
piece.  This is the sharp conditional bridge to the finite compact-core
rectangle family: the only non-geometric premise is the explicit inclusion
of the allocated zero-fibre piece into that family. -/
theorem nearLevelAllocatedPiece_zeroFibre_pointwise_finset_rectangle_witness
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d))
    (n : ℕ)
    {K : Set (NSRSAmbient d)}
    (R : K → Set (NSRSAmbient d)) (t : Finset K)
    (halloc :
      nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n ∩
          data.zeroFibre ⊆ ⋃ y ∈ (t : Set K), R y) :
    ∀ z ∈ nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n ∩
        data.zeroFibre,
      ∃ y : K, y ∈ (t : Set K) ∧ z ∈ R y := by
  intro z hz
  exact allocated_zeroFibre_pointwise_finset_rectangle_witness
    R t
    (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n)
    halloc z hz

end
end VPSP.P2NSRSCompactCoreLocalProductRectangles

#print axioms VPSP.P2NSRSCompactCoreLocalProductRectangles.allocated_zeroFibre_pointwise_finset_rectangle_witness
#print axioms VPSP.P2NSRSCompactCoreLocalProductRectangles.nearLevelAllocatedPiece_zeroFibre_pointwise_finset_rectangle_witness
