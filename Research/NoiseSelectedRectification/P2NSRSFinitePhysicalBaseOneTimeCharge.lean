import Research.NoiseSelectedRectification.P2NSRSAllocatedRectangleIntersection

/-!
# One-time physical-base charge for finite allocated rectangle refinements

The ambient allocation and a finite rectangle family have an exact common
refinement.  Intersecting its pieces with the literal target fibre preserves
disjointness, so any one fixed measure on the physical base charges each
point once.  This is independent of a normal-coordinate product saturation
condition and is therefore available before the unresolved normal-section
comparison.
-/

namespace VPSP.P2NSRSFinitePhysicalBaseOneTimeCharge

open MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSPhysicalBaseIncidence VPSP.P2NSRSAllocatedRectangleIntersection

noncomputable section

/-- Literal physical bases of the allocated rectangle pieces are pairwise
disjoint.  This is the one-time incidence fact: no physical zero-fibre point
can contribute to two rectangle charges after the common ambient allocation
has been disjointified. -/
theorem pairwiseDisjoint_canonicalOwnedPhysicalBase_nearLevelAllocatedRectanglePiece
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d)) :
    Pairwise (Function.onFun Disjoint (fun n => canonicalOwnedPhysicalBase data
      (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n))) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  intro z hzi hzj
  exact (pairwiseDisjoint_nearLevelAllocatedRectanglePiece
    data hclean howner hnonescape hne rectangle hij).le_bot ⟨hzi.1, hzj.1⟩

/-- A finite Borel rectangle refinement charges the literal physical base
exactly once for any chosen measure on ambient space.  The only geometric
input is the existing shared allocated-region/rectangle intersection; no
ambient source-head coverage or normal product containment is used. -/
theorem measure_canonicalOwnedPhysicalBase_restrictedAllocation_eq_sum_rectanglePieces
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d)) (N : ℕ)
    (hrectangle : ∀ n, MeasurableSet (rectangle n))
    (hfinite : ∀ n, N ≤ n → rectangle n = ∅)
    (mu : Measure (NSRSAmbient d)) :
    mu (canonicalOwnedPhysicalBase data
      (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne ∩ ⋃ n, rectangle n)) =
      ∑ n ∈ Finset.range N, mu (canonicalOwnedPhysicalBase data
        (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n)) := by
  rw [canonicalOwnedPhysicalBase_finite_restricted_nearLevelAllocation_eq_union
    data hclean howner hnonescape hne rectangle N hrectangle hfinite]
  apply measure_biUnion_finset
  · intro i hi j hj hij
    exact pairwiseDisjoint_canonicalOwnedPhysicalBase_nearLevelAllocatedRectanglePiece
      data hclean howner hnonescape hne rectangle hij
  · intro n hn
    exact measurableSet_canonicalOwnedPhysicalBase data hclean
      (measurableSet_nearLevelAllocatedRectanglePiece
        data hclean howner hnonescape hne rectangle hrectangle n)

end

end VPSP.P2NSRSFinitePhysicalBaseOneTimeCharge

#print axioms VPSP.P2NSRSFinitePhysicalBaseOneTimeCharge.pairwiseDisjoint_canonicalOwnedPhysicalBase_nearLevelAllocatedRectanglePiece
#print axioms VPSP.P2NSRSFinitePhysicalBaseOneTimeCharge.measure_canonicalOwnedPhysicalBase_restrictedAllocation_eq_sum_rectanglePieces
