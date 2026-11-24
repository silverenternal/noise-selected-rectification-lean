import Research.NoiseSelectedRectification.G2_2CanonicalResidualTailShiftedSubset20260918

/-!
# Actual residual near-level tails and the canonical allocated tail

The promoted allocation covers the entire geometric near-level set, while its
open source cells may extend outside that set.  Thus the literal physical tail
used by the residual-barrier argument is naturally the near-level set with a
finite allocated head removed.  This file proves the one-way inclusion needed
for tail transport: that literal tail is contained in the canonical residual
allocated tail, hence in the shifted-cell union.  Equality would require the
unproved reverse inclusion of every allocated source into the near-level set.
-/

namespace VPSP.G2_2ActualResidualNearLevelTailBridge20260918

open Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.G2_2CanonicalResidualTailShiftedSubset

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The literal residual physical tail: points below the derived nonescape
level after removal of the finite allocated head. -/
def actualResidualNearLevelTail
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (N : ℕ) : Set (NSRSAmbient d) :=
  residualNearLevelSet data (Classical.choose hnonescape) ∩
    (canonicalAllocatedFiniteHead data hclean howner hnonescape hne N)ᶜ

/-- The literal near-level tail is contained in the promoted allocated
residual tail.  Only the already-proved near-level cover is used. -/
theorem actualResidualNearLevelTail_subset_canonicalAllocatedResidualTail
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (N : ℕ) :
    actualResidualNearLevelTail data hclean howner hnonescape hne N ⊆
      canonicalAllocatedResidualTail data hclean howner hnonescape hne N := by
  intro x hx
  refine ⟨?_, hx.2⟩
  exact residualNearLevelSet_subset_nearLevelCanonicalAllocatedRegion
    data hclean howner hnonescape hne hx.1

/-- Consequently the literal near-level tail is contained in the shifted
union of canonical allocated cells. -/
theorem actualResidualNearLevelTail_subset_shiftedAllocatedUnion
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (N : ℕ) :
    actualResidualNearLevelTail data hclean howner hnonescape hne N ⊆
      ⋃ i : ℕ,
        nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne (i + N) := by
  exact (actualResidualNearLevelTail_subset_canonicalAllocatedResidualTail
    data hclean howner hnonescape hne N).trans
    (canonicalAllocatedResidualTail_subset_shiftedAllocatedUnion
      data hclean howner hnonescape hne N)

/-- If one separately proves that every allocated cell lies in the derived
near-level set, then the actual near-level tail and canonical allocated tail
coincide.  This conditional form records the exact missing reverse inclusion
without presenting it as a consequence of the current allocation API. -/
theorem actualResidualNearLevelTail_eq_canonicalAllocatedResidualTail_of_allocatedRegion_subset_nearLevel
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (hregion : nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne ⊆
      residualNearLevelSet data (Classical.choose hnonescape)) (N : ℕ) :
    actualResidualNearLevelTail data hclean howner hnonescape hne N =
      canonicalAllocatedResidualTail data hclean howner hnonescape hne N := by
  apply Set.Subset.antisymm
  · exact actualResidualNearLevelTail_subset_canonicalAllocatedResidualTail
      data hclean howner hnonescape hne N
  · intro x hx
    exact ⟨hregion hx.1, hx.2⟩

end
end VPSP.G2_2ActualResidualNearLevelTailBridge20260918

#print axioms VPSP.G2_2ActualResidualNearLevelTailBridge20260918.actualResidualNearLevelTail_subset_shiftedAllocatedUnion
#print axioms VPSP.G2_2ActualResidualNearLevelTailBridge20260918.actualResidualNearLevelTail_eq_canonicalAllocatedResidualTail_of_allocatedRegion_subset_nearLevel
