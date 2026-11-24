import Research.NoiseSelectedRectification.P2NSRSNearLevelPhysicalAllocation

/-!
# The strongest currently derivable promoted-complement bridge

The near-level allocation covers the whole residual near-level set.  Hence its
*global* complement is contained in the promoted Gaussian gap.  This is an
actual geometric bridge, but it applies to the whole promoted region; it does
not identify the complement of one individual allocated cell with the gap.
That distinction is exactly the obstruction to instantiating the generic
fixed-cell ratio caller cell-by-cell.
-/

namespace VPSP.P2N3PromotedRegionGapBridge20260926

open Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion

noncomputable section

theorem compl_nearLevelCanonicalAllocatedRegion_subset_compl_residualNearLevelSet
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) :
    (Set.univ : Set (NSRSAmbient d)) \
        nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne ⊆
      (residualNearLevelSet data (Classical.choose hnonescape))ᶜ := by
  intro x hx hnear
  exact hx.2 (residualNearLevelSet_subset_nearLevelCanonicalAllocatedRegion
    data hclean howner hnonescape hne hnear)

/- The exact hImage/hGap pair available for the whole promoted region when it
is used as the selected set.  The statement is intentionally not phrased for
one allocated cell: for an individual cell, the complement still contains
other allocated cells and the gap inclusion is not derivable. -/
theorem promotedRegion_self_image_and_gap
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) :
    let A := nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne
    let physicalCell := nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne
    let promotedComplement :=
      (residualNearLevelSet data (Classical.choose hnonescape))ᶜ
    A = physicalCell ∧
      (Set.univ : Set (NSRSAmbient d)) \ A ⊆ promotedComplement := by
  dsimp
  exact ⟨rfl,
    compl_nearLevelCanonicalAllocatedRegion_subset_compl_residualNearLevelSet
      data hclean howner hnonescape hne⟩

end
end VPSP.P2N3PromotedRegionGapBridge20260926

#print axioms VPSP.P2N3PromotedRegionGapBridge20260926.compl_nearLevelCanonicalAllocatedRegion_subset_compl_residualNearLevelSet
#print axioms VPSP.P2N3PromotedRegionGapBridge20260926.promotedRegion_self_image_and_gap
