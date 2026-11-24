import Research.NoiseSelectedRectification.G1_2RefinedSourceWindowCover20260921
import Research.NoiseSelectedRectification.P2NSRSNearLevelFrozenGramInterface

/-!
# Exact canonical-slice refinement of a zero-fibre anchored local cell

A local refined cell and the promoted canonical allocation are independently
chosen.  Consequently a whole refined zero slice cannot be placed in one
canonical child without an additional alignment theorem.  This atom proves
what is available without that extra datum: intersecting the local cell with
the canonical allocation gives an exact, disjoint canonical-slice refinement.
On every nonempty intersection, the two independently derived literal stratum
labels coincide.
-/

namespace VPSP.G2_2RefinedCanonicalSliceIntersection20260923

open Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSGlobalPhysicalCover VPSP.G1_2RefinedSourceWindowCover20260921

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- A local cell contained in the zero-fibre-anchored source has its literal
zero-fibre part in the stratum chosen at its anchor. -/
theorem refinedCell_inter_zeroFibre_subset_anchor_stratum
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (commonWindow : data.zeroFibre → Set (NSRSAmbient d))
    (x : data.zeroFibre) (cell : Set (NSRSAmbient d))
    (hcell : cell ⊆ refinedSourceWindowNeighborhood data hclean howner commonWindow x) :
    cell ∩ data.zeroFibre ⊆ data.stratum (chosenStratumOfZeroFibre data x) := by
  intro z hz
  have hzsource : z ∈ zeroFibreCanonicalSource data hclean howner x :=
    (hcell hz.1).1
  apply (zeroFibreCanonicalSource_recognizes_chosen_stratum
    data hclean howner x hzsource).mp
  exact sub_eq_zero.mp hz.2

/-- On a nonempty common zero-fibre subcell, the refined anchor label and the
canonical allocation label must be the same literal stratum label. -/
theorem anchorLabel_eq_canonicalLabel_of_nonempty_common_zeroSubcell
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (commonWindow : data.zeroFibre → Set (NSRSAmbient d))
    (x : data.zeroFibre) (cell : Set (NSRSAmbient d))
    (hcell : cell ⊆ refinedSourceWindowNeighborhood data hclean howner commonWindow x)
    (k : ℕ)
    (hcommon : (cell ∩ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne k ∩
      data.zeroFibre).Nonempty) :
    chosenStratumOfZeroFibre data x =
      nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne k := by
  rcases hcommon with ⟨z, ⟨hzcell, hzcanon⟩, hzero⟩
  have hanchor : z ∈ data.stratum (chosenStratumOfZeroFibre data x) :=
    refinedCell_inter_zeroFibre_subset_anchor_stratum data hclean howner commonWindow x cell
      hcell ⟨hzcell, hzero⟩
  have hcanonical : z ∈ data.stratum
      (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne k) := by
    apply (forward_eq_target_iff_mem_stratum_of_mem_nearLevelCanonicalAllocatedCell
      data hclean howner hnonescape hne k hzcanon).mp
    change data.forward z - data.target = 0 at hzero
    exact sub_eq_zero.mp hzero
  by_contra hlabels
  exact Set.disjoint_left.1 (data.strata_pairwise_disjoint hlabels) hanchor hcanonical

/-- Intersecting any local cell with a canonical allocated cell and the exact
zero fibre gives literally the corresponding canonical labelled slice. -/
theorem localCell_inter_canonicalCell_inter_zeroFibre_eq_inter_slice
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (cell : Set (NSRSAmbient d)) (k : ℕ) :
    cell ∩ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne k ∩
        data.zeroFibre =
      cell ∩ nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne k := by
  ext z
  constructor
  · rintro ⟨⟨hzcell, hzcanonical⟩, hzero⟩
    refine ⟨hzcell, ?_⟩
    rw [← nearLevelCanonicalAllocatedCell_inter_zeroFibre_eq_inter_stratum
      data hclean howner hnonescape hne k]
    exact ⟨hzcanonical, hzero⟩
  · rintro ⟨hzcell, hslice⟩
    rw [← nearLevelCanonicalAllocatedCell_inter_zeroFibre_eq_inter_stratum
      data hclean howner hnonescape hne k] at hslice
    exact ⟨⟨hzcell, hslice.1⟩, hslice.2⟩

/-- The zero-fibre part of any local refined cell is exactly the countable
union of its intersections with the already allocated canonical slices.
This is an equality of literal sets; it introduces neither a measure transport
nor a claim that all local mass lies in one canonical child. -/
theorem refinedCell_inter_zeroFibre_eq_iUnion_inter_canonicalSlices
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (cell : Set (NSRSAmbient d)) :
    cell ∩ data.zeroFibre = ⋃ k,
      cell ∩ nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne k := by
  ext z
  constructor
  · rintro ⟨hzcell, hzero⟩
    rw [zeroFibre_eq_iUnion_nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne] at hzero
    rcases Set.mem_iUnion.1 hzero with ⟨k, hslice⟩
    exact Set.mem_iUnion.2 ⟨k, hzcell, hslice⟩
  · intro hz
    rcases Set.mem_iUnion.1 hz with ⟨k, hzcell, hslice⟩
    refine ⟨hzcell, ?_⟩
    have hcellzero : z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne k ∩
        data.zeroFibre := by
      rw [nearLevelCanonicalAllocatedCell_inter_zeroFibre_eq_inter_stratum
        data hclean howner hnonescape hne k]
      exact hslice
    exact hcellzero.2

end
end VPSP.G2_2RefinedCanonicalSliceIntersection20260923

#print axioms VPSP.G2_2RefinedCanonicalSliceIntersection20260923.refinedCell_inter_zeroFibre_subset_anchor_stratum
#print axioms VPSP.G2_2RefinedCanonicalSliceIntersection20260923.anchorLabel_eq_canonicalLabel_of_nonempty_common_zeroSubcell
#print axioms VPSP.G2_2RefinedCanonicalSliceIntersection20260923.localCell_inter_canonicalCell_inter_zeroFibre_eq_inter_slice
#print axioms VPSP.G2_2RefinedCanonicalSliceIntersection20260923.refinedCell_inter_zeroFibre_eq_iUnion_inter_canonicalSlices
