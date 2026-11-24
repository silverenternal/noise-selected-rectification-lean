import Research.NoiseSelectedRectification.P2NSRSNearLevelPhysicalAllocation

/-!
# The promoted ambient allocation cannot consist of zero-slice images

The actual promoted allocation covers an open positive near-level set. If the
literal zero fibre has empty interior, that open set necessarily contains an
off-fibre point. At least one promoted cell therefore cannot be contained in
the zero fibre, much less be an image of a local actual zero slice. This
separates the ambient cells used by the posterior from their labelled
zero-fibre bases used by local Hausdorff area.
-/

namespace VPSP.N2PromotedCellZeroSliceObstruction20260926

open Set Metric Topology
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The actual promoted allocation necessarily has an off-fibre cell when the
literal fibre has empty interior. This is a consequence of the F-derived
near-level cover, not an arbitrary set-theoretic surrogate. -/
theorem exists_promoted_cell_with_off_fibre_point
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (hempty : interior data.zeroFibre = ∅) :
    ∃ n : ℕ, ∃ z : NSRSAmbient d,
      z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ∧
      z ∉ data.zeroFibre := by
  let level := Classical.choose hnonescape
  have hlevel : 0 < level := (Classical.choose_spec hnonescape).1
  have hopen : IsOpen (residualNearLevelSet data level) := by
    unfold residualNearLevelSet NSRSFibreSkeleton.residual
    exact isOpen_lt (continuous_norm.comp
      (hclean.1.continuous.sub continuous_const)) continuous_const
  have hne_saved : data.zeroFibre.Nonempty := hne
  obtain ⟨x, hx⟩ := hne
  have hxnear : x ∈ residualNearLevelSet data level := by
    change ‖data.residual x‖ < level
    rw [hx]
    simpa using hlevel
  have hnot : ¬ residualNearLevelSet data level ⊆ data.zeroFibre := by
    intro hsub
    have hxint : x ∈ interior data.zeroFibre :=
      mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hopen.mem_nhds hxnear) hsub)
    simp [hempty] at hxint
  obtain ⟨z, hznear, hzoff⟩ := Set.not_subset.mp hnot
  have hcover : z ∈ nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne_saved := by
    exact residualNearLevelSet_subset_nearLevelCanonicalAllocatedRegion
      data hclean howner hnonescape hne_saved hznear
  rcases Set.mem_iUnion.mp hcover with ⟨n, hn⟩
  exact ⟨n, z, hn, hzoff⟩


/-- No family of exact-fibre images can contain every original promoted
ambient cell. In particular, local zero-slice area constants cannot be
applied to the *whole* posterior allocation by relabelling its cells. -/
theorem not_all_promoted_cells_subsets_of_fibre_images
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (hempty : interior data.zeroFibre = ∅)
    (image : ℕ → Set (NSRSAmbient d))
    (himage : ∀ n, image n ⊆ data.zeroFibre) :
    ¬ ∀ n, nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n ⊆ image n := by
  intro hall
  obtain ⟨n, z, hzcell, hzoff⟩ :=
    exists_promoted_cell_with_off_fibre_point data hclean howner hnonescape hne hempty
  exact hzoff (himage n (hall n hzcell))

end
end VPSP.N2PromotedCellZeroSliceObstruction20260926

#print axioms VPSP.N2PromotedCellZeroSliceObstruction20260926.exists_promoted_cell_with_off_fibre_point
#print axioms VPSP.N2PromotedCellZeroSliceObstruction20260926.not_all_promoted_cells_subsets_of_fibre_images
