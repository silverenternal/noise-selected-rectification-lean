import Research.NoiseSelectedRectification.P2NSRSAllocatedPieceActualZeroSliceObstruction
import Research.NoiseSelectedRectification.P2NSRSNearLevelPhysicalAllocation
import Research.NoiseSelectedRectification.P2NSRSMinimalSingleCellImageRealization20260918

/-!
# Forward slice realization forces allocated fibre purity

The ambient near-level allocation is not fibre-pure by construction.  But an
explicit *forward* realization of every point of one allocated rectangle piece
by a sufficiently local actual zero slice forces fibre purity: the local slice
is already known to lie in the literal target fibre.  Consequently the
separate fibre-purity premise in the older one-cell image interface is
redundant whenever this forward realization is available on the owned local
window.

This does not derive the forward realization from allocation or owner
incidence.  The finite owner-incidence countermodel still excludes that step.
-/

namespace VPSP.G1_2AllocatedForwardSliceForcesFibrePurity20260921

open Set Metric
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSAllocatedRectangleIntersection
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2ActualTangentSliceArea
open VPSP.P2NSRSAllocatedPieceActualZeroSliceObstruction
open VPSP.P2NSRSMinimalSingleCellImageRealization

noncomputable section

/-- On the local actual-slice window, forward allocated-to-slice realization
forces the whole allocated rectangle piece into the literal zero fibre. -/
theorem exists_owned_forward_slice_realization_forces_allocated_fibre_purity
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (alpha : ι) (x : data.stratum alpha)
    (rectangle : ℕ → Set (NSRSAmbient d)) (i : ℕ) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) (x : NSRSAmbient d)
    ∃ r > 0, ∀ cell ⊆ closedBall p0.snd r, MeasurableSet cell →
      nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i ⊆
        actualZeroSlice data hclean (x : NSRSAmbient d) '' cell →
      nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i ⊆
        data.zeroFibre := by
  dsimp only
  obtain ⟨r, hr, hslice⟩ := exists_owned_actualZeroSlice_image_subset_zeroFibre
    data hclean howner alpha x
  refine ⟨r, hr, ?_⟩
  intro cell hcell hmeas hforward
  exact hforward.trans (hslice cell hcell hmeas)

/-- The same local forward realization, together with the reverse
normal-window inclusion, gives an exact whole-piece slice image without an
independent fibre-purity hypothesis. -/
theorem exists_owned_two_sided_slice_realization_eq_allocated_piece
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (alpha : ι) (x : data.stratum alpha)
    (rectangle : ℕ → Set (NSRSAmbient d)) (i : ℕ) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) (x : NSRSAmbient d)
    ∃ r > 0, ∀ cell ⊆ closedBall p0.snd r, MeasurableSet cell →
      nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i ⊆
        actualZeroSlice data hclean (x : NSRSAmbient d) '' cell →
      actualZeroSlice data hclean (x : NSRSAmbient d) '' cell ⊆
        nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i →
      nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i =
        actualZeroSlice data hclean (x : NSRSAmbient d) '' cell := by
  dsimp only
  obtain ⟨r, hr, hpure⟩ :=
    exists_owned_forward_slice_realization_forces_allocated_fibre_purity
      data hclean howner hnonescape hne alpha x rectangle i
  refine ⟨r, hr, ?_⟩
  intro cell hcell hmeas hforward hbackward
  exact image_eq_of_subset_zeroFibre_and_pointwise_slice_membership
    (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i)
    data.zeroFibre (actualZeroSlice data hclean (x : NSRSAmbient d)) cell
    (hpure cell hcell hmeas hforward)
    (fun y hy => by
      rcases hforward hy with ⟨t, ht, hty⟩
      exact ⟨t, ht, hty⟩)
    (fun t ht => hbackward ⟨t, ht, rfl⟩)

end
end VPSP.G1_2AllocatedForwardSliceForcesFibrePurity20260921

#print axioms VPSP.G1_2AllocatedForwardSliceForcesFibrePurity20260921.exists_owned_forward_slice_realization_forces_allocated_fibre_purity
#print axioms VPSP.G1_2AllocatedForwardSliceForcesFibrePurity20260921.exists_owned_two_sided_slice_realization_eq_allocated_piece
