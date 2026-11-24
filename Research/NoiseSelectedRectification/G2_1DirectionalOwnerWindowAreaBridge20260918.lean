import Research.NoiseSelectedRectification.G1_2NormalWindowOwnerCellBridge20260918
import Research.NoiseSelectedRectification.P2NSRSActualZeroSlicePhysicalBaseArea

/-!
# G2-1 directional owner/window bridge with automatic fibre purity of the image

A normal-window witness puts every selected slice point in an allocated cell;
an owner-cell witness represents every fibre point of that cell.  This file
shows that, on the local tangent ball supplied by the checked zero-slice area
formula, these two directional inclusions already identify the *zero-fibre
restriction* of the allocated cell with the actual slice image.  It does not
upgrade the ambient allocated cell to a slice image.
-/

namespace VPSP.G2_1DirectionalOwnerWindowAreaBridge20260918

open Set Metric
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion VPSP.P2NSRSAllocatedRectangleIntersection
open VPSP.P2NSRSActualZeroSlicePhysicalBaseArea
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2ActualTangentSliceArea
open VPSP.G1_2NormalWindowOwnerCellBridge20260918

noncomputable section

/-- The checked local area theorem supplies the missing image-to-fibre
containment.  Consequently, owner-cell and normal-window inclusions imply an
exact equality for the physical (zero-fibre) base of one allocated cell. -/
theorem exists_allocatedZeroFibreRestriction_eq_actualZeroSlice_image_of_directional_witnesses
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (alpha : ι) (x : data.stratum alpha)
    (rectangle : ℕ → Set (NSRSAmbient d)) (i : ℕ)
    (cell : Set ((fderiv ℝ (derivativeRangeResidual data.forward (x : NSRSAmbient d))
      (x : NSRSAmbient d)).toLinearMap.ker)) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) (x : NSRSAmbient d)
    ∃ r > 0, (cell ⊆ closedBall p0.snd r) → MeasurableSet cell →
      (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i ∩
        data.zeroFibre ⊆ actualZeroSlice data hclean (x : NSRSAmbient d) '' cell) →
      (actualZeroSlice data hclean (x : NSRSAmbient d) '' cell ⊆
        nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i) →
      nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i ∩
        data.zeroFibre = actualZeroSlice data hclean (x : NSRSAmbient d) '' cell := by
  dsimp only
  obtain ⟨r, hr, hlocal⟩ := exists_owned_actualZeroSlice_area_formula
    data hclean (x : NSRSAmbient d) howner alpha x.property
  refine ⟨r, hr, ?_⟩
  intro hcell hmeas hownerCell hnormalWindow
  have himageFibre : actualZeroSlice data hclean (x : NSRSAmbient d) '' cell ⊆
      data.zeroFibre := by
    rintro y ⟨t, ht, rfl⟩
    obtain ⟨hstratum, _harea⟩ := hlocal.2 cell hcell hmeas
    exact sub_eq_zero.mpr (forward_eq_target_of_mem_stratum data alpha (hstratum t ht))
  exact nearLevelAllocatedRectanglePiece_inter_zeroFibre_eq_actualZeroSlice_image
    data hclean howner hnonescape hne rectangle i (x : NSRSAmbient d) cell
    hownerCell hnormalWindow himageFibre

end
end VPSP.G2_1DirectionalOwnerWindowAreaBridge20260918

#print axioms VPSP.G2_1DirectionalOwnerWindowAreaBridge20260918.exists_allocatedZeroFibreRestriction_eq_actualZeroSlice_image_of_directional_witnesses
