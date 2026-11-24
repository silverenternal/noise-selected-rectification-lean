import Research.NoiseSelectedRectification.G2_1DirectionalOwnerWindowAreaBridge20260918
import Research.NoiseSelectedRectification.P2NSRSAllocatedPieceZeroFibreRestriction
import Research.NoiseSelectedRectification.P2NSRSAllocatedPieceActualZeroSliceObstruction

/-! Composition of directional allocation witnesses with the local Hausdorff
area formula.  The result concerns the physical zero-fibre restriction only.
-/
namespace VPSP.G1_2AllocatedDirectionalAreaFormula20260919
open Set Metric MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion VPSP.P2NSRSAllocatedRectangleIntersection
open VPSP.P2NSRSActualZeroSlicePhysicalBaseArea VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2ActualTangentSliceArea VPSP.P2ActualInverseTangentJacobian
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSAllocatedPieceZeroFibreRestriction
open VPSP.P2NSRSAllocatedPieceActualZeroSliceObstruction
open VPSP.G1_2NormalWindowOwnerCellBridge20260918
noncomputable section

theorem exists_allocated_zero_fibre_restriction_area_formula
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (alpha : ι) (x : data.stratum alpha)
    (rectangle : ℕ → Set (NSRSAmbient d)) (i : ℕ)
    (cell : Set ((fderiv ℝ (derivativeRangeResidual data.forward
      (x : NSRSAmbient d)) (x : NSRSAmbient d)).toLinearMap.ker)) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) (x : NSRSAmbient d)
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward (x : NSRSAmbient d))
        (x : NSRSAmbient d)).toLinearMap.ker
    ∃ r > 0, cell ⊆ closedBall p0.snd r → MeasurableSet cell →
      (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i ∩
        data.zeroFibre ⊆ actualZeroSlice data hclean (x : NSRSAmbient d) '' cell) →
      (actualZeroSlice data hclean (x : NSRSAmbient d) '' cell ⊆
        nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i) →
      canonicalOwnedPhysicalBase data
        (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i) =
        actualZeroSlice data hclean (x : NSRSAmbient d) '' cell ∧
      Measure.euclideanHausdorffMeasure n
        (canonicalOwnedPhysicalBase data
          (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i)) =
        ∫⁻ t in cell, ENNReal.ofReal
          (normalGramFactor (actualTangentMap data hclean (x : NSRSAmbient d) (p0.fst, t)))
          ∂(Measure.euclideanHausdorffMeasure n) := by
  dsimp only
  obtain ⟨r, hr, hlocal⟩ := exists_owned_actualZeroSlice_physicalBase_area_formula
    data hclean (x : NSRSAmbient d) howner alpha x.property
  obtain ⟨r0, hr0, hzero⟩ := exists_owned_actualZeroSlice_image_subset_zeroFibre
    data hclean howner alpha x
  let rmin := min r r0
  have hrmin : 0 < rmin := lt_min hr hr0
  refine ⟨rmin, hrmin, ?_⟩
  intro hcell hmeas hownerCell hnormalWindow
  have hcellr : cell ⊆ closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) (x : NSRSAmbient d)).snd r :=
    hcell.trans (closedBall_subset_closedBall (min_le_left _ _))
  have hcellr0 : cell ⊆ closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) (x : NSRSAmbient d)).snd r0 :=
    hcell.trans (closedBall_subset_closedBall (min_le_right _ _))
  have himageFibre := hzero cell hcellr0 hmeas
  have heq := nearLevelAllocatedRectanglePiece_inter_zeroFibre_eq_actualZeroSlice_image
    data hclean howner hnonescape hne rectangle i (x : NSRSAmbient d) cell
    hownerCell hnormalWindow himageFibre
  have hbase := canonicalOwnedPhysicalBase_nearLevelAllocatedRectanglePiece_eq_zeroFibre_restriction
    data hclean howner hnonescape hne rectangle i
  have harea := hlocal cell hcellr hmeas
  have hbaseimg := hbase.trans heq
  refine ⟨hbaseimg, ?_⟩
  rw [hbaseimg]
  rw [← harea.1]
  exact harea.2

end
end VPSP.G1_2AllocatedDirectionalAreaFormula20260919
#print axioms VPSP.G1_2AllocatedDirectionalAreaFormula20260919.exists_allocated_zero_fibre_restriction_area_formula
