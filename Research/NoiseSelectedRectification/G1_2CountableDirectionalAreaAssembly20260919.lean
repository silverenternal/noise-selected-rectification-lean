import Research.NoiseSelectedRectification.G1_2AllocatedDirectionalAreaFormula20260919
import Research.NoiseSelectedRectification.P2NSRSAllocatedPieceZeroFibreRestriction
import Research.NoiseSelectedRectification.P2NSRSAllocatedPieceActualZeroSliceObstruction

/-!
# Countable directional area assembly

This is the countable composition of the local directional owner/window
bridge with the one-time physical-base charge.  All geometric hypotheses are
kept explicit: every tangent cell must be Borel and lie in one local tangent
ball, and the owner-cell and normal-window inclusions must hold for every
allocated rectangle.  The conclusion is therefore a kernel-checked
Hausdorff-area identity, while making no claim that these hypotheses follow
from the bare NSR-S allocation definitions.
-/

namespace VPSP.G1_2CountableDirectionalAreaAssembly20260919

open MeasureTheory Set Metric
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSAllocatedRectangleIntersection
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2ActualInverseTangentJacobian
open VPSP.P2ActualTangentSliceArea
open VPSP.P2NSRSActualZeroSlicePhysicalBaseArea
open VPSP.P2NSRSCountablePhysicalBaseAreaAggregation
open VPSP.P2NSRSAllocatedPieceZeroFibreRestriction
open VPSP.P2NSRSAllocatedPieceActualZeroSliceObstruction
open VPSP.G1_2NormalWindowOwnerCellBridge20260918

noncomputable section

theorem exists_countable_directional_physicalBase_area_assembly
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (alpha : ι) (x : data.stratum alpha)
    (rectangle : ℕ → Set (NSRSAmbient d))
    (hrectangle : ∀ i, MeasurableSet (rectangle i)) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) (x : NSRSAmbient d)
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward (x : NSRSAmbient d))
        (x : NSRSAmbient d)).toLinearMap.ker
    ∃ r > 0, ∀ tangentCell : ℕ → Set
      ((fderiv ℝ (derivativeRangeResidual data.forward (x : NSRSAmbient d))
        (x : NSRSAmbient d)).toLinearMap.ker),
      (∀ i, tangentCell i ⊆ closedBall p0.snd r) →
      (∀ i, MeasurableSet (tangentCell i)) →
      (∀ i, nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne
        rectangle i ∩ data.zeroFibre ⊆
        actualZeroSlice data hclean (x : NSRSAmbient d) '' tangentCell i) →
      (∀ i, actualZeroSlice data hclean (x : NSRSAmbient d) '' tangentCell i ⊆
        nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne
          rectangle i) →
      Measure.euclideanHausdorffMeasure n
        (canonicalOwnedPhysicalBase data
          (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne ∩
            ⋃ i, rectangle i)) =
        ∑' i, ∫⁻ t in tangentCell i, ENNReal.ofReal
          (normalGramFactor (actualTangentMap data hclean (x : NSRSAmbient d)
            (p0.fst, t))) ∂(Measure.euclideanHausdorffMeasure n) := by
  dsimp only
  obtain ⟨r, hr, hlocal⟩ :=
    exists_owned_actualZeroSlice_physicalBase_area_formula data hclean
      (x : NSRSAmbient d) howner alpha x.property
  obtain ⟨r0, hr0, hzero⟩ := exists_owned_actualZeroSlice_image_subset_zeroFibre
    data hclean howner alpha x
  let rmin := min r r0
  have hrmin : 0 < rmin := lt_min hr hr0
  refine ⟨rmin, hrmin, ?_⟩
  intro tangentCell hsub hmeas hownerCell hnormalWindow
  apply physicalBaseArea_eq_tsum_of_local_area_identifications
    data hclean howner hnonescape hne rectangle hrectangle
    (Measure.euclideanHausdorffMeasure _) (fun i =>
      ∫⁻ t in tangentCell i, ENNReal.ofReal
        (normalGramFactor (actualTangentMap data hclean (x : NSRSAmbient d)
          ((euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)
              (x : NSRSAmbient d)).fst, t)))
        ∂(Measure.euclideanHausdorffMeasure _))
  intro i
  have hcellr : tangentCell i ⊆ closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) (x : NSRSAmbient d)).snd r := by
    exact (hsub i).trans (closedBall_subset_closedBall (min_le_left _ _))
  obtain ⟨hbase, harea⟩ := hlocal (tangentCell i) hcellr (hmeas i)
  have hcell0 : tangentCell i ⊆ closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) (x : NSRSAmbient d)).snd r0 := by
    exact (hsub i).trans (closedBall_subset_closedBall (min_le_right _ _))
  have himageFibre := hzero (tangentCell i) hcell0 (hmeas i)
  have hrestrict := nearLevelAllocatedRectanglePiece_inter_zeroFibre_eq_actualZeroSlice_image
    data hclean howner hnonescape hne rectangle i (x : NSRSAmbient d)
      (tangentCell i) (hownerCell i) (hnormalWindow i) himageFibre
  have hbase' := canonicalOwnedPhysicalBase_nearLevelAllocatedRectanglePiece_eq_zeroFibre_restriction
    data hclean howner hnonescape hne rectangle i
  rw [hbase'.trans hrestrict]
  rw [← hbase]
  exact harea

end
end VPSP.G1_2CountableDirectionalAreaAssembly20260919

#print axioms VPSP.G1_2CountableDirectionalAreaAssembly20260919.exists_countable_directional_physicalBase_area_assembly
