import Research.NoiseSelectedRectification.G1_2FixedSourceZeroFibreAreaAtom20260919
import Research.NoiseSelectedRectification.P2NSRSMinimalSingleCellImageRealization20260918

/-!
# Allocated local-section image realization

This bridge closes the purely logical gap between a certified local section of
one allocated rectangle piece and the fixed-source Borel/area interface.  It
keeps fibre-purity, both pointwise section directions, chart agreement, and
window containment explicit.  In particular, allocation alone supplies none
of these geometric certificates.
-/

namespace VPSP.G1_2AllocatedLocalSectionImageRealization20260921

open Set Metric MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion VPSP.P2NSRSAllocatedRectangleIntersection
open VPSP.P2NSRSPhysicalBaseIncidence VPSP.P2ActualTangentSliceArea
open VPSP.P2ActualInverseTangentJacobian
open VPSP.G1_2FixedSourceZeroFibreAreaAtom20260919
open VPSP.P2NSRSMinimalSingleCellImageRealization

noncomputable section

/-- A measurable, fibre-pure allocated rectangle piece with a two-sided local
section certificate realizes the exact Borel pullback, canonical physical
base, and tangent Hausdorff-area identity used by G2-1. -/
theorem allocated_local_section_pullback_owned_area
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d)) (i : ℕ)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (hpiece : MeasurableSet
      (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i))
    (cell : Set ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (hcell : MeasurableSet cell)
    (hcell_ball : ∀ r : ℝ, 0 < r → cell ⊆ closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd r)
    (hfibre : nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i ⊆
      data.zeroFibre)
    (hforward : ∀ y ∈ nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i,
      ∃ t ∈ cell, actualZeroSlice data hclean x t = y)
    (hbackward : ∀ t ∈ cell, actualZeroSlice data hclean x t ∈
      nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i)
    (rC : ℝ) (hrC : 0 < rC)
    (hC : MeasurableSet (closedBall (euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x) rC))
    (htarget : closedBall (euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x) rC ⊆
      (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).target)
    (hactual : ∀ t,
      WithLp.toLp 2 ((euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).fst, t) ∈
        closedBall (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x) rC →
      actualZeroSlice data hclean x t =
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm
          (WithLp.toLp 2 ((euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) x x).fst, t)))
    (hwindow : nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i ⊆
      actualZeroSlice data hclean x ''
        ((fun t => WithLp.toLp 2
          ((euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) x x).fst, t)) ⁻¹'
          closedBall (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) x x) rC)) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    MeasurableSet ((fun t => WithLp.toLp 2 (p0.fst, t)) ⁻¹' closedBall p0 rC ∩
      (actualZeroSlice data hclean x) ⁻¹'
        nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i) ∧
    actualZeroSlice data hclean x ''
      ((fun t => WithLp.toLp 2 (p0.fst, t)) ⁻¹' closedBall p0 rC ∩
        (actualZeroSlice data hclean x) ⁻¹'
          nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i) =
        nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i ∧
    canonicalOwnedPhysicalBase data
      (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i) =
        nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i ∧
    Measure.euclideanHausdorffMeasure
        (Module.finrank ℝ
          (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
        (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i) =
      ∫⁻ t in cell, ENNReal.ofReal
        (normalGramFactor (actualTangentMap data hclean x (p0.fst, t))) ∂
          (Measure.euclideanHausdorffMeasure
            (Module.finrank ℝ
              (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) := by
  have himage := nearLevelAllocatedRectanglePiece_eq_actualZeroSlice_image_of_fibre_pure
    data hclean howner hnonescape hne rectangle i x cell hfibre hforward hbackward
  exact exists_fixed_source_zero_fibre_pullback_and_owned_area data hclean howner alpha hx
    (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i)
    hpiece hfibre cell hcell hcell_ball himage rC hrC hC htarget hactual hwindow

end
end VPSP.G1_2AllocatedLocalSectionImageRealization20260921

#print axioms VPSP.G1_2AllocatedLocalSectionImageRealization20260921.allocated_local_section_pullback_owned_area
