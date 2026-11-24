import Research.NoiseSelectedRectification.P2NSRSActualZeroSlicePhysicalBaseArea
import Research.NoiseSelectedRectification.P2NSRSCountablePhysicalBaseAreaAggregation

/-!
# Countable actual-zero-slice physical-base area assembly

This composes the checked local fixed-level Hausdorff formula with the
countable one-time physical-base aggregation.  It applies when a caller has
proved that every allocated rectangle piece is literally the image of a Borel
tangent subcell under one actual zero slice.  That image condition is kept
explicit: it is the remaining bridge from allocation geometry to local charts.
-/

namespace VPSP.P2NSRSCountableActualZeroSliceAreaAssembly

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

noncomputable section

/-- If a countable allocated rectangle refinement is realized by Borel
subcells of one owned actual zero slice, its literal physical-base Hausdorff
area is the countable sum of the checked local normal-Gram integrals.  The
allocated-piece/image equality is an explicit hypothesis, so this theorem
does not claim that generic NSR-S allocation cells are saturated chart images.
-/
theorem exists_countable_actualZeroSlice_physicalBase_area_assembly
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (alpha : ι) (x : data.stratum alpha)
    (rectangle : ℕ → Set (NSRSAmbient d))
    (hrectangle : ∀ n, MeasurableSet (rectangle n)) :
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
      (∀ i, nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i =
        actualZeroSlice data hclean (x : NSRSAmbient d) '' tangentCell i) →
      Measure.euclideanHausdorffMeasure n (canonicalOwnedPhysicalBase data
        (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne ∩ ⋃ i, rectangle i)) =
        ∑' i, ∫⁻ t in tangentCell i, ENNReal.ofReal
          (normalGramFactor (actualTangentMap data hclean (x : NSRSAmbient d)
            (p0.fst, t))) ∂(Measure.euclideanHausdorffMeasure n) := by
  dsimp only
  obtain ⟨r, hr, hlocal⟩ :=
    exists_owned_actualZeroSlice_physicalBase_area_formula data hclean
      (x : NSRSAmbient d) howner alpha x.property
  refine ⟨r, hr, ?_⟩
  intro tangentCell hsub hmeas himage
  apply physicalBaseArea_eq_tsum_of_local_area_identifications
    data hclean howner hnonescape hne rectangle hrectangle
    (Measure.euclideanHausdorffMeasure _) (fun i =>
      ∫⁻ t in tangentCell i, ENNReal.ofReal
        (normalGramFactor (actualTangentMap data hclean (x : NSRSAmbient d)
          ((euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) (x : NSRSAmbient d)).fst, t)))
        ∂(Measure.euclideanHausdorffMeasure _))
  intro i
  obtain ⟨hbase, harea⟩ := hlocal (tangentCell i) (hsub i) (hmeas i)
  calc
    Measure.euclideanHausdorffMeasure _ (canonicalOwnedPhysicalBase data
        (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i)) =
        Measure.euclideanHausdorffMeasure _ (canonicalOwnedPhysicalBase data
          (actualZeroSlice data hclean (x : NSRSAmbient d) '' tangentCell i)) := by
      rw [himage i]
    _ = ∫⁻ t in tangentCell i, ENNReal.ofReal
        (normalGramFactor (actualTangentMap data hclean (x : NSRSAmbient d)
          ((euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) (x : NSRSAmbient d)).fst, t)))
          ∂(Measure.euclideanHausdorffMeasure _) := harea

end
end VPSP.P2NSRSCountableActualZeroSliceAreaAssembly

#print axioms VPSP.P2NSRSCountableActualZeroSliceAreaAssembly.exists_countable_actualZeroSlice_physicalBase_area_assembly
