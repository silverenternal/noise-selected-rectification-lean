import Research.NoiseSelectedRectification.P2NSRSCountableVariableActualZeroSliceCommonRank
import Research.NoiseSelectedRectification.P2NSRSAllocatedPieceZeroFibreRestriction

/-!
# Common-rank area assembly from zero-fibre restrictions

This is the strongest countable G2-1 interface currently available without a
global coarea theorem.  The dimension is inferred from one common NSR-S
normal rank, while the geometric premise is stated on the literal zero-fibre
restriction of each allocated piece.  The latter is exactly its canonical
physical base, so no ambient rectangle is mistakenly identified with a
zero-slice image.
-/

namespace VPSP.P2NSRSCountableCommonRankZeroFibreAreaAssembly

open MeasureTheory Set Metric
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSAllocatedRectangleIntersection
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2ActualInverseTangentJacobian
open VPSP.P2ActualTangentSliceArea
open VPSP.P2NSRSAllocatedPieceZeroFibreRestriction
open VPSP.P2NSRSCountableVariableActualZeroSliceCommonRank

noncomputable section

set_option maxHeartbeats 800000

/-- Common-normal-rank countable normal-Gram assembly with the weakest
geometric input: each allocated rectangle is only required to have its
zero-fibre restriction equal to a local actual-slice image. -/
theorem exists_countable_commonNormalRank_zeroFibre_area_assembly
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d))
    (hrectangle : ∀ i, MeasurableSet (rectangle i))
    (alpha : ℕ → ι) (x : ∀ i, data.stratum (alpha i))
    (q : ℕ) (hrank : ∀ i, data.normalRank (x i : NSRSAmbient d) = q) :
    ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧ ∀ tangentCell : ∀ i, Set
      ((fderiv ℝ (derivativeRangeResidual data.forward (x i : NSRSAmbient d))
        (x i : NSRSAmbient d)).toLinearMap.ker),
      (∀ i, tangentCell i ⊆ closedBall
        ((euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) (x i : NSRSAmbient d)
          (x i : NSRSAmbient d)).snd) (r i)) →
      (∀ i, MeasurableSet (tangentCell i)) →
      (∀ i, nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i ∩
        data.zeroFibre = actualZeroSlice data hclean (x i : NSRSAmbient d) '' tangentCell i) →
      Measure.euclideanHausdorffMeasure
        (Module.finrank ℝ (fderiv ℝ
          (derivativeRangeResidual data.forward (x 0 : NSRSAmbient d))
          (x 0 : NSRSAmbient d)).toLinearMap.ker)
        (canonicalOwnedPhysicalBase data
          (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne ∩
            ⋃ i, rectangle i)) =
        ∑' i, ∫⁻ t in tangentCell i, ENNReal.ofReal
          (normalGramFactor (actualTangentMap data hclean (x i : NSRSAmbient d)
            ((euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) (x i : NSRSAmbient d)
              (x i : NSRSAmbient d)).fst, t)))
          ∂(Measure.euclideanHausdorffMeasure
            (Module.finrank ℝ (fderiv ℝ
              (derivativeRangeResidual data.forward (x i : NSRSAmbient d))
              (x i : NSRSAmbient d)).toLinearMap.ker)) := by
  obtain ⟨r, hr, hassembly⟩ :=
    exists_countable_variableActualZeroSlice_physicalBase_area_assembly_of_common_normalRank
      data hclean howner hnonescape hne rectangle hrectangle alpha x q hrank
  refine ⟨r, hr, ?_⟩
  intro tangentCell hsub hmeas hrestriction
  apply hassembly tangentCell hsub hmeas
  intro i
  rw [canonicalOwnedPhysicalBase_nearLevelAllocatedRectanglePiece_eq_zeroFibre_restriction
    data hclean howner hnonescape hne rectangle i]
  exact hrestriction i

end
end VPSP.P2NSRSCountableCommonRankZeroFibreAreaAssembly

#print axioms VPSP.P2NSRSCountableCommonRankZeroFibreAreaAssembly.exists_countable_commonNormalRank_zeroFibre_area_assembly
