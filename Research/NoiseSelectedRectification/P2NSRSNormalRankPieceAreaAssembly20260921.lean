import Research.NoiseSelectedRectification.P2NSRSBorelSubfibreTangentBallAreaAssembly20260921

/-!
# Refined area assembly on one Borel normal-rank piece

This composes the finite-dimensional Borel normal-rank partition with the
Borel-subfibre local-ball assembly.  It yields one genuine countable
normal-Gram area identity for each nonempty rank piece.  No cross-rank sum is
formed, because Hausdorff dimensions may differ.
-/

namespace VPSP.P2NSRSNormalRankPieceAreaAssembly20260921

open MeasureTheory Set
open scoped ENNReal BigOperators
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2ActualTangentSliceArea VPSP.P2ActualInverseTangentJacobian
open VPSP.P2NSRSNormalRankBorelPartition20260921
open VPSP.P2NSRSBorelSubfibreTangentBallAreaAssembly20260921

noncomputable section

set_option maxHeartbeats 800000

/-- Every nonempty literal zero-fibre piece with one fixed actual derivative
range rank has its own countable refined actual-slice normal-Gram area
identity.  The output dimension is intrinsic to that rank piece. -/
theorem exists_normalRankPiece_refined_actualSlice_area_assembly
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data) (q : ℕ)
    (hne : (zeroFibreNormalRankPiece data q).Nonempty) :
    ∃ n : ℕ, ∃ centers : ℕ → zeroFibreNormalRankPiece data q,
      ∃ U : ℕ → Set (NSRSAmbient d),
        (∀ i, MeasurableSet (disjointifyCover U i)) ∧
        Pairwise (Function.onFun Disjoint (disjointifyCover U)) ∧
        zeroFibreNormalRankPiece data q ⊆ ⋃ i, disjointifyCover U i ∧
        ∃ cell : (i : ℕ) → Set
          ((fderiv ℝ (derivativeRangeResidual data.forward (centers i : NSRSAmbient d))
            (centers i : NSRSAmbient d)).toLinearMap.ker),
          (∀ i, MeasurableSet (cell i)) ∧
          (∀ i, actualZeroSlice data hclean (centers i : NSRSAmbient d) '' cell i =
            disjointifyCover U i ∩ zeroFibreNormalRankPiece data q) ∧
          Measure.euclideanHausdorffMeasure n (zeroFibreNormalRankPiece data q) = ∑' i,
            ∫⁻ t in cell i, ENNReal.ofReal
              (normalGramFactor (actualTangentMap data hclean (centers i : NSRSAmbient d)
                ((euclideanRankSelectedProductCoordinate data.forward
                  (hclean.1.of_le (by norm_num)) (centers i : NSRSAmbient d)
                  (centers i : NSRSAmbient d)).fst, t))) ∂
                (Measure.euclideanHausdorffMeasure n) := by
  obtain ⟨n, hdim⟩ :=
    exists_commonTangentKerDimension_zeroFibreNormalRankPiece data hclean q hne
  refine ⟨n, ?_⟩
  exact exists_borelSubfibre_actualSlice_area_assembly data hclean howner
    (zeroFibreNormalRankPiece data q)
    (measurableSet_zeroFibreNormalRankPiece data hclean q)
    inter_subset_left hne n hdim

end
end VPSP.P2NSRSNormalRankPieceAreaAssembly20260921

#print axioms VPSP.P2NSRSNormalRankPieceAreaAssembly20260921.exists_normalRankPiece_refined_actualSlice_area_assembly
