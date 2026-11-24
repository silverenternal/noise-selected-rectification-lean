import Research.NoiseSelectedRectification.P2NSRSCountableTangentBallAreaReassembly20260921
import Research.NoiseSelectedRectification.P2NSRSZeroFibreKernelRankPartition20260921

/-!
# Refined global zero-fibre area assembly at common normal rank

This is the fixed-normal-rank specialization of the refined ambient-ball
assembly.  It derives the common tangent Hausdorff dimension from a common
actual derivative range rank on the literal zero fibre, rather than accepting
that dimension as caller-supplied data.  It does not assert that clean NSR-S
hypotheses alone imply common rank.
-/

namespace VPSP.P2NSRSRefinedCommonNormalRankAreaAssembly20260921

open MeasureTheory Set
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2ActualTangentSliceArea VPSP.P2ActualInverseTangentJacobian
open VPSP.P2NSRSCountableTangentBallAreaReassembly20260921
open VPSP.P2NSRSZeroFibreKernelRankPartition20260921
open VPSP.G1_2RefinedSourceWindowCover20260921
open VPSP.G1_2RefinedSourceWindowCountableAllocation20260921

noncomputable section

/-- A common actual normal rank across the literal zero fibre supplies the
common tangent Hausdorff dimension required to sum the independently certified
ambient-ball slice areas.  The output is still only a literal-zero-fibre area
identity; it does not promote any NSR-S tail, weighting, or posterior claim. -/
theorem exists_refined_actualSlice_zeroFibre_area_assembly_of_common_normalRank
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hne : data.zeroFibre.Nonempty) (q : ℕ)
    (hrank : ∀ z : data.zeroFibre, data.normalRank (z : NSRSAmbient d) = q) :
    ∃ n : ℕ, ∃ commonWindow : data.zeroFibre → Set (NSRSAmbient d),
      (∀ z, IsOpen (commonWindow z)) ∧
      (∀ z, (z : NSRSAmbient d) ∈ commonWindow z) ∧
      ∃ centers : ℕ → data.zeroFibre,
        let U : ℕ → Set (NSRSAmbient d) := fun i =>
          refinedSourceWindowNeighborhood data hclean howner commonWindow (centers i)
        (∀ i, MeasurableSet (disjointifyCover U i)) ∧
        Pairwise (Function.onFun Disjoint (disjointifyCover U)) ∧
        data.zeroFibre ⊆ ⋃ i, disjointifyCover U i ∧
        ∃ cell : (i : ℕ) →
          Set ((fderiv ℝ (derivativeRangeResidual data.forward (centers i))
            (centers i)).toLinearMap.ker),
          (∀ i, MeasurableSet (cell i)) ∧
          (∀ i, actualZeroSlice data hclean (centers i) '' cell i =
            disjointifyCover U i ∩ data.zeroFibre) ∧
          Measure.euclideanHausdorffMeasure n data.zeroFibre = ∑' i,
            ∫⁻ t in cell i, ENNReal.ofReal
              (normalGramFactor (actualTangentMap data hclean (centers i)
                ((euclideanRankSelectedProductCoordinate data.forward
                  (hclean.1.of_le (by norm_num)) (centers i) (centers i)).fst, t))) ∂
                  (Measure.euclideanHausdorffMeasure n) := by
  obtain ⟨n, hdim⟩ := exists_common_tangentKer_dimension_of_common_normalRank
    data hclean hne q hrank
  refine ⟨n, ?_⟩
  exact exists_refined_actualSlice_zeroFibre_area_assembly
    data hclean howner hne n hdim

end
end VPSP.P2NSRSRefinedCommonNormalRankAreaAssembly20260921

#print axioms VPSP.P2NSRSRefinedCommonNormalRankAreaAssembly20260921.exists_refined_actualSlice_zeroFibre_area_assembly_of_common_normalRank
