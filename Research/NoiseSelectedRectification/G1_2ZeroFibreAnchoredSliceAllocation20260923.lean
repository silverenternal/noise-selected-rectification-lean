import Research.NoiseSelectedRectification.P2NSRSRefinedCommonNormalRankAreaAssembly20260921

/-!
# Zero-fibre anchored slice allocation

This file gives a named, consumable allocation object for the valid refined
G1-2 route.  Its ambient cells are Borel and disjoint, cover the literal zero
fibre, and each *zero-fibre restriction* is exactly the image of a measurable
actual-zero-slice tangent cell anchored at a selected fibre point.  It does
not identify these cells with the canonical near-level allocation, supply an
ambient normal-tube allocation, or provide a summable posterior weight.
-/

namespace VPSP.G1_2ZeroFibreAnchoredSliceAllocation20260923

open MeasureTheory Set
open scoped ENNReal BigOperators
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSPhysicalBaseIncidence VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2ActualTangentSliceArea VPSP.P2ActualInverseTangentJacobian
open VPSP.P2NSRSCountableTangentBallAreaReassembly20260921
open VPSP.P2NSRSRefinedCommonNormalRankAreaAssembly20260921

noncomputable section

/-- A disjoint ambient allocation anchored on the literal zero fibre, with an
exact measurable local actual-slice realization of every owned base cell. -/
structure ZeroFibreAnchoredSliceAllocation
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) where
  center : ℕ → data.zeroFibre
  ambientCell : ℕ → Set (NSRSAmbient d)
  tangentCell : (i : ℕ) →
    Set ((fderiv ℝ (derivativeRangeResidual data.forward (center i : NSRSAmbient d))
      (center i : NSRSAmbient d)).toLinearMap.ker)
  ambient_measurable : ∀ i, MeasurableSet (ambientCell i)
  ambient_pairwise_disjoint : Pairwise (Function.onFun Disjoint ambientCell)
  zeroFibre_covered : data.zeroFibre ⊆ ⋃ i, ambientCell i
  tangent_measurable : ∀ i, MeasurableSet (tangentCell i)
  slice_image_eq : ∀ i, actualZeroSlice data hclean (center i : NSRSAmbient d) '' tangentCell i =
    ambientCell i ∩ data.zeroFibre

/-- The physical base of each anchored cell is exactly its certified slice
image.  This is a literal zero-fibre statement and does not turn the ambient
cell itself into a slice image. -/
theorem canonicalOwnedPhysicalBase_eq_slice_image
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (A : ZeroFibreAnchoredSliceAllocation data hclean) (i : ℕ) :
    canonicalOwnedPhysicalBase data (A.ambientCell i) =
      actualZeroSlice data hclean (A.center i : NSRSAmbient d) '' A.tangentCell i := by
  simpa [canonicalOwnedPhysicalBase, NSRSFibreSkeleton.zeroFibre,
    NSRSFibreSkeleton.residual, sub_eq_zero] using (A.slice_image_eq i).symm

/-- The existing refined ambient-ball construction provides the named anchored
allocation under a fibre-wide common normal rank. -/
theorem exists_zeroFibreAnchoredSliceAllocation_of_common_normalRank
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hne : data.zeroFibre.Nonempty) (q : ℕ)
    (hrank : ∀ z : data.zeroFibre, data.normalRank (z : NSRSAmbient d) = q) :
    ∃ A : ZeroFibreAnchoredSliceAllocation data hclean,
      ∃ n : ℕ,
      Measure.euclideanHausdorffMeasure n data.zeroFibre = ∑' i,
        ∫⁻ t in A.tangentCell i, ENNReal.ofReal
          (normalGramFactor (actualTangentMap data hclean (A.center i : NSRSAmbient d)
            ((euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) (A.center i : NSRSAmbient d)
              (A.center i : NSRSAmbient d)).fst, t))) ∂
          (Measure.euclideanHausdorffMeasure n) := by
  obtain ⟨n, commonWindow, hopen, hmem, centers, hmeas, hdisj, hcover,
    cell, hcell, himage, harea⟩ :=
    exists_refined_actualSlice_zeroFibre_area_assembly_of_common_normalRank
      data hclean howner hne q hrank
  let U : ℕ → Set (NSRSAmbient d) := fun i =>
    VPSP.G1_2RefinedSourceWindowCover20260921.refinedSourceWindowNeighborhood
      data hclean howner commonWindow (centers i)
  let A : ZeroFibreAnchoredSliceAllocation data hclean :=
    { center := centers
      ambientCell := disjointifyCover U
      tangentCell := cell
      ambient_measurable := by simpa only [U] using hmeas
      ambient_pairwise_disjoint := by simpa only [U] using hdisj
      zeroFibre_covered := by simpa only [U] using hcover
      tangent_measurable := hcell
      slice_image_eq := by simpa only [U] using himage }
  refine ⟨A, n, ?_⟩
  simpa [A, U] using harea

end
end VPSP.G1_2ZeroFibreAnchoredSliceAllocation20260923

#print axioms VPSP.G1_2ZeroFibreAnchoredSliceAllocation20260923.canonicalOwnedPhysicalBase_eq_slice_image
#print axioms VPSP.G1_2ZeroFibreAnchoredSliceAllocation20260923.exists_zeroFibreAnchoredSliceAllocation_of_common_normalRank
