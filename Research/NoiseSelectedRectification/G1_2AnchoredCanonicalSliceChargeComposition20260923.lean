import Research.NoiseSelectedRectification.G1_2ZeroFibreAnchoredCanonicalSliceBridge20260923
import Research.NoiseSelectedRectification.P2NSRSCanonicalSliceChargeAreaLowerBound20260921

/-!
# Charge composition for an explicitly bridged anchored zero slice

An `AnchoredCanonicalSliceBridge` supplies exactly the containment consumed by
the existing literal area-to-charge theorem.  The density floor, stratum
dimension, and Hausdorff-area identity remain independent quantitative facts.
-/
namespace VPSP.G1_2AnchoredCanonicalSliceChargeComposition20260923

open MeasureTheory Set
open scoped ENNReal
open VPSP.G1_2ZeroFibreAnchoredSliceAllocation20260923
open VPSP.G1_2ZeroFibreAnchoredCanonicalSliceBridge20260923
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface VPSP.P2NSRSCanonicalSliceCharge
open VPSP.P2NSRSCanonicalSliceChargeAreaLowerBound20260921
open VPSP.P2NSRSClosedGridTaylor VPSP.P2ActualTangentSliceArea

noncomputable section

/-- A locally measured anchored actual slice charges its assigned literal
canonical child whenever the live integrand has the stated floor on that same
slice. -/
theorem anchored_actualSliceArea_le_assigned_sliceCharge
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ)
    (A : ZeroFibreAnchoredSliceAllocation data hclean)
    (B : AnchoredCanonicalSliceBridge data hclean howner hnonescape hne A)
    (i n : ℕ) (c localArea : ℝ≥0∞)
    (hdensity : ∀ z ∈ actualZeroSlice data hclean (A.center i : NSRSAmbient d) ''
      A.tangentCell i, c ≤ ENNReal.ofReal
        (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z))
    (hdim : stratumDim (nearLevelCanonicalAllocationLabel data hclean howner
      hnonescape hne (B.canonicalIndex i)) = n)
    (harea : Measure.euclideanHausdorffMeasure n
      (actualZeroSlice data hclean (A.center i : NSRSAmbient d) '' A.tangentCell i) = localArea) :
    c * localArea ≤ sliceCharge q data hclean howner hnonescape hne stratumDim
      (B.canonicalIndex i) := by
  exact ennreal_mul_actualSliceArea_le_sliceCharge q data hclean howner hnonescape hne
    stratumDim (B.canonicalIndex i) n
    (actualZeroSlice data hclean (A.center i : NSRSAmbient d) '' A.tangentCell i)
    (actualZeroSlice_image_subset_canonicalSlice data hclean howner hnonescape hne A B i)
    c localArea hdensity hdim harea

end
end VPSP.G1_2AnchoredCanonicalSliceChargeComposition20260923

#print axioms VPSP.G1_2AnchoredCanonicalSliceChargeComposition20260923.anchored_actualSliceArea_le_assigned_sliceCharge
