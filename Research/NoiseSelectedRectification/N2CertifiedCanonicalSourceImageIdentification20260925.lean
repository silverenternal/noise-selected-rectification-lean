import Research.NoiseSelectedRectification.N2CertifiedPhysicalEnvelopeHead20260925
import Research.NoiseSelectedRectification.P2NSRSNearLevelPhysicalAllocation

/-!
# Conditional exact identification of a certified allocation image

The current APIs do not identify a certified allocation ambient cell with a
canonical source.  This file isolates the exact equality obtained if a caller
supplies that literal set identification.  It then transports the certified
slice/image equality to the canonical source's zero-fibre piece.
-/
namespace VPSP.N2CertifiedCanonicalSourceImageIdentification20260925

open Set MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility VPSP.P2NSRSStratumOwnership
open VPSP.P2ActualTangentSliceArea
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925

noncomputable section

/-- If one certified ambient cell is literally a canonical source, its exact
slice image is exactly that canonical source intersected with the zero fibre.
No a.e. weakening or second allocation is introduced. -/
theorem certifiedSliceImage_eq_canonicalSource_inter_zeroFibre_of_cell_eq
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι}
    {hclean : HasCleanStratumCompatibility data}
    {howner : HasLocalStratumOwnership data}
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean) (i : ℕ)
    (j : CanonicalSourceIndex data)
    (hcell : A.anchored.ambientCell i =
      canonicalSourceOfIndex data hclean howner j) :
    actualZeroSlice data hclean (A.anchored.center i : NSRSAmbient d) ''
        A.anchored.tangentCell i =
      canonicalSourceOfIndex data hclean howner j ∩ data.zeroFibre := by
  rw [A.anchored.slice_image_eq i, hcell]

/-- Under the same literal identification, measurability of the canonical
source gives measurability of the exact certified slice image. -/
theorem measurableSet_certifiedSliceImage_of_cell_eq_canonicalSource
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι}
    {hclean : HasCleanStratumCompatibility data}
    {howner : HasLocalStratumOwnership data}
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean) (i : ℕ)
    (j : CanonicalSourceIndex data)
    (hcell : A.anchored.ambientCell i =
      canonicalSourceOfIndex data hclean howner j) :
    MeasurableSet
      (actualZeroSlice data hclean (A.anchored.center i : NSRSAmbient d) ''
        A.anchored.tangentCell i) := by
  rw [certifiedSliceImage_eq_canonicalSource_inter_zeroFibre_of_cell_eq
    A i j hcell]
  exact (isOpen_canonicalSourceOfIndex data hclean howner j).measurableSet.inter
    (by
      rw [data.zeroFibre_eq_iUnion]
      exact MeasurableSet.iUnion (fun alpha => data.stratum_measurable alpha))

end
end VPSP.N2CertifiedCanonicalSourceImageIdentification20260925

#print axioms VPSP.N2CertifiedCanonicalSourceImageIdentification20260925.certifiedSliceImage_eq_canonicalSource_inter_zeroFibre_of_cell_eq
#print axioms VPSP.N2CertifiedCanonicalSourceImageIdentification20260925.measurableSet_certifiedSliceImage_of_cell_eq_canonicalSource
