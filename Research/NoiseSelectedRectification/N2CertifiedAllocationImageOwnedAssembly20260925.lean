import Research.NoiseSelectedRectification.N1CertifiedRadiusAnchoredAllocation20260925
import Research.NoiseSelectedRectification.G1_2ZeroFibreAnchoredSliceReassembly20260923

/-!
# N2 certified allocation-image owned assembly

The certified allocation stores disjoint ambient ownership cells and an exact
slice-image equality for each cell.  This gives a literal physical image
partition without any compactness, canonical-source identification, or
chart-image assumption.
-/

namespace VPSP.N2CertifiedAllocationImageOwnedAssembly20260925

open Set MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2ActualTangentSliceArea
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925
open VPSP.G1_2ZeroFibreAnchoredSliceAllocation20260923
open VPSP.G1_2ZeroFibreAnchoredSliceReassembly20260923

noncomputable section

abbrev certifiedSliceImage
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι}
    {hclean : HasCleanStratumCompatibility data}
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean) (i : ℕ) :
    Set (NSRSAmbient d) :=
  actualZeroSlice data hclean (A.anchored.center i : NSRSAmbient d) ''
    A.anchored.tangentCell i

theorem measurableSet_certifiedSliceImage
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι}
    {hclean : HasCleanStratumCompatibility data}
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean) (i : ℕ) :
    MeasurableSet (certifiedSliceImage A i) := by
  rw [certifiedSliceImage, A.anchored.slice_image_eq i]
  have hzero : MeasurableSet data.zeroFibre := by
    rw [data.zeroFibre_eq_iUnion]
    exact MeasurableSet.iUnion (fun alpha => data.stratum_measurable alpha)
  exact (A.anchored.ambient_measurable i).inter hzero

theorem pairwiseDisjoint_certifiedSliceImage
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι}
    {hclean : HasCleanStratumCompatibility data}
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean) :
    Pairwise (Function.onFun Disjoint (certifiedSliceImage A)) := by
  intro i j hij
  change Disjoint
    (actualZeroSlice data hclean (A.anchored.center i : NSRSAmbient d) ''
      A.anchored.tangentCell i)
    (actualZeroSlice data hclean (A.anchored.center j : NSRSAmbient d) ''
      A.anchored.tangentCell j)
  rw [A.anchored.slice_image_eq i, A.anchored.slice_image_eq j]
  exact (A.anchored.ambient_pairwise_disjoint hij).mono
    inter_subset_left inter_subset_left

theorem certifiedSliceImage_subset_zeroFibre
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι}
    {hclean : HasCleanStratumCompatibility data}
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean) (i : ℕ) :
    certifiedSliceImage A i ⊆ data.zeroFibre := by
  rw [certifiedSliceImage, A.anchored.slice_image_eq i]
  exact inter_subset_right

theorem iUnion_certifiedSliceImage_eq_zeroFibre
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι}
    {hclean : HasCleanStratumCompatibility data}
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean) :
    (⋃ i, certifiedSliceImage A i) = data.zeroFibre := by
  exact iUnion_actualZeroSlice_image_eq_zeroFibre data hclean A.anchored

/-- Exact countable physical-image measure reassembly for any ambient measure.
The source is the literal image family, with the same allocation index and no
second disjointification. -/
theorem measure_zeroFibre_eq_tsum_certifiedSliceImage
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι}
    {hclean : HasCleanStratumCompatibility data}
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (μ : Measure (NSRSAmbient d)) :
    μ data.zeroFibre = ∑' i, μ (certifiedSliceImage A i) := by
  rw [← iUnion_certifiedSliceImage_eq_zeroFibre A]
  exact measure_iUnion (pairwiseDisjoint_certifiedSliceImage A)
    (fun i => measurableSet_certifiedSliceImage A i)

/-- Measure-valued form of the same physical owned-cover identity. -/
theorem restrict_zeroFibre_eq_sum_restrict_certifiedSliceImage
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι}
    {hclean : HasCleanStratumCompatibility data}
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (μ : Measure (NSRSAmbient d)) :
    μ.restrict data.zeroFibre =
      Measure.sum (fun i => μ.restrict (certifiedSliceImage A i)) := by
  calc
    μ.restrict data.zeroFibre = μ.restrict (⋃ i, certifiedSliceImage A i) := by
      rw [iUnion_certifiedSliceImage_eq_zeroFibre A]
    _ = Measure.sum (fun i => μ.restrict (certifiedSliceImage A i)) :=
      Measure.restrict_iUnion (pairwiseDisjoint_certifiedSliceImage A)
        (fun i => measurableSet_certifiedSliceImage A i)

/-- Finite-head version used by N2 tail arguments. -/
theorem measure_finset_biUnion_certifiedSliceImage_eq_sum
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι}
    {hclean : HasCleanStratumCompatibility data}
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (μ : Measure (NSRSAmbient d)) (head : Finset ℕ) :
    μ (⋃ i ∈ head, certifiedSliceImage A i) =
      ∑ i ∈ head, μ (certifiedSliceImage A i) := by
  apply measure_biUnion_finset
  · intro i hi j hj hij
    exact pairwiseDisjoint_certifiedSliceImage A hij
  · intro i hi
    exact measurableSet_certifiedSliceImage A i

end
end VPSP.N2CertifiedAllocationImageOwnedAssembly20260925

#print axioms VPSP.N2CertifiedAllocationImageOwnedAssembly20260925.pairwiseDisjoint_certifiedSliceImage
#print axioms VPSP.N2CertifiedAllocationImageOwnedAssembly20260925.measure_zeroFibre_eq_tsum_certifiedSliceImage
#print axioms VPSP.N2CertifiedAllocationImageOwnedAssembly20260925.restrict_zeroFibre_eq_sum_restrict_certifiedSliceImage
#print axioms VPSP.N2CertifiedAllocationImageOwnedAssembly20260925.measure_finset_biUnion_certifiedSliceImage_eq_sum
