import Research.NoiseSelectedRectification.N1CertifiedRadiusAnchoredAllocation20260925
import Research.NoiseSelectedRectification.P2N1FixedSliceCompactBorelAtom

/-!
# Conditional compact physical envelopes for a certified allocation

The certified allocation retains tangent-ball containment but not continuity
of the slice map.  This file proves the strongest compact-head statement
available from those fields: if a caller supplies continuity on each retained
closed tangent ball, the finite union of full ball images is compact and
contains the allocated physical head.  The allocated image itself remains only
measurable in general.
-/
namespace VPSP.N2CertifiedPhysicalEnvelopeHead20260925

open Set MeasureTheory Metric
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2ActualTangentSliceArea VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925
open VPSP.P2N1FixedSliceCompactBorelAtom

noncomputable section
set_option maxHeartbeats 800000

/-- Full closed-ball physical envelopes attached to a finite certified head
are compact and measurable under explicit local slice continuity. -/
theorem isCompact_certifiedPhysicalEnvelopeHead
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι}
    {hclean : HasCleanStratumCompatibility data}
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (head : Finset ℕ)
    (hcontinuous : ∀ i, ContinuousOn
      (actualZeroSlice data hclean (A.anchored.center i : NSRSAmbient d))
      (closedBall
        (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) (A.anchored.center i : NSRSAmbient d)
          (A.anchored.center i : NSRSAmbient d)).snd (A.radius i))) :
    IsCompact (⋃ i ∈ head,
      actualZeroSlice data hclean (A.anchored.center i : NSRSAmbient d) ''
        closedBall
          (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) (A.anchored.center i : NSRSAmbient d)
            (A.anchored.center i : NSRSAmbient d)).snd (A.radius i)) := by
  apply head.isCompact_biUnion
  intro i hi
  exact (isCompact_closedBall _ (A.radius i)).image_of_continuousOn
    (hcontinuous i)

/-- The actual physical image of each allocated tangent cell lies in its
compact full-ball envelope, hence the finite allocated physical head lies in
the compact envelope head. -/
theorem certifiedPhysicalHead_subset_compactEnvelopeHead
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι}
    {hclean : HasCleanStratumCompatibility data}
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (head : Finset ℕ) :
    (⋃ i ∈ head,
      actualZeroSlice data hclean (A.anchored.center i : NSRSAmbient d) ''
        A.anchored.tangentCell i) ⊆
    ⋃ i ∈ head,
      actualZeroSlice data hclean (A.anchored.center i : NSRSAmbient d) ''
        closedBall
          (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) (A.anchored.center i : NSRSAmbient d)
            (A.anchored.center i : NSRSAmbient d)).snd (A.radius i) := by
  intro z hz
  rcases Set.mem_iUnion.1 hz with ⟨i, hzi⟩
  rcases Set.mem_iUnion.1 hzi with ⟨hi, hzi⟩
  rcases hzi with ⟨t, ht, hzt⟩
  refine Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨hi, ?_⟩⟩
  exact ⟨t, A.tangent_subset i ht, hzt⟩

end
end VPSP.N2CertifiedPhysicalEnvelopeHead20260925

#print axioms VPSP.N2CertifiedPhysicalEnvelopeHead20260925.isCompact_certifiedPhysicalEnvelopeHead
#print axioms VPSP.N2CertifiedPhysicalEnvelopeHead20260925.certifiedPhysicalHead_subset_compactEnvelopeHead
