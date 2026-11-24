import Research.NoiseSelectedRectification.N1PureDimensionalFiniteHeadTail20260925
import Research.NoiseSelectedRectification.N2CertifiedPhysicalEnvelopeHead20260925

/-!
# Uniform finite tail with a compact physical envelope

This is a bookkeeping bridge only.  The pure-dimensional uniform finite-head
bound is combined with the conditional compact-envelope theorem for the same
returned allocation.  Continuity of each returned slice on its certified ball
is kept as an explicit caller premise.
-/
namespace VPSP.N2UniformTailCompactEnvelope20260925

open MeasureTheory Set Metric
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSIntrinsicGqBudget VPSP.P2ActualTangentSliceArea VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925 VPSP.N1JointEnergySafeCertifiedAllocation20260925
open VPSP.N1CertifiedAllocationFiniteNoiseGeometry20260925
open VPSP.N1CertifiedAllocationExactPrincipalProducer20260925
open VPSP.N1PureDimensionalFiniteHeadTail20260925
open VPSP.N2CertifiedPhysicalEnvelopeHead20260925

noncomputable section

/-- One finite head simultaneously has the uniform certified finite-noise tail
bound and a compact physical envelope, provided the returned allocation's
slice maps are continuous on their certified balls. -/
theorem exists_uniform_certifiedFiniteNoise_tail_and_compactEnvelope
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (q : ℕ) (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ)
    (hdim : HasZeroFibreStratumDimensions data stratumDim)
    (hbudget : HasClosedGridIntrinsicGqBudget q data hclean.1 stratumDim)
    (eta : ℝ≥0∞) (heta : 0 < eta)
    (hcontinuous : ∀ (A : CertifiedRadiusAnchoredSliceAllocation data hclean), ∀ i,
      ContinuousOn (actualZeroSlice data hclean (A.anchored.center i : NSRSAmbient d))
        (closedBall
          (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) (A.anchored.center i : NSRSAmbient d)
            (A.anchored.center i : NSRSAmbient d)).snd (A.radius i))) :
    ∃ (A : CertifiedRadiusAnchoredSliceAllocation data hclean) (owner : ℕ → ι)
      (hgeometry : HasEnergySafeStrengthenedFiniteNoiseCells data hclean A owner),
      HasExactOwnedPrincipalCells data hclean stratumDim A owner ∧
      ∃ head : Finset ℕ,
        (∑' i : {i // i ∉ head},
          certifiedFiniteNoiseMass data hclean prior stratumDim A owner (1 : ℝ) i) < eta ∧
        IsCompact (⋃ i ∈ head,
          actualZeroSlice data hclean (A.anchored.center i : NSRSAmbient d) ''
            closedBall
              (euclideanRankSelectedProductCoordinate data.forward
                (hclean.1.of_le (by norm_num)) (A.anchored.center i : NSRSAmbient d)
                (A.anchored.center i : NSRSAmbient d)).snd (A.radius i)) ∧
        (⋃ i ∈ head,
          actualZeroSlice data hclean (A.anchored.center i : NSRSAmbient d) ''
            A.anchored.tangentCell i) ⊆
        ⋃ i ∈ head,
          actualZeroSlice data hclean (A.anchored.center i : NSRSAmbient d) ''
            closedBall
              (euclideanRankSelectedProductCoordinate data.forward
                (hclean.1.of_le (by norm_num)) (A.anchored.center i : NSRSAmbient d)
                (A.anchored.center i : NSRSAmbient d)).snd (A.radius i) := by
  obtain ⟨A, owner, hgeometry, hexact, head, htail⟩ :=
    exists_finset_uniform_certifiedFiniteNoiseMass_tail_lt
      q hclean howner prior hne stratumDim hdim hbudget eta heta
  refine ⟨A, owner, hgeometry, hexact, head, htail (by norm_num), ?_, ?_⟩
  · exact isCompact_certifiedPhysicalEnvelopeHead A head (hcontinuous A)
  · exact certifiedPhysicalHead_subset_compactEnvelopeHead A head

end
end VPSP.N2UniformTailCompactEnvelope20260925

#print axioms VPSP.N2UniformTailCompactEnvelope20260925.exists_uniform_certifiedFiniteNoise_tail_and_compactEnvelope
