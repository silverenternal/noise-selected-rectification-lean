import Research.NoiseSelectedRectification.N1PureDimensionalFiniteHeadTail20260925

/-!
# Bounded weighted finite-head tails for the pure-dimensional producer

This is a countable ENNReal envelope atom.  A single allocation supplied by the
pure-dimensional route supports every bounded nonnegative index weight.  The
statement is only a tail estimate for certified cell masses; it does not add
physical transport, coarea, or a posterior limit.
-/
namespace VPSP.N1PureDimensionalWeightedFiniteHead20260926

open MeasureTheory Set
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.N1JointEnergySafeCertifiedAllocation20260925
open VPSP.N1CertifiedAllocationFiniteNoiseGeometry20260925
open VPSP.P2NSRSIntrinsicGqBudget
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925
open VPSP.N1CertifiedAllocationExactPrincipalProducer20260925
open VPSP.N1PureDimensionalAllocationClosure20260925
open VPSP.N1PureDimensionalFiniteHeadTail20260925

noncomputable section
variable {d m : ℕ} {ι : Type*} [Countable ι]

theorem exists_finset_uniform_bounded_weighted_certifiedFiniteNoiseMass_tail_lt
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (q : ℕ) (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ)
    (hdim : HasZeroFibreStratumDimensions data stratumDim)
    (hbudget : HasClosedGridIntrinsicGqBudget q data hclean.1 stratumDim)
    (weight : ℕ → ℝ≥0∞) (C η δ : ℝ≥0∞)
    (hweight : ∀ i, weight i ≤ C) (hC : C ≠ ∞)
    (hη : 0 < η) (hCη : C * η < δ) :
    ∃ (A : CertifiedRadiusAnchoredSliceAllocation data hclean) (owner : ℕ → ι)
      (hgeometry : HasEnergySafeStrengthenedFiniteNoiseCells data hclean A owner),
      HasExactOwnedPrincipalCells data hclean stratumDim A owner ∧
      ∃ head : Finset ℕ, ∀ {epsilon : ℝ}, 0 < epsilon →
        (∑' i : {i // i ∉ head}, weight (i : ℕ) *
          certifiedFiniteNoiseMass data hclean prior stratumDim A owner epsilon (i : ℕ)) < δ := by
  obtain ⟨A, owner, hgeometry, hexact, head, htail⟩ :=
    exists_finset_uniform_certifiedFiniteNoiseMass_tail_lt
      q hclean howner prior hne stratumDim hdim hbudget η hη
  refine ⟨A, owner, hgeometry, hexact, head, ?_⟩
  intro epsilon hepsilon
  calc
    (∑' i : {i // i ∉ head}, weight (i : ℕ) *
        certifiedFiniteNoiseMass data hclean prior stratumDim A owner epsilon (i : ℕ)) ≤
      ∑' i : {i // i ∉ head}, C *
        certifiedFiniteNoiseMass data hclean prior stratumDim A owner epsilon (i : ℕ) :=
      ENNReal.tsum_le_tsum (fun i => mul_le_mul_right' (hweight (i : ℕ)) _)
    _ = C * (∑' i : {i // i ∉ head},
        certifiedFiniteNoiseMass data hclean prior stratumDim A owner epsilon (i : ℕ)) :=
      ENNReal.tsum_mul_left
    _ ≤ C * η := by
      simpa [mul_comm] using mul_le_mul_left (le_of_lt (htail hepsilon)) C
    _ < δ := hCη

end
end VPSP.N1PureDimensionalWeightedFiniteHead20260926

#print axioms VPSP.N1PureDimensionalWeightedFiniteHead20260926.exists_finset_uniform_bounded_weighted_certifiedFiniteNoiseMass_tail_lt
