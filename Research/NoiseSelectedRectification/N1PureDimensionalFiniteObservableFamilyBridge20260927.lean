import Research.NoiseSelectedRectification.N1PureDimensionalWeightedFiniteHead20260926

/-! # Finite-family bounded-observable finite-head bridge

This is the finite-family form of the pure-dimensional finite-head consumer.
The family is aggregated before invoking the existing weighted tail theorem;
thus one allocation and one head work simultaneously for every observable in a
finite family.  The statement remains at the certified-cell level and makes no
physical transport or posterior assertion.
-/

namespace VPSP.N1PureDimensionalFiniteObservableFamilyBridge20260927

open MeasureTheory Set
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.N1JointEnergySafeCertifiedAllocation20260925
open VPSP.N1CertifiedAllocationFiniteNoiseGeometry20260925
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925
open VPSP.N1CertifiedAllocationExactPrincipalProducer20260925
open VPSP.N1PureDimensionalAllocationClosure20260925
open VPSP.P2NSRSIntrinsicGqBudget
open VPSP.N1PureDimensionalWeightedFiniteHead20260926

noncomputable section
variable {d m : ℕ} {ι κ : Type*} [Countable ι] [Fintype κ]

/-- A finite family of bounded nonnegative index observables shares one
certified allocation and one epsilon-uniform finite head.  The aggregate
weight is the finite sum over the family, so the conclusion is exactly the
common tail bound needed for finite numerator reassembly. -/
theorem exists_finset_uniform_finite_observable_family_tail_lt
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (q : ℕ) (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ)
    (hdim : HasZeroFibreStratumDimensions data stratumDim)
    (hbudget : HasClosedGridIntrinsicGqBudget q data hclean.1 stratumDim)
    (weight : κ → ℕ → ℝ≥0∞) (C η δ : ℝ≥0∞)
    (hweight : ∀ i, (∑ k : κ, weight k i) ≤ C)
    (hC : C ≠ ∞) (hη : 0 < η) (hCη : C * η < δ) :
    ∃ (A : CertifiedRadiusAnchoredSliceAllocation data hclean) (owner : ℕ → ι)
      (hgeometry : HasEnergySafeStrengthenedFiniteNoiseCells data hclean A owner),
      HasExactOwnedPrincipalCells data hclean stratumDim A owner ∧
      ∃ head : Finset ℕ, ∀ {epsilon : ℝ}, 0 < epsilon →
        (∑' i : {i // i ∉ head},
          (∑ k : κ, weight k (i : ℕ)) *
            certifiedFiniteNoiseMass data hclean prior stratumDim A owner epsilon (i : ℕ)) < δ := by
  let aggregate : ℕ → ℝ≥0∞ := fun i => ∑ k : κ, weight k i
  have haggregate : ∀ i, aggregate i ≤ C := by
    intro i
    exact hweight i
  obtain ⟨A, owner, hgeometry, hexact, head, htail⟩ :=
    exists_finset_uniform_bounded_weighted_certifiedFiniteNoiseMass_tail_lt
      q hclean howner prior hne stratumDim hdim hbudget aggregate C η δ
      haggregate hC hη hCη
  refine ⟨A, owner, hgeometry, hexact, head, ?_⟩
  intro epsilon hepsilon
  simpa only [aggregate] using htail hepsilon

end
end VPSP.N1PureDimensionalFiniteObservableFamilyBridge20260927

#print axioms VPSP.N1PureDimensionalFiniteObservableFamilyBridge20260927.exists_finset_uniform_finite_observable_family_tail_lt
