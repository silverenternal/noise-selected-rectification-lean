import Research.NoiseSelectedRectification.N1PureDimensionalWeightedFiniteHead20260926

/-! # Two-observable finite-head bridge for the N1 finite-noise producer

This is a small but useful numerator-reassembly middleware atom.  A single
promoted allocation and one finite head control the *sum* of two bounded
nonnegative index observables, uniformly in the positive noise parameter.
The statement is deliberately still at the certified-cell level: it makes no
physical transport or posterior-limit assertion.
-/
namespace VPSP.N1PureDimensionalBoundedObservableBridge20260927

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
variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- One finite head controls two bounded observable weights at once.  This is
the exact finite-head interface needed before a scalar/BL numerator can be
split into finitely many cell contributions. -/
theorem exists_finset_uniform_two_observable_tail_lt
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (q : ℕ) (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ)
    (hdim : HasZeroFibreStratumDimensions data stratumDim)
    (hbudget : HasClosedGridIntrinsicGqBudget q data hclean.1 stratumDim)
    (weight₁ weight₂ : ℕ → ℝ≥0∞) (C η δ : ℝ≥0∞)
    (hweight : ∀ i, weight₁ i + weight₂ i ≤ C)
    (hC : C ≠ ∞) (hη : 0 < η) (hCη : C * η < δ) :
    ∃ (A : CertifiedRadiusAnchoredSliceAllocation data hclean) (owner : ℕ → ι)
      (hgeometry : HasEnergySafeStrengthenedFiniteNoiseCells data hclean A owner),
      HasExactOwnedPrincipalCells data hclean stratumDim A owner ∧
      ∃ head : Finset ℕ, ∀ {epsilon : ℝ}, 0 < epsilon →
        (∑' i : {i // i ∉ head},
          (weight₁ (i : ℕ) + weight₂ (i : ℕ)) *
            certifiedFiniteNoiseMass data hclean prior stratumDim A owner epsilon (i : ℕ)) < δ := by
  simpa only [add_mul] using
    (exists_finset_uniform_bounded_weighted_certifiedFiniteNoiseMass_tail_lt
      q hclean howner prior hne stratumDim hdim hbudget
      (fun i => weight₁ i + weight₂ i) C η δ hweight hC hη hCη)

end
end VPSP.N1PureDimensionalBoundedObservableBridge20260927

#print axioms VPSP.N1PureDimensionalBoundedObservableBridge20260927.exists_finset_uniform_two_observable_tail_lt
