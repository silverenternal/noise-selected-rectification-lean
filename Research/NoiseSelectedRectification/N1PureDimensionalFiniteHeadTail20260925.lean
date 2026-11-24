import Research.NoiseSelectedRectification.N1PureDimensionalAllocationClosure20260925

/-!
# Finite head/tail extraction for the pure-dimensional finite-noise route

This file records the first genuine `N`-then-noise consequence of the
pure-dimensional allocation consumer.  Once the one `G_q` budget is finite,
the same certified allocation admits a finite cell head whose *countable cell
complement* has arbitrarily small finite-noise mass.  The result is only a
sequence-level tail statement; it does not identify the head with a compact
physical region or claim a small-noise limit on every cell.
-/
namespace VPSP.N1PureDimensionalFiniteHeadTail20260925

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
open VPSP.N1NormalRankPartitionFiniteNoiseReassembly20260925
open VPSP.N1CertifiedAllocationFiniteNoiseReassembly20260925

noncomputable section
variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- A finite pure-dimensional `G_q` budget gives a finite cell head for the
same certified allocation.  The tail is the literal `ENNReal` tsum over cell
indices outside the selected finite head. -/
theorem exists_finset_certifiedFiniteNoiseMass_tail_lt
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (q : ℕ) (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ)
    (hdim : HasZeroFibreStratumDimensions data stratumDim)
    (hbudget : HasClosedGridIntrinsicGqBudget q data hclean.1 stratumDim)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (eta : ℝ≥0∞) (heta : 0 < eta) :
    ∃ (A : CertifiedRadiusAnchoredSliceAllocation data hclean) (owner : ℕ → ι)
      (hgeometry : HasEnergySafeStrengthenedFiniteNoiseCells data hclean A owner),
      HasExactOwnedPrincipalCells data hclean stratumDim A owner ∧
      ∃ head : Finset ℕ,
        (∑' i : {i // i ∉ head},
          certifiedFiniteNoiseMass data hclean prior stratumDim A owner epsilon i) < eta := by
  obtain ⟨A, owner, hgeometry, hexact, htotal⟩ :=
    exists_jointAllocation_pureDimensionalGlobalBudget
      q hclean howner prior hne stratumDim hdim hepsilon
  have hfactor : (∑ r ∈ Finset.range (m + 1), pureDimensionalRankFactor prior r) ≠ ∞ := by
    rw [ENNReal.sum_ne_top]
    intro r hr
    exact pureDimensionalRankFactor_ne_top prior r
  have hGq : (∑' alpha,
      closedGridIntrinsicGqStratumMass q data hclean.1 stratumDim alpha) ≠ ∞ :=
    hbudget
  have htotal_ne_top :
      (∑' i, certifiedFiniteNoiseMass data hclean prior stratumDim A owner epsilon i) ≠ ∞ := by
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hfactor hGq) htotal
  have htendsto := ENNReal.tendsto_tsum_compl_atTop_zero htotal_ne_top
  obtain ⟨head, hhead⟩ :=
    (htendsto.eventually (gt_mem_nhds heta)).exists
  refine ⟨A, owner, hgeometry, hexact, head, ?_⟩
  exact hhead

/-- The finite head can be chosen *before* the noise parameter: the
rank-factor majorant is independent of `epsilon` and dominates every positive
noise cell mass on the same allocation.  This is the uniform finite-head
interface needed for a subsequent N-then-noise dominated-convergence step. -/
theorem exists_finset_uniform_certifiedFiniteNoiseMass_tail_lt
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (q : ℕ) (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ)
    (hdim : HasZeroFibreStratumDimensions data stratumDim)
    (hbudget : HasClosedGridIntrinsicGqBudget q data hclean.1 stratumDim)
    (eta : ℝ≥0∞) (heta : 0 < eta) :
    ∃ (A : CertifiedRadiusAnchoredSliceAllocation data hclean) (owner : ℕ → ι)
      (hgeometry : HasEnergySafeStrengthenedFiniteNoiseCells data hclean A owner),
      HasExactOwnedPrincipalCells data hclean stratumDim A owner ∧
      ∃ head : Finset ℕ, ∀ {epsilon : ℝ}, 0 < epsilon →
        (∑' i : {i // i ∉ head},
          certifiedFiniteNoiseMass data hclean prior stratumDim A owner epsilon i) < eta := by
  obtain ⟨A, owner, hgeometry, hexact, _htotal⟩ :=
    exists_jointAllocation_pureDimensionalGlobalBudget
      q hclean howner prior hne stratumDim hdim (by norm_num : (0 : ℝ) < 1)
  let majorant : ℕ → ℝ≥0∞ := fun i =>
    pureDimensionalRankFactor prior (data.normalRank (A.anchored.center i : NSRSAmbient d)) *
      allocatedPrincipalCharge data hclean stratumDim A owner i
  have hfactor : (∑ r ∈ Finset.range (m + 1), pureDimensionalRankFactor prior r) ≠ ∞ := by
    rw [ENNReal.sum_ne_top]
    intro r hr
    exact pureDimensionalRankFactor_ne_top prior r
  have hmaj : (∑' i, majorant i) ≠ ∞ := by
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hfactor hbudget)
    exact tsum_finiteNoiseMass_le_globalBudget_of_rankFactors
      q data hclean stratumDim A owner majorant (pureDimensionalRankFactor prior)
      (fun i => le_rfl)
      (fun i => allocatedPrincipalCharge_le_allocatedGqCharge
        q data hclean stratumDim A owner hexact i)
  have htendsto := ENNReal.tendsto_tsum_compl_atTop_zero hmaj
  obtain ⟨head, hhead⟩ := (htendsto.eventually (gt_mem_nhds heta)).exists
  refine ⟨A, owner, hgeometry, hexact, head, ?_⟩
  intro epsilon hepsilon
  apply lt_of_le_of_lt
  · apply ENNReal.tsum_le_tsum
    intro i
    exact certifiedFiniteNoiseMass_le_pureDimensionalRankFactor
      hclean prior stratumDim hdim A owner hexact hgeometry hepsilon i
  · exact hhead

end
end VPSP.N1PureDimensionalFiniteHeadTail20260925

#print axioms VPSP.N1PureDimensionalFiniteHeadTail20260925.exists_finset_certifiedFiniteNoiseMass_tail_lt
