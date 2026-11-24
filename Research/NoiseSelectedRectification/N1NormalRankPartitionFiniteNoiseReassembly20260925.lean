import Research.NoiseSelectedRectification.N1CertifiedAllocationExactPrincipalProducer20260925
import Research.NoiseSelectedRectification.P2NSRSNormalRankBorelPartition20260921

/-!
# Normal-rank partition middleware for finite-noise reassembly

The certified allocation already covers the whole zero fibre with pairwise
disjoint ambient cells, so a second rankwise cover would risk counting cells
twice.  This file instead partitions the *existing cell index* by the normal
rank of its certified centre.

There are only finitely many possible ranks.  Consequently rank-dependent
local comparison constants can be replaced by their finite sum, after which
the existing same-allocation global consumer applies literally.  The double
`tsum` identity below also records that rank grouping neither drops nor
duplicates a cell.
-/

namespace VPSP.N1NormalRankPartitionFiniteNoiseReassembly20260925

open MeasureTheory Set
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSIntrinsicGqBudget
open VPSP.P2NSRSNormalRankBorelPartition20260921
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925
open VPSP.N1CertifiedAllocationFiniteNoiseReassembly20260925
open VPSP.N1CertifiedAllocationExactPrincipalProducer20260925

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- Restrict an existing allocation-indexed mass to cells whose certified
centre has exact normal rank `r`. -/
def rankRestrictedCellMass
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (mass : ℕ → ℝ≥0∞) (r i : ℕ) : ℝ≥0∞ :=
  if data.normalRank (A.anchored.center i : NSRSAmbient d) = r then mass i else 0

/-- The exact extra geometric interface needed to identify centre-rank index
grouping with the existing Borel partition of the *points* of the zero fibre.
It is deliberately separate from the purely index-theoretic reassembly. -/
def HasNormalRankPureCells
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean) : Prop :=
  ∀ i z, z ∈ A.anchored.ambientCell i ∩ data.zeroFibre →
    data.normalRank z = data.normalRank (A.anchored.center i : NSRSAmbient d)

/-- With the explicit rank-purity interface, the literal allocated
zero-fibre cell is unchanged by intersecting it with its centre's Borel rank
piece. -/
theorem ambientCell_inter_rankPiece_eq
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (hpure : HasNormalRankPureCells data hclean A) (i : ℕ) :
    A.anchored.ambientCell i ∩ data.zeroFibre ∩
        zeroFibreNormalRankPiece data
          (data.normalRank (A.anchored.center i : NSRSAmbient d)) =
      A.anchored.ambientCell i ∩ data.zeroFibre := by
  apply Set.Subset.antisymm inter_subset_left
  intro z hz
  exact ⟨hz, hz.2, hpure i z hz⟩

/-- Exact ownership together with the global stratum-dimension compatibility
already used to construct the allocation proves the missing rank purity.
This recovers the pointwise Borel-rank interface without adding another
cover. -/
theorem hasNormalRankPureCells_of_exactOwned
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (owner : ℕ → ι)
    (hdim : HasZeroFibreStratumDimensions data stratumDim)
    (hexact : HasExactOwnedPrincipalCells data hclean stratumDim A owner) :
    HasNormalRankPureCells data hclean A := by
  intro i z hz
  let x : NSRSAmbient d := A.anchored.center i
  have hker : Module.finrank ℝ
        (fderiv ℝ (derivativeRangeResidual data.forward z) z).toLinearMap.ker =
      Module.finrank ℝ
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker := by
    calc
      Module.finrank ℝ
          (fderiv ℝ (derivativeRangeResidual data.forward z) z).toLinearMap.ker =
          stratumDim (owner i) := (hdim (owner i) z (hexact.cell_owned i hz)).symm
      _ = Module.finrank ℝ
          (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker :=
        hexact.dimension_eq i
  have hC1 : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  rw [ker_fderiv_derivativeRangeResidual_eq data.forward hC1 z,
    ker_fderiv_derivativeRangeResidual_eq data.forward hC1 x] at hker
  have hzsum :=
    (fderiv ℝ data.forward z).toLinearMap.finrank_range_add_finrank_ker
  have hxsum :=
    (fderiv ℝ data.forward x).toLinearMap.finrank_range_add_finrank_ker
  unfold NSRSFibreSkeleton.normalRank
  dsimp only [x] at hker hxsum ⊢
  omega

/-- Regrouping the one certified allocation by centre rank counts every cell
exactly once.  This is an index identity, so it does not assert a new
rank-stratified geometric cover. -/
theorem tsum_rankRestrictedCellMass_eq
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (mass : ℕ → ℝ≥0∞) :
    (∑' r, ∑' i, rankRestrictedCellMass data hclean A mass r i) = ∑' i, mass i := by
  rw [ENNReal.tsum_comm]
  congr 1
  funext i
  rw [tsum_eq_single (data.normalRank (A.anchored.center i : NSRSAmbient d))]
  · simp [rankRestrictedCellMass]
  · intro r hr
    simp only [rankRestrictedCellMass]
    rw [if_neg]
    exact fun h => hr h.symm

/-- The rank of every centre is bounded by the target dimension. -/
theorem centre_normalRank_le_targetDim
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean) (i : ℕ) :
    data.normalRank (A.anchored.center i : NSRSAmbient d) ≤ m := by
  unfold NSRSFibreSkeleton.normalRank
  calc
    Module.finrank ℝ
        (fderiv ℝ data.forward (A.anchored.center i : NSRSAmbient d)).toLinearMap.range ≤
        Module.finrank ℝ (NSRSAmbient m) := Submodule.finrank_le _
    _ = m := by simp [NSRSAmbient]

/-- A rank-dependent local finite-noise estimate implies the literal
same-allocation estimate with the finite sum of all possible rank factors.
No uniform bound over a countable family is assumed. -/
theorem hasSameAllocationFiniteNoiseCellBound_of_rankFactors
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (owner : ℕ → ι) (finiteNoiseMass : ℕ → ℝ≥0∞)
    (rankFactor : ℕ → ℝ≥0∞)
    (hrank : ∀ i, finiteNoiseMass i ≤
      rankFactor (data.normalRank (A.anchored.center i : NSRSAmbient d)) *
        allocatedPrincipalCharge data hclean stratumDim A owner i) :
    HasSameAllocationFiniteNoiseCellBound data hclean stratumDim A owner
      finiteNoiseMass (∑ r ∈ Finset.range (m + 1), rankFactor r) := by
  intro i
  refine (hrank i).trans ?_
  gcongr
  apply Finset.single_le_sum (fun _ _ => bot_le)
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le
    (centre_normalRank_le_targetDim data hclean A i))

/-- Rankwise local factors, exact same-cell principal charging, and the one
certified allocation give a global bound without repeating ranks or strata. -/
theorem tsum_finiteNoiseMass_le_globalBudget_of_rankFactors
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (owner : ℕ → ι) (finiteNoiseMass : ℕ → ℝ≥0∞)
    (rankFactor : ℕ → ℝ≥0∞)
    (hrank : ∀ i, finiteNoiseMass i ≤
      rankFactor (data.normalRank (A.anchored.center i : NSRSAmbient d)) *
        allocatedPrincipalCharge data hclean stratumDim A owner i)
    (hcell : ∀ i, allocatedPrincipalCharge data hclean stratumDim A owner i ≤
      allocatedGqCharge q data hclean stratumDim A i) :
    (∑' i, finiteNoiseMass i) ≤
      (∑ r ∈ Finset.range (m + 1), rankFactor r) *
        ∑' alpha, closedGridIntrinsicGqStratumMass q data hclean.1 stratumDim alpha := by
  exact tsum_finiteNoiseMass_le_globalBudget q data hclean stratumDim A owner
    finiteNoiseMass _
    (hasSameAllocationFiniteNoiseCellBound_of_rankFactors
      data hclean stratumDim A owner finiteNoiseMass rankFactor hrank)
    hcell

/-- Finiteness only has to be checked for the finitely many realizable rank
factors. -/
theorem tsum_finiteNoiseMass_ne_top_of_rankFactors
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (owner : ℕ → ι) (finiteNoiseMass : ℕ → ℝ≥0∞)
    (rankFactor : ℕ → ℝ≥0∞)
    (hrankFactor : ∀ r ≤ m, rankFactor r ≠ ∞)
    (hbudget : HasClosedGridIntrinsicGqBudget q data hclean.1 stratumDim)
    (hrank : ∀ i, finiteNoiseMass i ≤
      rankFactor (data.normalRank (A.anchored.center i : NSRSAmbient d)) *
        allocatedPrincipalCharge data hclean stratumDim A owner i)
    (hcell : ∀ i, allocatedPrincipalCharge data hclean stratumDim A owner i ≤
      allocatedGqCharge q data hclean stratumDim A i) :
    (∑' i, finiteNoiseMass i) ≠ ∞ := by
  apply ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ((ENNReal.sum_ne_top).2 ?_) hbudget)
    (tsum_finiteNoiseMass_le_globalBudget_of_rankFactors
      q data hclean stratumDim A owner finiteNoiseMass rankFactor hrank hcell)
  intro r hr
  exact hrankFactor r (Nat.le_of_lt_succ (Finset.mem_range.mp hr))

end
end VPSP.N1NormalRankPartitionFiniteNoiseReassembly20260925

#print axioms VPSP.N1NormalRankPartitionFiniteNoiseReassembly20260925.tsum_rankRestrictedCellMass_eq
#print axioms VPSP.N1NormalRankPartitionFiniteNoiseReassembly20260925.ambientCell_inter_rankPiece_eq
#print axioms VPSP.N1NormalRankPartitionFiniteNoiseReassembly20260925.hasNormalRankPureCells_of_exactOwned
#print axioms VPSP.N1NormalRankPartitionFiniteNoiseReassembly20260925.centre_normalRank_le_targetDim
#print axioms VPSP.N1NormalRankPartitionFiniteNoiseReassembly20260925.hasSameAllocationFiniteNoiseCellBound_of_rankFactors
#print axioms VPSP.N1NormalRankPartitionFiniteNoiseReassembly20260925.tsum_finiteNoiseMass_le_globalBudget_of_rankFactors
#print axioms VPSP.N1NormalRankPartitionFiniteNoiseReassembly20260925.tsum_finiteNoiseMass_ne_top_of_rankFactors
