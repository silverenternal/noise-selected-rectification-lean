import Research.NoiseSelectedRectification.N1CertifiedRadiusAnchoredAllocation20260925
import Research.NoiseSelectedRectification.N1GenericActualZeroSliceGqCharge20260925
import Research.NoiseSelectedRectification.P2NSRSIntrinsicGqBudgetMass

/-!
# Same-allocation finite-noise reassembly

This file is the countable measure-theoretic consumer for the second-stage
`N1/G2` finite-noise argument.  It uses the literal ambient cells and tangent
cells of `CertifiedRadiusAnchoredSliceAllocation`; no second chart cover or
auxiliary summable envelope is introduced.

The local analytic producer still has to show that its integrated
finite-noise mass is bounded on each of these exact tangent cells.  Once that
is available with one uniform factor, the theorems below charge every cell to
the restriction of the single intrinsic `G_q` measure, sum the disjoint cells,
and obtain a finite global majorant.
-/

namespace VPSP.N1CertifiedAllocationFiniteNoiseReassembly20260925

open MeasureTheory Set
open scoped ENNReal BigOperators
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSIntrinsicGqBudget
open VPSP.P2ActualInverseTangentJacobian VPSP.P2ActualTangentSliceArea
open VPSP.G1_2ZeroFibreAnchoredSliceAllocation20260923
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925
open VPSP.N1GenericActualZeroSliceGqCharge20260925

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The single promoted intrinsic `G_q` measure, summed over the literal
strata.  This is the measure already present in the global budget. -/
def intrinsicGqMeasure
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (stratumDim : ι → ℕ) :
    Measure (NSRSAmbient d) :=
  Measure.sum (closedGridIntrinsicGqStratumMeasure q data hclean.1 stratumDim)

/-- The charge assigned to one certified allocation cell is the restriction
of the one intrinsic measure to that literal zero-fibre cell. -/
def allocatedGqCharge
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean) (i : ℕ) : ℝ≥0∞ :=
  intrinsicGqMeasure q data hclean stratumDim
    (A.anchored.ambientCell i ∩ data.zeroFibre)

/-- The exact zero-slice principal charge on the literal tangent cell of the
same certified allocation.  The dimension is selected by the caller's owner
label; compatibility with the centre kernel is therefore an explicit local
producer obligation. -/
def allocatedPrincipalCharge
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (owner : ℕ → ι) (i : ℕ) : ℝ≥0∞ :=
  ∫⁻ t in A.anchored.tangentCell i,
    actualZeroSlicePrincipalChargeIntegrand data hclean
      (A.anchored.center i : NSRSAmbient d) t
    ∂Measure.euclideanHausdorffMeasure (stratumDim (owner i))

theorem intrinsicGqMeasure_univ
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (stratumDim : ι → ℕ) :
    intrinsicGqMeasure q data hclean stratumDim univ =
      ∑' alpha, closedGridIntrinsicGqStratumMass q data hclean.1 stratumDim alpha := by
  simp only [intrinsicGqMeasure, Measure.sum_apply _ MeasurableSet.univ,
    closedGridIntrinsicGqStratumMeasure_univ]

/-- The intrinsic charges of the certified cells consume the global `G_q`
budget at most once.  The proof uses the literal pairwise-disjoint ambient
cells from the allocation. -/
theorem tsum_allocatedGqCharge_le_globalBudget
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean) :
    (∑' i, allocatedGqCharge q data hclean stratumDim A i) ≤
      ∑' alpha, closedGridIntrinsicGqStratumMass q data hclean.1 stratumDim alpha := by
  have hzero : MeasurableSet data.zeroFibre := by
    rw [data.zeroFibre_eq_iUnion]
    exact MeasurableSet.iUnion fun alpha => data.stratum_measurable alpha
  have hmeas : ∀ i, MeasurableSet (A.anchored.ambientCell i ∩ data.zeroFibre) :=
    fun i => (A.anchored.ambient_measurable i).inter hzero
  have hpair : Pairwise (Function.onFun Disjoint
      (fun i => A.anchored.ambientCell i ∩ data.zeroFibre)) := by
    intro i j hij
    exact (A.anchored.ambient_pairwise_disjoint hij).mono inter_subset_left inter_subset_left
  rw [← intrinsicGqMeasure_univ q data hclean stratumDim]
  change (∑' i, intrinsicGqMeasure q data hclean stratumDim
    (A.anchored.ambientCell i ∩ data.zeroFibre)) ≤ _
  rw [← measure_iUnion hpair hmeas]
  exact measure_mono (subset_univ _)

/-- Local principal-charge bounds on the exact certified cells reassemble
against the one global `G_q` budget.  This is the precise consumer needed from
the local weighted-area producer; bounding every cell by an entire stratum
mass would be too weak because it would count a stratum repeatedly. -/
theorem tsum_allocatedPrincipalCharge_le_globalBudget
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (owner : ℕ → ι)
    (hcell : ∀ i, allocatedPrincipalCharge data hclean stratumDim A owner i ≤
      allocatedGqCharge q data hclean stratumDim A i) :
    (∑' i, allocatedPrincipalCharge data hclean stratumDim A owner i) ≤
      ∑' alpha, closedGridIntrinsicGqStratumMass q data hclean.1 stratumDim alpha :=
  (ENNReal.tsum_le_tsum hcell).trans
    (tsum_allocatedGqCharge_le_globalBudget q data hclean stratumDim A)

/-- An exact consumer interface for integrated finite-noise masses on the
same allocation.  `finiteNoiseMass i` may be a normal/tangent product
lintegral supplied later; the premise records the substantive local
integration theorem it must satisfy, with one uniform global factor. -/
def HasSameAllocationFiniteNoiseCellBound
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (owner : ℕ → ι) (finiteNoiseMass : ℕ → ℝ≥0∞) (C : ℝ≥0∞) : Prop :=
  ∀ i, finiteNoiseMass i ≤
    C * allocatedPrincipalCharge data hclean stratumDim A owner i

/-- Per-cell finite-noise integration, same-cell principal-charge transport,
and disjoint intrinsic charging give the desired global majorant. -/
theorem tsum_finiteNoiseMass_le_globalBudget
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (owner : ℕ → ι) (finiteNoiseMass : ℕ → ℝ≥0∞) (C : ℝ≥0∞)
    (hfinite : HasSameAllocationFiniteNoiseCellBound data hclean stratumDim A owner
      finiteNoiseMass C)
    (hcell : ∀ i, allocatedPrincipalCharge data hclean stratumDim A owner i ≤
      allocatedGqCharge q data hclean stratumDim A i) :
    (∑' i, finiteNoiseMass i) ≤ C *
      ∑' alpha, closedGridIntrinsicGqStratumMass q data hclean.1 stratumDim alpha := by
  calc
    (∑' i, finiteNoiseMass i) ≤
        ∑' i, C * allocatedPrincipalCharge data hclean stratumDim A owner i :=
      ENNReal.tsum_le_tsum hfinite
    _ = C * ∑' i, allocatedPrincipalCharge data hclean stratumDim A owner i :=
      ENNReal.tsum_mul_left
    _ ≤ C * ∑' alpha,
        closedGridIntrinsicGqStratumMass q data hclean.1 stratumDim alpha := by
      gcongr
      exact tsum_allocatedPrincipalCharge_le_globalBudget
        q data hclean stratumDim A owner hcell

/-- A finite uniform factor and the one finite `G_q` budget make the complete
countable finite-noise majorant finite. -/
theorem tsum_finiteNoiseMass_ne_top
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (owner : ℕ → ι) (finiteNoiseMass : ℕ → ℝ≥0∞) (C : ℝ≥0∞)
    (hC : C ≠ ∞)
    (hbudget : HasClosedGridIntrinsicGqBudget q data hclean.1 stratumDim)
    (hfinite : HasSameAllocationFiniteNoiseCellBound data hclean stratumDim A owner
      finiteNoiseMass C)
    (hcell : ∀ i, allocatedPrincipalCharge data hclean stratumDim A owner i ≤
      allocatedGqCharge q data hclean stratumDim A i) :
    (∑' i, finiteNoiseMass i) ≠ ∞ := by
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hbudget)
    (tsum_finiteNoiseMass_le_globalBudget q data hclean stratumDim A owner
      finiteNoiseMass C hfinite hcell)

/-- The finite global ENNReal majorant also gives an honest summable real
sequence of cell masses, ready for the countable dominated-convergence layer. -/
theorem summable_finiteNoiseMass_toNNReal
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (owner : ℕ → ι) (finiteNoiseMass : ℕ → ℝ≥0∞) (C : ℝ≥0∞)
    (hC : C ≠ ∞)
    (hbudget : HasClosedGridIntrinsicGqBudget q data hclean.1 stratumDim)
    (hfinite : HasSameAllocationFiniteNoiseCellBound data hclean stratumDim A owner
      finiteNoiseMass C)
    (hcell : ∀ i, allocatedPrincipalCharge data hclean stratumDim A owner i ≤
      allocatedGqCharge q data hclean stratumDim A i) :
    Summable (fun i => (finiteNoiseMass i).toNNReal) := by
  apply ENNReal.summable_toNNReal_of_tsum_ne_top
  exact tsum_finiteNoiseMass_ne_top q data hclean stratumDim A owner finiteNoiseMass C
    hC hbudget hfinite hcell

end
end VPSP.N1CertifiedAllocationFiniteNoiseReassembly20260925

#print axioms VPSP.N1CertifiedAllocationFiniteNoiseReassembly20260925.tsum_allocatedGqCharge_le_globalBudget
#print axioms VPSP.N1CertifiedAllocationFiniteNoiseReassembly20260925.tsum_allocatedPrincipalCharge_le_globalBudget
#print axioms VPSP.N1CertifiedAllocationFiniteNoiseReassembly20260925.tsum_finiteNoiseMass_le_globalBudget
#print axioms VPSP.N1CertifiedAllocationFiniteNoiseReassembly20260925.tsum_finiteNoiseMass_ne_top
#print axioms VPSP.N1CertifiedAllocationFiniteNoiseReassembly20260925.summable_finiteNoiseMass_toNNReal
