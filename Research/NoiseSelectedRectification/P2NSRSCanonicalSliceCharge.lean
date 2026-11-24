import Research.NoiseSelectedRectification.P2NSRSIntrinsicGqBudgetMass
import Research.NoiseSelectedRectification.P2NSRSNearLevelFrozenGramInterface

namespace VPSP.P2NSRSCanonicalSliceCharge

open MeasureTheory Set
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface VPSP.P2NSRSIntrinsicGqBudget

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]
  (q : ℕ) (data : NSRSFibreSkeleton d m ι)
  (hclean : HasCleanStratumCompatibility data)
  (howner : HasLocalStratumOwnership data)
  (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
  (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ)

/-- The one intrinsic measure, summed across the literal Hausdorff strata. -/
def intrinsicMeasure : Measure (NSRSAmbient d) :=
  Measure.sum (closedGridIntrinsicGqStratumMeasure q data hclean.1 stratumDim)

/-- Charge the existing allocated zero slice, without counting its owner or
assigning a new sequence of arbitrary coefficients. -/
def sliceCharge (n : ℕ) : ℝ≥0∞ :=
  intrinsicMeasure q data hclean stratumDim
    (nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne n)

theorem intrinsicMeasure_univ :
    intrinsicMeasure q data hclean stratumDim univ =
      ∑' alpha, closedGridIntrinsicGqStratumMass q data hclean.1 stratumDim alpha := by
  simp only [intrinsicMeasure, Measure.sum_apply _ MeasurableSet.univ,
    closedGridIntrinsicGqStratumMeasure_univ]

/-- The charge is literally a sum of `G_q` integrals over the real allocated
base pieces in each Hausdorff stratum, rather than an abstract budget. -/
theorem sliceCharge_eq_tsum_lintegral (n : ℕ) :
    sliceCharge q data hclean howner hnonescape hne stratumDim n =
      ∑' alpha, ∫⁻ x in
        nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne n ∩
          data.stratum alpha,
        ENNReal.ofReal (VPSP.P2NSRSClosedGridTaylor.closedGridDerivedIntrinsicGqIntegrand
          q data hclean.1 x) ∂Measure.euclideanHausdorffMeasure (stratumDim alpha) := by
  have hs := measurableSet_nearLevelCanonicalAllocatedStratumSlice
    data hclean howner hnonescape hne n
  unfold sliceCharge intrinsicMeasure
  rw [Measure.sum_apply _ hs]
  congr 1
  funext alpha
  unfold closedGridIntrinsicGqStratumMeasure
  rw [withDensity_apply _ hs, Measure.restrict_restrict hs]

/-- Every other stratum gives zero mass to this actual slice. This identifies
the summable child charge with the intrinsic measure of its canonical owner. -/
theorem sliceCharge_eq_ownerMeasure (n : ℕ) :
    sliceCharge q data hclean howner hnonescape hne stratumDim n =
      closedGridIntrinsicGqStratumMeasure q data hclean.1 stratumDim
        (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n)
        (nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne n) := by
  classical
  have hs := measurableSet_nearLevelCanonicalAllocatedStratumSlice
    data hclean howner hnonescape hne n
  unfold sliceCharge intrinsicMeasure
  rw [Measure.sum_apply _ hs]
  apply tsum_eq_single
  intro alpha hne_label
  have hdisj : nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne n ∩
      data.stratum alpha = ∅ := by
    apply Disjoint.inter_eq
    exact (data.strata_pairwise_disjoint (Ne.symm hne_label)).mono_left inter_subset_right
  unfold closedGridIntrinsicGqStratumMeasure
  rw [withDensity_apply _ hs, Measure.restrict_restrict hs, hdisj]
  simp

theorem tsum_sliceCharge_le_intrinsicMass :
    (∑' n, sliceCharge q data hclean howner hnonescape hne stratumDim n) ≤
      ∑' alpha, closedGridIntrinsicGqStratumMass q data hclean.1 stratumDim alpha := by
  rw [← intrinsicMeasure_univ q data hclean stratumDim]
  change (∑' n, intrinsicMeasure q data hclean stratumDim
    (nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne n)) ≤ _
  rw [← measure_iUnion
    (pairwiseDisjoint_nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne)
    (measurableSet_nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne)]
  exact measure_mono (subset_univ _)

theorem tsum_sliceCharge_ne_top
    (hbudget : HasClosedGridIntrinsicGqBudget q data hclean.1 stratumDim) :
    (∑' n, sliceCharge q data hclean howner hnonescape hne stratumDim n) ≠ ∞ :=
  ne_top_of_le_ne_top hbudget
    (tsum_sliceCharge_le_intrinsicMass q data hclean howner hnonescape hne stratumDim)

theorem summable_sliceCharge_toNNReal
    (hbudget : HasClosedGridIntrinsicGqBudget q data hclean.1 stratumDim) :
    Summable (fun n => (sliceCharge q data hclean howner hnonescape hne stratumDim n).toNNReal) := by
  apply ENNReal.summable_toNNReal_of_tsum_ne_top
  exact tsum_sliceCharge_ne_top q data hclean howner hnonescape hne stratumDim hbudget

end
end VPSP.P2NSRSCanonicalSliceCharge

#print axioms VPSP.P2NSRSCanonicalSliceCharge.intrinsicMeasure_univ
#print axioms VPSP.P2NSRSCanonicalSliceCharge.sliceCharge_eq_tsum_lintegral
#print axioms VPSP.P2NSRSCanonicalSliceCharge.sliceCharge_eq_ownerMeasure
#print axioms VPSP.P2NSRSCanonicalSliceCharge.tsum_sliceCharge_le_intrinsicMass
#print axioms VPSP.P2NSRSCanonicalSliceCharge.tsum_sliceCharge_ne_top
#print axioms VPSP.P2NSRSCanonicalSliceCharge.summable_sliceCharge_toNNReal
