import Research.NoiseSelectedRectification.N1CertifiedAllocationFiniteNoiseReassembly20260925
import Research.NoiseSelectedRectification.N2CertifiedAllocationImageOwnedAssembly20260925
import Research.NoiseSelectedRectification.N2MassConservationFiniteHeadTail20260927

/-! The F-side certified allocation conserves its literal intrinsic `G_q`
coefficient exactly on the zero fibre. This is a coefficient identity, not an
identification of the positive-noise full evidence limit. -/

namespace VPSP.N2CertifiedGqCoefficientConservation20260927

open MeasureTheory
open scoped ENNReal BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925
open VPSP.N1CertifiedAllocationFiniteNoiseReassembly20260925
open VPSP.N2CertifiedAllocationImageOwnedAssembly20260925
open VPSP.P2NSRSIntrinsicGqBudget
open VPSP.N2MassConservationFiniteHeadTail20260927

noncomputable section

/-- The actual certified cells spend the one intrinsic `G_q` measure exactly
once on the zero fibre. No cell-wise positive-noise estimate is used. -/
theorem tsum_allocatedGqCharge_eq_intrinsicGqMeasure_zeroFibre
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean) :
    (∑' i, allocatedGqCharge q data hclean stratumDim A i) =
      intrinsicGqMeasure q data hclean stratumDim data.zeroFibre := by
  rw [measure_zeroFibre_eq_tsum_certifiedSliceImage A
    (intrinsicGqMeasure q data hclean stratumDim)]
  congr 1
  funext i
  rw [allocatedGqCharge, certifiedSliceImage, A.anchored.slice_image_eq i]

/-- The literal intrinsic measure is supported on the F-derived zero fibre,
since each constituent measure is restricted to one literal stratum. -/
theorem intrinsicGqMeasure_zeroFibre_eq_globalBudget
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (stratumDim : ι → ℕ) :
    intrinsicGqMeasure q data hclean stratumDim data.zeroFibre =
      ∑' alpha, closedGridIntrinsicGqStratumMass q data hclean.1 stratumDim alpha := by
  have hzero : MeasurableSet data.zeroFibre := by
    rw [data.zeroFibre_eq_iUnion]
    exact MeasurableSet.iUnion fun alpha => data.stratum_measurable alpha
  rw [intrinsicGqMeasure, Measure.sum_apply _ hzero]
  apply tsum_congr
  intro alpha
  have hsub : data.stratum alpha ⊆ data.zeroFibre := by
    rw [data.zeroFibre_eq_iUnion]
    exact Set.subset_iUnion_of_subset alpha Set.Subset.rfl
  rw [closedGridIntrinsicGqStratumMeasure, withDensity_apply _ hzero,
    Measure.restrict_restrict]
  rw [Set.inter_eq_right.mpr hsub]
  unfold closedGridIntrinsicGqStratumMass
  rfl
  exact hzero

/-- Exact conservation of the one global closed-grid `G_q` coefficient by
the certified same-allocation cells. -/
theorem tsum_allocatedGqCharge_eq_globalBudget
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean) :
    (∑' i, allocatedGqCharge q data hclean stratumDim A i) =
      ∑' alpha, closedGridIntrinsicGqStratumMass q data hclean.1 stratumDim alpha := by
  rw [tsum_allocatedGqCharge_eq_intrinsicGqMeasure_zeroFibre,
    intrinsicGqMeasure_zeroFibre_eq_globalBudget]

/-- Finite literal `G_q` budget yields a real-valued coefficient series with
exactly that total, in the format consumed by finite-head mass conservation. -/
theorem hasSum_allocatedGqCharge_toReal_globalBudget
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (hbudget : HasClosedGridIntrinsicGqBudget q data hclean.1 stratumDim) :
    HasSum (fun i => (allocatedGqCharge q data hclean stratumDim A i).toReal)
      (∑' alpha, closedGridIntrinsicGqStratumMass q data hclean.1 stratumDim alpha).toReal := by
  have hfinite : (∑' i, allocatedGqCharge q data hclean stratumDim A i) ≠ ∞ := by
    rw [tsum_allocatedGqCharge_eq_globalBudget]
    exact hbudget
  have hsingle : ∀ i, allocatedGqCharge q data hclean stratumDim A i ≠ ∞ := by
    intro i
    exact ne_top_of_le_ne_top hfinite (ENNReal.le_tsum i)
  have hsummable : Summable (fun i =>
      (allocatedGqCharge q data hclean stratumDim A i).toReal) :=
    ENNReal.summable_toReal hfinite
  have hsum : (∑' i, (allocatedGqCharge q data hclean stratumDim A i).toReal) =
      (∑' alpha, closedGridIntrinsicGqStratumMass q data hclean.1 stratumDim alpha).toReal := by
    rw [← ENNReal.tsum_toReal_eq hsingle,
      tsum_allocatedGqCharge_eq_globalBudget]
  rw [← hsum]
  exact hsummable.hasSum

/-- A typed handoff to the finite-head principle. The two `Tendsto`
premises are precisely the missing analytic identifications for actual
evidence; coefficient conservation itself is supplied above. -/
theorem exists_eventual_finiteHead_dist_lt_of_certifiedGqMassConservation
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (stratumDim : ι → ℕ)
    (A : CertifiedRadiusAnchoredSliceAllocation data hclean)
    (hbudget : HasClosedGridIntrinsicGqBudget q data hclean.1 stratumDim)
    {α : Type*} [TopologicalSpace α] (l : Filter α)
    (cell : ℕ → α → ℝ) (full : α → ℝ)
    (hfull : Filter.Tendsto full l
      (nhds (∑' beta, closedGridIntrinsicGqStratumMass q data hclean.1
        stratumDim beta).toReal))
    (hcell : ∀ i, Filter.Tendsto (cell i) l
      (nhds (allocatedGqCharge q data hclean stratumDim A i).toReal))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ᶠ x in l,
      dist (full x) (∑ i ∈ Finset.range N, cell i x) < δ := by
  exact exists_eventual_finiteHead_dist_lt_of_mass_conservation l cell full
    (fun i => (allocatedGqCharge q data hclean stratumDim A i).toReal)
    (∑' beta, closedGridIntrinsicGqStratumMass q data hclean.1 stratumDim beta).toReal
    hfull hcell
    (hasSum_allocatedGqCharge_toReal_globalBudget q data hclean stratumDim A hbudget)
    hδ

end
end VPSP.N2CertifiedGqCoefficientConservation20260927

#print axioms VPSP.N2CertifiedGqCoefficientConservation20260927.tsum_allocatedGqCharge_eq_intrinsicGqMeasure_zeroFibre
#print axioms VPSP.N2CertifiedGqCoefficientConservation20260927.intrinsicGqMeasure_zeroFibre_eq_globalBudget
#print axioms VPSP.N2CertifiedGqCoefficientConservation20260927.tsum_allocatedGqCharge_eq_globalBudget
#print axioms VPSP.N2CertifiedGqCoefficientConservation20260927.hasSum_allocatedGqCharge_toReal_globalBudget
#print axioms VPSP.N2CertifiedGqCoefficientConservation20260927.exists_eventual_finiteHead_dist_lt_of_certifiedGqMassConservation
