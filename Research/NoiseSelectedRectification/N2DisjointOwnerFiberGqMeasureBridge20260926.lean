import Research.NoiseSelectedRectification.N2DisjointOwnerFiberMeasureBudget20260926
import Research.NoiseSelectedRectification.P2NSRSIntrinsicGqBudgetMass
import Research.NoiseSelectedRectification.P2NSRSNearLevelFrozenGramInterface

namespace VPSP.N2DisjointOwnerFiberGqMeasureBridge20260926

open Set MeasureTheory
open scoped BigOperators ENNReal
open VPSP.N2DisjointOwnerFiberMeasureBudget20260926
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSIntrinsicGqBudget
open VPSP.P2NSRSNearLevelFrozenGramInterface VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCleanStratumCompatibility VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSClosedGridTaylor

noncomputable section

/-- A common weighted Hausdorff measure turns disjoint physical-cell allocation
into a repeated-owner `G_q` budget.  This is an adapter theorem: the cells,
labels, disjointness, and containment are explicit caller certificates. -/
theorem tsum_lintegral_fiber_le_owner_gq_mass
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hC2 : ContDiff ℝ 2 data.forward)
    (q k : ℕ) (stratumDim : ι → ℕ)
    (hdim : ∀ alpha, stratumDim alpha = k)
    (cell : ℕ → Set (NSRSAmbient d))
    (label : ℕ → ι)
    (hmeas : ∀ n, MeasurableSet (cell n))
    (hdisj : Pairwise (Function.onFun Disjoint cell))
    (hsub : ∀ n, cell n ⊆ data.stratum (label n)) :
    ∀ alpha,
      (∑' b : (label ⁻¹' ({alpha} : Set ι)),
        ∫⁻ x in cell b,
          ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hC2 x)
            ∂ Measure.euclideanHausdorffMeasure k) ≤
      closedGridIntrinsicGqStratumMass q data hC2 stratumDim alpha := by
  let density : NSRSAmbient d → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hC2 x)
  let μ : Measure (NSRSAmbient d) :=
    (Measure.euclideanHausdorffMeasure k).withDensity density
  have hden : Measurable density := by
    exact measurable_closedGridIntrinsicGqBudgetIntegrand q data hC2
  have howner_meas : ∀ alpha, MeasurableSet (data.stratum alpha) :=
    fun alpha => data.stratum_measurable alpha
  intro alpha
  have hbudget := tsum_measure_fiber_le_owner_region μ cell label data.stratum
    hmeas hdisj hsub alpha
  have hcell_eq : ∀ n, μ (cell n) =
      ∫⁻ x in cell n, density x ∂ Measure.euclideanHausdorffMeasure k := by
    intro n
    rw [show μ = (Measure.euclideanHausdorffMeasure k).withDensity density by rfl]
    rw [MeasureTheory.withDensity_apply _ (hmeas n)]
  have howner_eq : μ (data.stratum alpha) =
      closedGridIntrinsicGqStratumMass q data hC2 stratumDim alpha := by
    rw [show μ = (Measure.euclideanHausdorffMeasure k).withDensity density by rfl]
    rw [MeasureTheory.withDensity_apply _ (howner_meas alpha)]
    unfold density closedGridIntrinsicGqStratumMass
    rw [hdim alpha]
  simpa only [hcell_eq, howner_eq] using hbudget

end

/-- NSR caller: the actual labelled zero-fibre slices are measurable and
pairwise disjoint, and each slice is contained in its owner stratum by
construction.  Therefore the weighted-measure budget applies fibrewise
without any label injectivity or fibre-cardinality premise. -/
theorem tsum_nearLevelCanonicalAllocatedStratumSlice_gq_lintegral_le_owner_mass
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (q k : ℕ) (hC2 : ContDiff ℝ 2 data.forward)
    (stratumDim : ι → ℕ)
    (hdim : ∀ alpha, stratumDim alpha = k) :
    ∀ alpha,
      (∑' b : ((nearLevelCanonicalAllocationLabel data hclean howner
          hnonescape hne) ⁻¹' ({alpha} : Set ι)),
        ∫⁻ x in nearLevelCanonicalAllocatedStratumSlice data hclean howner
          hnonescape hne b,
          ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hC2 x)
            ∂ Measure.euclideanHausdorffMeasure k) ≤
      closedGridIntrinsicGqStratumMass q data hC2 stratumDim alpha := by
  intro alpha
  apply tsum_lintegral_fiber_le_owner_gq_mass data hC2 q k stratumDim hdim
    (nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne)
    (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne)
  · intro n
    exact measurableSet_nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne n
  · exact pairwiseDisjoint_nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne
  · intro n
    exact inter_subset_right


/-- Global owner-sum consequence of the fibrewise adapter.  Reindexing by the
countable label fibres (`ENNReal.tsum_fiberwise`) requires no injectivity or
fibre-cardinality bound; the only global input is the intrinsic owner tsum. -/
theorem tsum_nearLevelCanonicalAllocatedStratumSlice_gq_lintegral_le_owner_tsum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (q k : ℕ) (hC2 : ContDiff ℝ 2 data.forward)
    (stratumDim : ι → ℕ)
    (hdim : ∀ alpha, stratumDim alpha = k) :
    (∑' n, ∫⁻ x in nearLevelCanonicalAllocatedStratumSlice data hclean
      howner hnonescape hne n,
      ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hC2 x)
        ∂ Measure.euclideanHausdorffMeasure k) ≤
      ∑' alpha, closedGridIntrinsicGqStratumMass q data hC2 stratumDim alpha := by
  calc
    (∑' n, ∫⁻ x in nearLevelCanonicalAllocatedStratumSlice data hclean
      howner hnonescape hne n,
      ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hC2 x)
        ∂ Measure.euclideanHausdorffMeasure k) =
      ∑' alpha, ∑' b : ((nearLevelCanonicalAllocationLabel data hclean howner
        hnonescape hne) ⁻¹' ({alpha} : Set ι)),
        ∫⁻ x in nearLevelCanonicalAllocatedStratumSlice data hclean howner
          hnonescape hne b,
          ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hC2 x)
            ∂ Measure.euclideanHausdorffMeasure k := by
      exact (ENNReal.tsum_fiberwise (fun n => ∫⁻ x in
        nearLevelCanonicalAllocatedStratumSlice data hclean howner hnonescape hne n,
        ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hC2 x)
          ∂ Measure.euclideanHausdorffMeasure k)
        (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne)).symm
    _ ≤ ∑' alpha, closedGridIntrinsicGqStratumMass q data hC2 stratumDim alpha := by
      apply ENNReal.tsum_le_tsum
      exact tsum_nearLevelCanonicalAllocatedStratumSlice_gq_lintegral_le_owner_mass
        data hclean howner hnonescape hne q k hC2 stratumDim hdim

end VPSP.N2DisjointOwnerFiberGqMeasureBridge20260926

#print axioms VPSP.N2DisjointOwnerFiberGqMeasureBridge20260926.tsum_lintegral_fiber_le_owner_gq_mass

#print axioms VPSP.N2DisjointOwnerFiberGqMeasureBridge20260926.tsum_nearLevelCanonicalAllocatedStratumSlice_gq_lintegral_le_owner_mass

#print axioms VPSP.N2DisjointOwnerFiberGqMeasureBridge20260926.tsum_nearLevelCanonicalAllocatedStratumSlice_gq_lintegral_le_owner_tsum
