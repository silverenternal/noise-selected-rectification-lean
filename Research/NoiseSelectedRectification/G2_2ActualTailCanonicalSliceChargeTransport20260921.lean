import Research.NoiseSelectedRectification.G2_2ActualResidualNearLevelTailBridge20260918
import Research.NoiseSelectedRectification.P2NSRSCanonicalSliceTailTransfer

/-!
# G2-2 actual residual-tail transport from literal canonical slice charges

The refined zero-fibre route supplies genuine Borel physical-base pieces and
area identities, but it does not make an ambient near-level cell a zero-slice
image.  This atom records the strongest tail consequence available without
that missing normal-tube comparison.  A caller must still prove the same-cell
local inequality from each ambient canonical cell to its *own* literal slice
charge.  Once supplied, the canonical countable charge tail controls the
literal residual near-level tail, using only its proved containment in the
shifted canonical-cell union.
-/

namespace VPSP.G2_2ActualTailCanonicalSliceChargeTransport20260921

open Filter MeasureTheory Set Topology
open scoped BigOperators
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.G2_2ActualResidualNearLevelTailBridge20260918
open VPSP.P2NSRSCanonicalSliceCharge VPSP.P2NSRSCanonicalSliceTailTransfer
open VPSP.P2NSRSIntrinsicGqBudget

noncomputable section

/-- A uniform local charge inequality for the actual canonical ambient cells
forces a uniformly small *literal* residual near-level tail.  The conclusion
is about `actualResidualNearLevelTail`, not the larger promoted allocation
region.  No reverse containment and no off-fibre image equality are used. -/
theorem uniform_actualResidualNearLevelTail_of_local_canonicalSliceCharge_bound
    {d m : ℕ} {ι Parameter : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ)
    (hbudget : HasClosedGridIntrinsicGqBudget q data hclean.1 stratumDim)
    (mu : Measure (NSRSAmbient d))
    (density : Parameter → NSRSAmbient d → ℝ) (constant : ℝ)
    (hconstant_nonneg : 0 ≤ constant)
    (hdensity_integrable : ∀ parameter, Integrable (density parameter) mu)
    (hdensity_nonneg : ∀ parameter x, 0 ≤ density parameter x)
    (hlocal_charge : ∀ parameter n,
      (∫ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        density parameter x ∂mu) ≤ constant *
          (sliceCharge q data hclean howner hnonescape hne stratumDim n).toNNReal)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ parameter,
      (∫ x in actualResidualNearLevelTail data hclean howner hnonescape hne N,
        density parameter x ∂mu) < eta := by
  let contribution : Parameter → ℕ → ℝ := fun parameter n =>
    ∫ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
      density parameter x ∂mu
  have hcontribution_nonneg : ∀ parameter n, 0 ≤ contribution parameter n := by
    intro parameter n
    exact integral_nonneg (fun x => hdensity_nonneg parameter x)
  have hlocal : ∀ parameter n, contribution parameter n ≤ constant *
      (sliceCharge q data hclean howner hnonescape hne stratumDim n).toNNReal := by
    intro parameter n
    exact hlocal_charge parameter n
  obtain ⟨N, hN⟩ := uniformTail_of_local_canonicalSliceCharge_bound
    q data hclean howner hnonescape hne stratumDim hbudget contribution constant
    hconstant_nonneg hcontribution_nonneg hlocal heta
  refine ⟨N, fun parameter => ?_⟩
  have hshift_measurable : ∀ i, MeasurableSet
      (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne (i + N)) := by
    intro i
    exact measurableSet_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne _
  have hshift_disjoint : Pairwise (Function.onFun Disjoint (fun i =>
      nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne (i + N))) := by
    intro i j hij
    apply pairwiseDisjoint_nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne
    exact fun h => hij (Nat.add_right_cancel h)
  have hunion :
      (∫ x in ⋃ i : ℕ,
        nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne (i + N),
        density parameter x ∂mu) =
        ∑' i : ℕ, contribution parameter (i + N) := by
    rw [integral_iUnion hshift_measurable hshift_disjoint
      (hdensity_integrable parameter).integrableOn]
  have hmono :
      (∫ x in actualResidualNearLevelTail data hclean howner hnonescape hne N,
        density parameter x ∂mu) ≤
      ∫ x in ⋃ i : ℕ,
        nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne (i + N),
        density parameter x ∂mu := by
    apply integral_mono_measure
    · exact Measure.restrict_mono
        (actualResidualNearLevelTail_subset_shiftedAllocatedUnion
          data hclean howner hnonescape hne N) le_rfl
    · exact ae_restrict_of_ae (ae_of_all mu (fun x => hdensity_nonneg parameter x))
    · exact (hdensity_integrable parameter).integrableOn
  calc
    (∫ x in actualResidualNearLevelTail data hclean howner hnonescape hne N,
      density parameter x ∂mu) ≤
        ∫ x in ⋃ i : ℕ,
          nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne (i + N),
          density parameter x ∂mu := hmono
    _ = ∑' i : ℕ, contribution parameter (i + N) := hunion
    _ < eta := hN parameter

end
end VPSP.G2_2ActualTailCanonicalSliceChargeTransport20260921

#print axioms VPSP.G2_2ActualTailCanonicalSliceChargeTransport20260921.uniform_actualResidualNearLevelTail_of_local_canonicalSliceCharge_bound
