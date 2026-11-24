import Research.NoiseSelectedRectification.G2_2ActualTailCanonicalSliceChargeTransport20260921
import Research.NoiseSelectedRectification.G2_2NormalTubeSameCellChargeBridge20260921

/-!
# G2-2 actual-tail composition from ENNReal normal-tube cell bounds

This is the real-valued assembly endpoint for the normal-tube same-cell
bridge.  It does not claim that the canonical allocation supplies the local
normal-tube hypotheses.  For every allocated cell, the caller supplies the
ENNReal conclusion produced by
`lintegral_cell_le_normalConstant_mul_canonicalSliceCharge_of_normalTube`
and the exact conversion of its physical density integral to that lintegral.
-/

namespace VPSP.G2_2ActualTailNormalTubeComposition20260921

open MeasureTheory Set
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion VPSP.P2NSRSCanonicalSliceCharge
open VPSP.P2NSRSCanonicalSliceTailTransfer VPSP.P2NSRSIntrinsicGqBudget
open VPSP.G2_2ActualResidualNearLevelTailBridge20260918
open VPSP.G2_2ActualTailCanonicalSliceChargeTransport20260921

noncomputable section

/-- If each actual canonical allocation cell has the ENNReal normal-tube
same-cell charge bound, then a single finite head makes the literal residual
near-level tail small for every parameter.  The finiteness of the slice charge
comes from the one global intrinsic budget; the finiteness of the uniform
normal constant is kept explicit. -/
theorem uniform_actualResidualNearLevelTail_of_ENNReal_normalTube_charge
    {d m : ℕ} {ι Parameter : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ)
    (hbudget : HasClosedGridIntrinsicGqBudget q data hclean.1 stratumDim)
    (density : Parameter → NSRSAmbient d → ℝ)
    (physicalWeight : Parameter → NSRSAmbient d → ℝ≥0∞)
    (hdensity_integrable : ∀ parameter, Integrable (density parameter) volume)
    (hdensity_nonneg : ∀ parameter x, 0 ≤ density parameter x)
    (hreal_lintegral : ∀ parameter n,
      (∫ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        density parameter x ∂volume) =
      (∫⁻ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        physicalWeight parameter x ∂volume).toReal)
    (normalConstant : ℝ≥0∞) (hnormal_finite : normalConstant ≠ ∞)
    (hnormalTube_charge : ∀ parameter n,
      (∫⁻ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        physicalWeight parameter x ∂volume) ≤ normalConstant *
          sliceCharge q data hclean howner hnonescape hne stratumDim n)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ parameter,
      (∫ x in actualResidualNearLevelTail data hclean howner hnonescape hne N,
        density parameter x ∂volume) < eta := by
  apply uniform_actualResidualNearLevelTail_of_local_canonicalSliceCharge_bound
    q data hclean howner hnonescape hne stratumDim hbudget volume density
    normalConstant.toReal
  · exact ENNReal.toReal_nonneg
  · exact hdensity_integrable
  · exact hdensity_nonneg
  · intro parameter n
    have hcharge_finite : sliceCharge q data hclean howner hnonescape hne stratumDim n ≠ ∞ :=
      ne_top_of_le_ne_top
        (tsum_sliceCharge_ne_top q data hclean howner hnonescape hne stratumDim hbudget)
        (ENNReal.le_tsum n)
    calc
      (∫ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        density parameter x ∂volume) =
        (∫⁻ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
          physicalWeight parameter x ∂volume).toReal := hreal_lintegral parameter n
      _ ≤ (normalConstant *
          sliceCharge q data hclean howner hnonescape hne stratumDim n).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hnormal_finite hcharge_finite)
          (hnormalTube_charge parameter n)
      _ = normalConstant.toReal *
          (sliceCharge q data hclean howner hnonescape hne stratumDim n).toNNReal := by
        rw [ENNReal.toReal_mul]
        congr 1
  · exact heta

end
end VPSP.G2_2ActualTailNormalTubeComposition20260921

#print axioms VPSP.G2_2ActualTailNormalTubeComposition20260921.uniform_actualResidualNearLevelTail_of_ENNReal_normalTube_charge
