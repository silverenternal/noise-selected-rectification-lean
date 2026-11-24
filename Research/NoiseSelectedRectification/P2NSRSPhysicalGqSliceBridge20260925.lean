import Research.NoiseSelectedRectification.P2NSRSNearLevelFrozenGramInterface
import Research.NoiseSelectedRectification.P2NSRSIntrinsicGqBudget
import Research.NoiseSelectedRectification.P2NSRSCanonicalPhysicalRegion

/-!
# Physical slice-to-intrinsic `G_q` bridge (cellwise)

This is the strongest unconditional bridge currently available from the
promoted allocation to the intrinsic closed-grid budget.  It is deliberately
restricted to the labelled zero-fibre slice and assumes a common Hausdorff
dimension.  The full near-level physical cell is not contained in its owner
stratum, and the labels need not be injective; consequently this file proves
cellwise domination only, not the global `Spec` summability field.
-/
namespace VPSP.P2NSRSPhysicalGqSliceBridge20260925

open Set MeasureTheory
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSIntrinsicGqBudget
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSClosedGridTaylor

noncomputable section

/-- The intrinsic `G_q` integrand on a labelled physical zero slice is bounded
by the corresponding literal stratum mass, provided all strata use the same
Hausdorff dimension.  This is a genuine physical-cell estimate; no chart
image equality is used. -/
theorem allocatedStratumSlice_gq_lintegral_le_stratumMass
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (q k : ℕ) (hC2 : ContDiff ℝ 2 data.forward)
    (stratumDim : ι → ℕ) (hdim : ∀ alpha, stratumDim alpha = k) (n : ℕ) :
    (∫⁻ x in nearLevelCanonicalAllocatedStratumSlice data hclean howner
        hnonescape hne n,
      ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hC2 x)
        ∂ Measure.euclideanHausdorffMeasure k) ≤
      closedGridIntrinsicGqStratumMass q data hC2 stratumDim
        (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n) := by
  unfold closedGridIntrinsicGqStratumMass
  have hdim' : stratumDim
      (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne n) = k :=
    hdim _
  rw [hdim']
  apply lintegral_mono'
  · apply Measure.restrict_mono_set
    exact inter_subset_right
  · exact le_rfl

end
end VPSP.P2NSRSPhysicalGqSliceBridge20260925

#print axioms VPSP.P2NSRSPhysicalGqSliceBridge20260925.allocatedStratumSlice_gq_lintegral_le_stratumMass
