import Research.NoiseSelectedRectification.N2PeriodicCanonicalNonescapeSymmetryGate20260927
import Research.NoiseSelectedRectification.N1PeriodicActualIFTOrbitWitness20260927

/-! A geometric criterion that removes the selected-source transport question
from the compactness step. A fixed metric tube of the *literal zero fibre*
inside the original canonical source union suffices for global nonescape. -/

namespace VPSP.N2PeriodicCanonicalZeroFibreTubeCriterion20260927

open Set Metric
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.N2PeriodicCanonicalNonescapeProducer20260927
open VPSP.N2PeriodicCanonicalNonescapeSymmetryGate20260927
open VPSP.N2PeriodicFullCertificateEquivariance20260927
open VPSP.N1PeriodicActualIFTProductTranslation20260927

noncomputable section

def periodicZeroFibreTube (r : ℝ) : Set Plane :=
  ⋃ z ∈ periodicNSRSSkeleton.zeroFibre, Metric.ball z r

theorem isOpen_periodicZeroFibreTube (r : ℝ) :
    IsOpen (periodicZeroFibreTube r) := by
  unfold periodicZeroFibreTube
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball

theorem zeroFibre_subset_periodicZeroFibreTube {r : ℝ} (hr : 0 < r) :
    periodicNSRSSkeleton.zeroFibre ⊆ periodicZeroFibreTube r := by
  intro z hz
  exact Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr
    ⟨hz, Metric.mem_ball_self hr⟩⟩

theorem periodicZeroFibreTube_two_shift_back (r : ℝ) (k : ℤ) (x : Plane)
    (hx : periodicPlaneTwoShift k x ∈ periodicZeroFibreTube r) :
    x ∈ periodicZeroFibreTube r := by
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hz0, hball⟩ := Set.mem_iUnion.mp hz
  let z' := periodicPlaneTwoShift (-k) z
  have hz' : z' ∈ periodicNSRSSkeleton.zeroFibre := by
    change periodicNSRSSkeleton.residual z' = 0
    change periodicNSRSSkeleton.residual z = 0 at hz0
    rw [periodicNSRSSkeleton_residual_two_shift]
    exact hz0
  have hdist : dist x z' = dist (periodicPlaneTwoShift k x) z := by
    rw [dist_eq_norm, dist_eq_norm]
    have h := periodicPlaneTwoShift_sub k x z'
    have hcancel : periodicPlaneTwoShift k z' = z := by
      simpa [z'] using
        VPSP.N1PeriodicActualIFTOrbitWitness20260927.periodicPlaneTwoShift_neg_cancel k z
    rw [hcancel] at h
    exact congrArg norm h.symm
  exact Set.mem_iUnion.mpr ⟨z', Set.mem_iUnion.mpr
    ⟨hz', Metric.mem_ball.mpr (hdist ▸ Metric.mem_ball.mp hball)⟩⟩

/-- A single radius covered by the actual least-grid union suffices for
canonical nonescape. It requires no equivariance of the chosen strict-IFT
chart; the metric tube itself is equivariant. -/
theorem canonical_nonescape_of_uniform_zeroFibre_tube
    {r : ℝ} (hr : 0 < r)
    (hcover : periodicZeroFibreTube r ⊆
      canonicalPhysicalRegion periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership) :
    HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership := by
  let U := periodicZeroFibreTube r
  have hzero : ∀ x ∈ periodicFundamentalCompactCore,
      periodicNSRSSkeleton.residual x = 0 → x ∈ U := by
    intro x _ hx
    exact zeroFibre_subset_periodicZeroFibreTube hr hx
  have hcont : Continuous periodicNSRSSkeleton.residual := by
    change Continuous (fun x => periodicPlaneForward x - periodicPlaneTarget)
    exact contDiff_periodicPlaneForward.continuous.sub continuous_const
  obtain ⟨δ, hδ, hgap⟩ := compact_core_residual_gap
    periodicFundamentalCompactCore U periodicNSRSSkeleton.residual
    isCompact_periodicFundamentalCompactCore
    (isOpen_periodicZeroFibreTube r) hcont hzero
  refine ⟨min δ (1 / 8), lt_min hδ (by norm_num), ?_⟩
  intro x hx
  have hxδ : ‖periodicNSRSSkeleton.residual x‖ < δ :=
    lt_of_lt_of_le hx (min_le_left _ _)
  have hxsmall : ‖periodicNSRSSkeleton.residual x‖ < 1 / 8 :=
    lt_of_lt_of_le hx (min_le_right _ _)
  obtain ⟨k, hk⟩ := small_residual_two_shift_mem_compact_core x hxsmall
  have hshift : periodicPlaneTwoShift k x ∈ U :=
    hgap (periodicPlaneTwoShift k x) hk
      (by simpa only [periodicNSRSSkeleton_residual_two_shift] using hxδ)
  exact hcover (periodicZeroFibreTube_two_shift_back r k x hshift)

#print axioms canonical_nonescape_of_uniform_zeroFibre_tube

end
end VPSP.N2PeriodicCanonicalZeroFibreTubeCriterion20260927
