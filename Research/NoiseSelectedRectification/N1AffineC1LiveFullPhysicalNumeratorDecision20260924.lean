import Research.NoiseSelectedRectification.N1AffineC1LiveFullPhysicalNumeratorBridge20260924

/-!
# Exact decision boundary for full physical-numerator coverage

The refined candidate construction supplies a countable open family around
the one-dimensional safe cores, but its stored fields give neither a uniform
normal-radius bound nor a whole-plane cover.  Consequently the exact missing
two-dimensional statement is nullity of the complement for the complete
physical numerator.  This file records that nullity, almost-everywhere
membership, and equality with the owned numerator sum as equivalent
conditions.  It uses no Hausdorff-measure safe-core cover.
-/

namespace VPSP.N1AffineC1LiveFullPhysicalNumeratorDecision20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineC1LiveFullPhysicalNumeratorBridge20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- Almost-everywhere membership in the refined union is exactly nullity of
its complement for the same two-dimensional physical numerator. -/
theorem ae_mem_affineC1LivePhysicalCandidateUnion_iff_compl_null
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∀ᵐ z ∂affineCompletePhysicalNumeratorMeasure prior epsilon,
        z ∈ affineC1LivePhysicalCandidateUnion
          (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon) ↔
      affineCompletePhysicalNumeratorMeasure prior epsilon
        (affineC1LivePhysicalCandidateUnion
          (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon)ᶜ = 0 := by
  rw [ae_iff]
  rfl

/-- Exact obstruction theorem: the owned sum equals the complete numerator
if and only if the complement of the literal refined union has zero mass for
that same numerator. -/
theorem affineC1LiveOwnedPhysicalNumeratorSum_eq_complete_iff_compl_null
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    affineC1LiveOwnedPhysicalNumeratorSum A hnonescape hne prior hepsilon =
        affineCompletePhysicalNumeratorMeasure prior epsilon ↔
      affineCompletePhysicalNumeratorMeasure prior epsilon
        (affineC1LivePhysicalCandidateUnion
          (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon)ᶜ = 0 := by
  constructor
  · intro hsum
    have hrestrict :=
      affineC1LiveOwnedPhysicalNumeratorSum_eq_complete_restrict_candidateUnion
        A hnonescape hne prior hepsilon
    rw [hsum] at hrestrict
    have happly := congrArg (fun μ : Measure Plane => μ
      (affineC1LivePhysicalCandidateUnion
        (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon)ᶜ) hrestrict
    rw [Measure.restrict_apply
      (measurableSet_affineC1LivePhysicalCandidateUnion
        (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon).compl]
      at happly
    simpa only [compl_inter_self, measure_empty] using happly
  · intro hnull
    apply affineC1LiveOwnedPhysicalNumeratorSum_eq_complete_of_ae_cover
      A hnonescape hne prior hepsilon
    exact
      (ae_mem_affineC1LivePhysicalCandidateUnion_iff_compl_null
        (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon).2 hnull

/-- Equivalent a.e. formulation of the same exact decision boundary. -/
theorem affineC1LiveOwnedPhysicalNumeratorSum_eq_complete_iff_ae_cover
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    affineC1LiveOwnedPhysicalNumeratorSum A hnonescape hne prior hepsilon =
        affineCompletePhysicalNumeratorMeasure prior epsilon ↔
      ∀ᵐ z ∂affineCompletePhysicalNumeratorMeasure prior epsilon,
        z ∈ affineC1LivePhysicalCandidateUnion
          (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon := by
  rw [affineC1LiveOwnedPhysicalNumeratorSum_eq_complete_iff_compl_null,
    ae_mem_affineC1LivePhysicalCandidateUnion_iff_compl_null]

end
end VPSP.N1AffineC1LiveFullPhysicalNumeratorDecision20260924

#print axioms VPSP.N1AffineC1LiveFullPhysicalNumeratorDecision20260924.ae_mem_affineC1LivePhysicalCandidateUnion_iff_compl_null
#print axioms VPSP.N1AffineC1LiveFullPhysicalNumeratorDecision20260924.affineC1LiveOwnedPhysicalNumeratorSum_eq_complete_iff_compl_null
#print axioms VPSP.N1AffineC1LiveFullPhysicalNumeratorDecision20260924.affineC1LiveOwnedPhysicalNumeratorSum_eq_complete_iff_ae_cover
