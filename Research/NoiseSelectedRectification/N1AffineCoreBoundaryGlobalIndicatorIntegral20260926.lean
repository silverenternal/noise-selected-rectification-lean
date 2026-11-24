import Research.NoiseSelectedRectification.N1AffineCoreBoundaryGlobalUnionNull20260926

/-!
# Indicator-integral handoff for the global affine core reassembly

The global canonical cross-image union and its safe-core union are already
identified almost everywhere under the pairwise boundary-null hypotheses.
This file records the direct consumer interface needed by later numerator
and denominator reassembly: multiplying any target observable by either set
indicator gives the same Bochner integral.  No measurability, COV,
Hausdorff/coarea, or physical transport statement is inferred here.
-/
namespace VPSP.N1AffineCoreBoundaryGlobalIndicatorIntegral20260926

open Set MeasureTheory
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
open VPSP.N1AffineCoreBoundaryGlobalUnionNull20260926

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- Almost-equal global canonical and safe-core unions have identical
indicator-weighted Bochner integrals for every target observable. -/
theorem integral_indicator_affineAnchoredCanonicalCrossImage_iUnion_eq_core_iUnion
    (μ : Measure Plane)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (hboundary : ∀ k,
      μ (affineCanonicalBoundaryRemainder hnonescape hne k) = 0)
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (f : Plane → β) :
    ∫ x, (⋃ p : ℕ × ℕ,
      affineAnchoredCanonicalCrossImage A hnonescape hne p).indicator f x ∂μ =
      ∫ x, (⋃ p : ℕ × ℕ,
      affineAnchoredCanonicalCoreCrossImage A hnonescape hne p).indicator f x ∂μ := by
  apply integral_congr_ae
  have hae :=
    VPSP.N1AffineCoreBoundaryGlobalUnionNull20260926.ae_eq_affineAnchoredCanonicalCrossImage_iUnion_affineAnchoredCanonicalCoreCrossImage_iUnion
      μ A hnonescape hne hboundary
  filter_upwards [hae] with x hx
  by_cases hcanon : x ∈ (⋃ p : ℕ × ℕ,
      affineAnchoredCanonicalCrossImage A hnonescape hne p)
  · have hcore : x ∈ (⋃ p : ℕ × ℕ,
        affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) := hx.mp hcanon
    simp [Set.indicator, hcanon, hcore]
  · have hcore : x ∉ (⋃ p : ℕ × ℕ,
        affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) := by
      intro hcore
      exact hcanon (hx.mpr hcore)
    simp [Set.indicator, hcanon, hcore]

end
end VPSP.N1AffineCoreBoundaryGlobalIndicatorIntegral20260926

#print axioms VPSP.N1AffineCoreBoundaryGlobalIndicatorIntegral20260926.integral_indicator_affineAnchoredCanonicalCrossImage_iUnion_eq_core_iUnion
