import Research.NoiseSelectedRectification.N1AffineCoreBoundaryCountableNull20260926
import Research.NoiseSelectedRectification.N1AffineCoreChildSubset20260926

/-!
# Global union nullity for affine core boundary removal

The countable pairwise boundary-removal nullity admits a global set-level
interface: the union of all canonical anchored cross-images differs from the
union of all safe-core cross-images by a null set.  This is only an a.e.
reassembly handoff; it does not assert coverage, COV, Hausdorff/coarea
transport, or a physical numerator identity.
-/
namespace VPSP.N1AffineCoreBoundaryGlobalUnionNull20260926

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
open VPSP.N1AffineCoreBoundaryIntersectionNull20260926
open VPSP.N1AffineCoreBoundaryCountableNull20260926
open VPSP.N1AffineCoreChildSubset20260926

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The union of all anchored canonical cross-images differs from the union of
safe-core cross-images only on the union of the pairwise discrepancies. -/
theorem affineAnchoredCanonicalCrossImage_iUnion_diff_core_iUnion_subset_discrepancy
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    (⋃ p : ℕ × ℕ, affineAnchoredCanonicalCrossImage A hnonescape hne p) \
        (⋃ p : ℕ × ℕ, affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) ⊆
      ⋃ p : ℕ × ℕ,
        (affineAnchoredCanonicalCrossImage A hnonescape hne p \
          affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) := by
  intro x hx
  rcases mem_iUnion.mp hx.1 with ⟨p, hxp⟩
  have hnotcore : x ∉ (⋃ q : ℕ × ℕ,
      affineAnchoredCanonicalCoreCrossImage A hnonescape hne q) := hx.2
  have hxdiff : x ∈ affineAnchoredCanonicalCrossImage A hnonescape hne p \
      affineAnchoredCanonicalCoreCrossImage A hnonescape hne p := by
    refine ⟨hxp, ?_⟩
    intro hcore
    exact hnotcore (mem_iUnion.mpr ⟨p, hcore⟩)
  exact mem_iUnion.mpr ⟨p, hxdiff⟩

/-- Under pairwise boundary-null hypotheses, the global cross-image union and
safe-core union differ by a null set. -/
theorem measure_affineAnchoredCanonicalCrossImage_iUnion_diff_core_iUnion_eq_zero
    (μ : Measure Plane)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (hboundary : ∀ k,
      μ (affineCanonicalBoundaryRemainder hnonescape hne k) = 0) :
    μ ((⋃ p : ℕ × ℕ,
      affineAnchoredCanonicalCrossImage A hnonescape hne p) \
      (⋃ p : ℕ × ℕ,
      affineAnchoredCanonicalCoreCrossImage A hnonescape hne p)) = 0 := by
  apply measure_mono_null
    (affineAnchoredCanonicalCrossImage_iUnion_diff_core_iUnion_subset_discrepancy
      A hnonescape hne)
  exact measure_iUnion_affineAnchoredCanonicalCrossImage_diff_core_eq_zero
    μ A hnonescape hne hboundary

/-- Under pairwise boundary-null hypotheses, the global anchored cross-image
union and safe-core union are equal almost everywhere. -/
theorem ae_eq_affineAnchoredCanonicalCrossImage_iUnion_affineAnchoredCanonicalCoreCrossImage_iUnion
    (μ : Measure Plane)
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (hboundary : ∀ k,
      μ (affineCanonicalBoundaryRemainder hnonescape hne k) = 0) :
    (⋃ p : ℕ × ℕ, affineAnchoredCanonicalCrossImage A hnonescape hne p) =ᵐ[μ]
      (⋃ p : ℕ × ℕ, affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) := by
  rw [ae_eq_set]
  constructor
  · exact measure_affineAnchoredCanonicalCrossImage_iUnion_diff_core_iUnion_eq_zero
      μ A hnonescape hne hboundary
  · have hempty :
        (⋃ p : ℕ × ℕ, affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) \
            (⋃ p : ℕ × ℕ, affineAnchoredCanonicalCrossImage A hnonescape hne p) = ∅ := by
      ext x
      constructor
      · intro hx
        rcases mem_iUnion.mp hx.1 with ⟨p, hxp⟩
        exact (hx.2 (mem_iUnion.mpr ⟨p,
          affineAnchoredCanonicalCoreCrossImage_subset_affineAnchoredCanonicalCrossImage
            A hnonescape hne p hxp⟩)).elim
      · simp
    rw [hempty]
    simp

end
end VPSP.N1AffineCoreBoundaryGlobalUnionNull20260926

#print axioms VPSP.N1AffineCoreBoundaryGlobalUnionNull20260926.affineAnchoredCanonicalCrossImage_iUnion_diff_core_iUnion_subset_discrepancy
#print axioms VPSP.N1AffineCoreBoundaryGlobalUnionNull20260926.measure_affineAnchoredCanonicalCrossImage_iUnion_diff_core_iUnion_eq_zero
#print axioms VPSP.N1AffineCoreBoundaryGlobalUnionNull20260926.ae_eq_affineAnchoredCanonicalCrossImage_iUnion_affineAnchoredCanonicalCoreCrossImage_iUnion
