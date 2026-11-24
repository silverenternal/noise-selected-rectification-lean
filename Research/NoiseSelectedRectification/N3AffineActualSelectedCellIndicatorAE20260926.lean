import Research.NoiseSelectedRectification.N1AffineSourceSphereFinite20260926
import Research.NoiseSelectedRectification.N3FixedCellIndicatorStability20260926
import Research.NoiseSelectedRectification.N2AffineGlobalPhysicalProductDensity20260926

/-! Almost-everywhere moving-indicator stability for each literal affine
selected cell in the common global physical normal × tangent coordinate. -/

namespace VPSP.N3AffineActualSelectedCellIndicatorAE20260926

open Set Filter Topology MeasureTheory
open VPSP.P2NSRSFibreSkeleton
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineGlobalProductWithLpEquiv20260924
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.N2AffineSelectedGlobalCoordinateAllocation20260926
open VPSP.N1AffineSourceSphereFinite20260926
open VPSP.N3FixedCellIndicatorStability20260926

noncomputable section

theorem affineSelectedGlobalCell_eq_linearImage
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    affineSelectedGlobalCell hnonescape hne n =
      affineGlobalProductLinearEquiv ''
        nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility
          affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n := by
  unfold affineSelectedGlobalCell
  exact congrArg (fun f : NSRSAmbient 2 → ℝ × ℝ =>
    f '' nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)
    (funext fun z => (affineGlobalProductLinearEquiv_apply z).symm)

/-- In the exact physical global image, all but finitely many tangent
coordinates have stable selected-cell membership along every fixed rescaled
normal ray. -/
theorem ae_affine_actualSelectedCell_normalRay_stable
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) :
    ∀ᵐ t : ℝ ∂volume, ∀ u : ℝ,
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        ((epsilon * u, t) ∈ affineSelectedGlobalCell hnonescape hne n ↔
          (0, t) ∈ affineSelectedGlobalCell hnonescape hne n) := by
  let C := affineSelectedGlobalCell hnonescape hne n
  have hnull : (volume : Measure ℝ) {t : ℝ | (0, t) ∈ frontier C} = 0 := by
    change (volume : Measure ℝ) {t : ℝ | (0, t) ∈
      frontier (affineSelectedGlobalCell hnonescape hne n)} = 0
    rw [affineSelectedGlobalCell_eq_linearImage]
    exact volume_affine_actual_selectedCell_globalProduct_frontier_zeroTrace_eq_zero
      hnonescape hne n
  have hgood : ∀ᵐ t : ℝ ∂volume, (0, t) ∉ frontier C := by
    rw [ae_iff]
    simpa only [Set.compl_setOf, not_not] using hnull
  filter_upwards [hgood] with t ht
  intro u
  have h := eventually_normalRay_mem_iff_zero_mem C 0 t u ht
  simpa only [zero_add, smul_eq_mul] using h

end
end VPSP.N3AffineActualSelectedCellIndicatorAE20260926

#print axioms VPSP.N3AffineActualSelectedCellIndicatorAE20260926.ae_affine_actualSelectedCell_normalRay_stable
