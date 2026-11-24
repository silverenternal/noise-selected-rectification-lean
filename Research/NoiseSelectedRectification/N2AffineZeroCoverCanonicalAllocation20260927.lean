import Research.NoiseSelectedRectification.N2AffineCanonicalCompactCoreWithoutNonescape20260927
import Research.NoiseSelectedRectification.P2NSRSGlobalPhysicalCover
import Research.NoiseSelectedRectification.N2DisjointifyFiniteSourceHead20260926

/-! Independent least-index allocation of original zero-fibre canonical
Euclidean source balls; no near-level nonescape witness is used. -/

namespace VPSP.N2AffineZeroCoverCanonicalAllocation20260927

open Set Metric MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSGlobalPhysicalCover
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924
open VPSP.N1AffineActualPosteriorProductFactorization20260924

noncomputable section

theorem affineZeroFibre_nonempty :
    affineSheetNSRSSkeleton.zeroFibre.Nonempty := by
  refine ⟨affineSheetGlobalProductCoordinateInv (0, 0), ?_⟩
  change affineSheetNSRSSkeleton.residual
    (affineSheetGlobalProductCoordinateInv (0, 0)) = 0
  rw [affineSheet_residual_globalInv]
  ext j
  fin_cases j
  simp [VPSP.P2NSRSPositiveWitnessOwnership.scalarToLine]

/-- The original selected source enumeration from `P2NSRSGlobalPhysicalCover`,
transported to the common physical frame. -/
def affineZeroCoverSource (n : ℕ) : Set (ℝ × ℝ) :=
  affineSheetGlobalProductCoordinateInv ⁻¹'
    globalCanonicalAllocationSource affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership affineZeroFibre_nonempty n

/-- Its original least-index disjointified physical cell. This is deliberately
distinct from `nearLevelCanonicalAllocatedCell`. -/
def affineZeroCoverCell (n : ℕ) : Set (ℝ × ℝ) :=
  affineSheetGlobalProductCoordinateInv ⁻¹'
    globalCanonicalAllocatedCell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership affineZeroFibre_nonempty n

theorem affineZeroCoverCell_eq_disjointify (n : ℕ) :
    affineZeroCoverCell n = disjointifyCover affineZeroCoverSource n := by
  ext p
  simp only [affineZeroCoverCell, affineZeroCoverSource,
    globalCanonicalAllocatedCell, disjointifyCover, Set.mem_preimage,
    Set.mem_sdiff, Set.mem_iUnion]

theorem isOpen_affineZeroCoverSource (n : ℕ) : IsOpen (affineZeroCoverSource n) := by
  exact (zeroFibreCanonicalSource_isOpen affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership
    (globalCanonicalAllocationCenters affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership affineZeroFibre_nonempty n)).preimage
      continuous_affineSheetGlobalProductCoordinateInv

theorem affineZeroCover_zeroLine_covered :
    ({(0 : ℝ)} : Set ℝ) ×ˢ Set.univ ⊆ ⋃ n, affineZeroCoverSource n := by
  rintro ⟨a, t⟩ ⟨ha, _⟩
  have ha' : a = 0 := by simpa using ha
  subst a
  have hzero : affineSheetGlobalProductCoordinateInv (0, t) ∈
      affineSheetNSRSSkeleton.zeroFibre := by
    change affineSheetNSRSSkeleton.residual
      (affineSheetGlobalProductCoordinateInv (0, t)) = 0
    rw [affineSheet_residual_globalInv]
    ext j
    fin_cases j
    simp [VPSP.P2NSRSPositiveWitnessOwnership.scalarToLine]
  have halloc := zeroFibre_subset_globalCanonicalAllocatedRegion
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership affineZeroFibre_nonempty hzero
  rcases Set.mem_iUnion.mp halloc with ⟨n, hn⟩
  exact Set.mem_iUnion.mpr ⟨n, hn.1⟩

theorem pairwiseDisjoint_affineZeroCoverCell :
    Pairwise (Function.onFun Disjoint affineZeroCoverCell) := by
  have hfun : affineZeroCoverCell = disjointifyCover affineZeroCoverSource := by
    funext n
    exact affineZeroCoverCell_eq_disjointify n
  rw [hfun]
  exact pairwiseDisjoint_disjointifyCover affineZeroCoverSource

theorem measurableSet_affineZeroCoverCell (n : ℕ) :
    MeasurableSet (affineZeroCoverCell n) := by
  rw [affineZeroCoverCell_eq_disjointify]
  exact measurableSet_disjointifyCover affineZeroCoverSource
    (fun k => (isOpen_affineZeroCoverSource k).measurableSet) n

end
end VPSP.N2AffineZeroCoverCanonicalAllocation20260927

#print axioms VPSP.N2AffineZeroCoverCanonicalAllocation20260927.affineZeroCoverCell_eq_disjointify
#print axioms VPSP.N2AffineZeroCoverCanonicalAllocation20260927.affineZeroCover_zeroLine_covered
#print axioms VPSP.N2AffineZeroCoverCanonicalAllocation20260927.pairwiseDisjoint_affineZeroCoverCell
