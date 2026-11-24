import Research.NoiseSelectedRectification.N2CommonFrameCompactCoreFiniteTube20260926
import Research.NoiseSelectedRectification.N2AffineSelectedGlobalCoordinateAllocation20260926
import Research.NoiseSelectedRectification.N1AffineActualPosteriorProductFactorization20260924
import Research.NoiseSelectedRectification.N2DisjointifyFiniteSourceHead20260926
import Research.NoiseSelectedRectification.N2CommonFrameFiniteHeadProductTail20260926

/-!
The actual noncomputably enumerated affine raw sources contain a finite
uniform-normal tube over every compact physical tangent core. The finite head
is a head of raw sources; promotion to selected-cell head uses least-index
disjointification and is a separate step.
-/

namespace VPSP.N2AffineSelectedCompactCoreSourceTube20260926

open Set MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion VPSP.P2NSRSCountableOwnershipCover
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924
open VPSP.N1AffineActualPosteriorProductFactorization20260924
open VPSP.N2CommonFrameCompactCoreFiniteTube20260926
open VPSP.N2DisjointifyFiniteSourceHead20260926
open VPSP.N2CommonFrameFiniteHeadProductTail20260926

noncomputable section

/-- Raw source `n`, transported to the single affine normal/tangent frame. -/
def affineSelectedGlobalRawSource
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (n : ℕ) : Set (ℝ × ℝ) :=
  affineSheetGlobalProductCoordinateInv ⁻¹'
    nearLevelCanonicalAllocationSource affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n

/-- The true affine raw-source enumeration finitely covers a uniform normal
tube over any compact subset of the physical tangent line. -/
theorem exists_finite_affine_source_head_uniform_normal_tube
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (K : Set ℝ) (hK : IsCompact K) :
    ∃ head : Finset ℕ, ∃ δ : ℝ, 0 < δ ∧
      (Metric.ball (0 : ℝ) δ) ×ˢ K ⊆
        ⋃ n ∈ head, affineSelectedGlobalRawSource hnonescape hne n := by
  let U := affineSelectedGlobalRawSource hnonescape hne
  have hopen : ∀ n, IsOpen (U n) := by
    intro n
    exact (isOpen_nearLevelCanonicalSource affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape
      (nearLevelCanonicalAllocationCenters affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n)).preimage
      continuous_affineSheetGlobalProductCoordinateInv
  have hcover : ({(0 : ℝ)} : Set ℝ) ×ˢ K ⊆ ⋃ n, U n := by
    rintro ⟨a, t⟩ ⟨ha, ht⟩
    have ha' : a = 0 := by simpa using ha
    subst a
    have hzero : affineSheetGlobalProductCoordinateInv (0, t) ∈
        affineSheetNSRSSkeleton.zeroFibre := by
      change affineSheetNSRSSkeleton.residual
        (affineSheetGlobalProductCoordinateInv (0, t)) = 0
      rw [affineSheet_residual_globalInv]
      ext i
      fin_cases i
      simp [VPSP.P2NSRSPositiveWitnessOwnership.scalarToLine]
    have hregion := zeroFibre_subset_nearLevelCanonicalAllocatedRegion
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne hzero
    rcases Set.mem_iUnion.mp hregion with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, hn.1⟩
  exact exists_finite_head_uniform_normal_tube U hopen K hK 0 hcover

/-- The finite raw-source tube is absorbed by an initial finite head of the
actual least-index selected physical cells. -/
theorem exists_initial_affine_selected_head_uniform_normal_tube
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (K : Set ℝ) (hK : IsCompact K) :
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      (Metric.ball (0 : ℝ) δ) ×ˢ K ⊆
        ⋃ n ∈ Finset.range N,
          VPSP.N2AffineSelectedGlobalCoordinateAllocation20260926.affineSelectedGlobalCell
            hnonescape hne n := by
  obtain ⟨head, δ, hδ, htube⟩ :=
    exists_finite_affine_source_head_uniform_normal_tube hnonescape hne K hK
  let V := nearLevelCanonicalAllocationSource affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
  refine ⟨head.sup id + 1, δ, hδ, ?_⟩
  intro p hp
  have hraw : p ∈ ⋃ n ∈ head, affineSelectedGlobalRawSource hnonescape hne n := htube hp
  have hrawPhysical : affineSheetGlobalProductCoordinateInv p ∈ ⋃ n ∈ head, V n := by
    simpa only [V, affineSelectedGlobalRawSource, Set.mem_iUnion, Set.mem_preimage] using hraw
  have hselected := finite_source_head_subset_selected_prefix V head hrawPhysical
  rcases Set.mem_iUnion.mp hselected with ⟨n, hn⟩
  rcases Set.mem_iUnion.mp hn with ⟨hnrange, hncell⟩
  refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hnrange, ?_⟩⟩
  exact ⟨affineSheetGlobalProductCoordinateInv p,
    (show affineSheetGlobalProductCoordinateInv p ∈
      nearLevelCanonicalAllocatedCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne n from hncell),
    affineSheetGlobalProductCoordinate_right_inv p⟩

/-- For any product measure in the common affine frame, a chosen finite
selected head confines every later actual cell to the normal/tangent tails. -/
theorem exists_initial_affine_selected_head_product_tail_bound
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (K : Set ℝ) (hK : IsCompact K)
    (μ ν : Measure ℝ) [SFinite ν] :
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      (μ.prod ν)
        (⋃ n ≥ N,
          VPSP.N2AffineSelectedGlobalCoordinateAllocation20260926.affineSelectedGlobalCell
            hnonescape hne n) ≤
        μ (Metric.ball (0 : ℝ) δ)ᶜ * ν Set.univ + μ Set.univ * ν Kᶜ := by
  obtain ⟨N, δ, hδ, htube⟩ :=
    exists_initial_affine_selected_head_uniform_normal_tube hnonescape hne K hK
  refine ⟨N, δ, hδ, ?_⟩
  exact measure_later_cells_le_product_tails μ ν
    (VPSP.N2AffineSelectedGlobalCoordinateAllocation20260926.affineSelectedGlobalCell
      hnonescape hne)
    (VPSP.N2AffineSelectedGlobalCoordinateAllocation20260926.pairwiseDisjoint_affineSelectedGlobalCell
      hnonescape hne)
    N (Metric.ball 0 δ) K htube

end
end VPSP.N2AffineSelectedCompactCoreSourceTube20260926

#print axioms VPSP.N2AffineSelectedCompactCoreSourceTube20260926.exists_finite_affine_source_head_uniform_normal_tube
#print axioms VPSP.N2AffineSelectedCompactCoreSourceTube20260926.exists_initial_affine_selected_head_uniform_normal_tube
#print axioms VPSP.N2AffineSelectedCompactCoreSourceTube20260926.exists_initial_affine_selected_head_product_tail_bound
