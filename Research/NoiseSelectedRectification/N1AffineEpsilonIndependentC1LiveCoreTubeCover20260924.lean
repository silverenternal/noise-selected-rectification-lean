import Research.NoiseSelectedRectification.N1AffineCountableC1LiveCoreTubeCover20260924

/-!
# Epsilon-independent refined affine core tubes

The geometric refinement and compact-containment steps do not depend on the
noise scale.  This file performs both choices before introducing `epsilon`.
The resulting literal square therefore has exact live COV simultaneously for
every positive noise scale.

This removes the moving-candidate issue from the current countable refined
cover.  Its coverage statement is still exactly the safe zero-fibre core
cross-image; no statement here promotes that cover to the two-dimensional
`nearLevelCanonicalAllocatedRegion`.
-/

namespace VPSP.N1AffineEpsilonIndependentC1LiveCoreTubeCover20260924

open Set Topology MeasureTheory Metric
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1CleanStratumLocalGeometry
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
open VPSP.N1AffineSetwiseRelativeInteriorCoreCoverObstruction20260924
open VPSP.N1AffineCountableCorePhysicalTubeCover20260924
open VPSP.N1AffineAllChildLiveMeasureCOV20260924
open VPSP.N1AffinePairC1ExactLiveCOVClosure20260924

noncomputable section

set_option maxHeartbeats 1600000

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- A typed set-theoretic obstruction behind the near-level containment gap.
Even when an allocated cell and a refined candidate use the *same* centre and
the *same* local COV source, their two source-containment proofs do not imply
that the allocated cell lies in the candidate. -/
theorem common_localCOV_source_does_not_force_allocated_subset_candidate :
    ∃ (x r : ℝ) (allocated candidate : Set ℝ),
      allocated ⊆ Metric.ball x r ∧
      candidate ⊆ Metric.ball x r ∧
      ¬ allocated ⊆ candidate := by
  refine ⟨0, 2, Metric.ball 0 2, Metric.ball 0 1, Set.Subset.rfl, ?_, ?_⟩
  · exact Metric.ball_subset_ball (by norm_num)
  · intro hsub
    have hmem : (3 / 2 : ℝ) ∈ Metric.ball 0 2 := by
      norm_num [Metric.mem_ball, Real.dist_eq]
    have := hsub hmem
    norm_num [Metric.mem_ball, Real.dist_eq] at this

/-- A geometrically fixed refined tube with the compact sandwich needed to
derive live COV at every later positive noise scale. -/
structure AffinePairEpsilonIndependentLiveTube
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (p : ℕ × ℕ) where
  tube : AffinePairC1AlignedNormalTubeCell A hnonescape hne p 0
  compactWindow : Set (WithLp 2
    ((fderiv ℝ affineSheetNSRSSkeleton.forward
      (tube.P.R.A.allocation.anchored.center 0 : Plane)).toLinearMap.range ×
     (fderiv ℝ (derivativeRangeResidual affineSheetNSRSSkeleton.forward
      (tube.P.R.A.allocation.anchored.center 0 : Plane))
      (tube.P.R.A.allocation.anchored.center 0 : Plane)).toLinearMap.ker))
  compactWindow_compact : IsCompact compactWindow
  chartImage_subset_compactWindow :
    euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (tube.P.R.A.allocation.anchored.center 0 : Plane) ''
        (affinePairAlignedNormalTubeCellToCOVData tube.P).cell ⊆ compactWindow
  compactWindow_subset_inverseBall : compactWindow ⊆ ball
    (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
      (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
      (tube.P.R.A.allocation.anchored.center 0 : Plane)
      (tube.P.R.A.allocation.anchored.center 0 : Plane)) tube.inverseRadius

/-- The fixed geometric tube has exact subsetwise live COV for every positive
`epsilon`; the candidate set itself has no `epsilon` argument. -/
theorem AffinePairEpsilonIndependentLiveTube.exact_live_COV
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ}
    (T : AffinePairEpsilonIndependentLiveTube A hnonescape hne p)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    HasAffineAllChildMeasurableSubsetCOV
      (affinePairAlignedNormalTubeCellToCOVData T.tube.P) prior epsilon := by
  apply (hasAffineAllChildMeasurableSubsetCOV_iff_map_eq
    (affinePairAlignedNormalTubeCellToCOVData T.tube.P) prior epsilon).mpr
  exact (affinePairC1_exact_live_measureCOV_of_compactContainment
    T.tube prior epsilon hepsilon T.compactWindow T.compactWindow_compact
    T.chartImage_subset_compactWindow T.compactWindow_subset_inverseBall).1

/-- At each safe-core point one can choose the complete geometric refinement
without mentioning a noise scale, while retaining that point as its centre. -/
theorem exists_epsilonIndependentLiveTube_at_corePoint
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ}
    (x : affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) :
    ∃ T : AffinePairEpsilonIndependentLiveTube A hnonescape hne p,
      (T.tube.P.relativeCentre.center : Plane) = (x : Plane) := by
  let P := corePointPhysicalTube x
  obtain ⟨Q0, hQ0R, _hQ0radius, _hQ0cell⟩ := exists_affinePairC1_refinement P
  obtain ⟨Q, hQR, _hQradius, _hQcell, K, hK, hchartK, hKball⟩ :=
    exists_affinePairC1_halfRadius_compactContainment Q0
  let T : AffinePairEpsilonIndependentLiveTube A hnonescape hne p := {
    tube := Q
    compactWindow := K
    compactWindow_compact := hK
    chartImage_subset_compactWindow := hchartK
    compactWindow_subset_inverseBall := hKball }
  refine ⟨T, ?_⟩
  calc
    (T.tube.P.relativeCentre.center : Plane) =
        (T.tube.P.R.A.allocation.anchored.center 0 : Plane) :=
      congrArg Subtype.val T.tube.P.centre_eq.symm
    _ = (Q0.P.R.A.allocation.anchored.center 0 : Plane) := by rw [hQR]
    _ = (P.R.A.allocation.anchored.center 0 : Plane) := by rw [hQ0R]
    _ = (P.relativeCentre.center : Plane) :=
      congrArg Subtype.val P.centre_eq
    _ = (x : Plane) := by
      rw [corePointPhysicalTube_relativeCentre x]
      rfl

/-- A countable cover selected from the already fixed geometric refinements.
All selected cells work for all later positive noise scales. -/
structure AffinePairCountableEpsilonIndependentLiveTubeCover
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (p : ℕ × ℕ) where
  tube : ℕ → AffinePairEpsilonIndependentLiveTube A hnonescape hne p
  centre_mem_coreCrossImage : ∀ n,
    ((tube n).tube.P.relativeCentre.center : Plane) ∈
      affineAnchoredCanonicalCoreCrossImage A hnonescape hne p
  cover : affineAnchoredCanonicalCoreCrossImage A hnonescape hne p ⊆
    ⋃ n, affinePairAlignedNormalTubeCell (tube n).tube.P
  exact_live_COV : ∀ n,
    ∀ {priorMeasure : Measure Plane}
      (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
      {epsilon : ℝ}, 0 < epsilon →
      HasAffineAllChildMeasurableSubsetCOV
        (affinePairAlignedNormalTubeCellToCOVData (tube n).tube.P) prior epsilon

theorem exists_affinePairCountableEpsilonIndependentLiveTubeCover
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ}
    (hp : (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p).Nonempty) :
    Nonempty (AffinePairCountableEpsilonIndependentLiveTubeCover
      A hnonescape hne p) := by
  let core := affineAnchoredCanonicalCoreCrossImage A hnonescape hne p
  let T : core → AffinePairEpsilonIndependentLiveTube A hnonescape hne p :=
    fun x => Classical.choose (exists_epsilonIndependentLiveTube_at_corePoint x)
  let U : core → Set Plane := fun x => affinePairAlignedNormalTubeCell (T x).tube.P
  letI : Nonempty core := by
    rcases hp with ⟨x, hx⟩
    exact ⟨⟨x, hx⟩⟩
  have hcentre : ∀ x : core,
      ((T x).tube.P.relativeCentre.center : Plane) = (x : Plane) := fun x =>
    Classical.choose_spec (exists_epsilonIndependentLiveTube_at_corePoint x)
  have hopen : ∀ x : core, IsOpen (U x) := fun x =>
    isOpen_affinePairAlignedNormalTubeCell (T x).tube.P
  have hcover : core ⊆ ⋃ x, U x := by
    intro x hx
    have hxmem := centre_mem_affinePairAlignedNormalTubeCell (T ⟨x, hx⟩).tube.P
    rw [hcentre ⟨x, hx⟩] at hxmem
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxmem⟩
  obtain ⟨f, hf⟩ :=
    (HereditarilyLindelofSpace.isLindelof core).indexed_countable_subcover
      U hopen hcover
  exact ⟨{
    tube := fun n => T (f n)
    centre_mem_coreCrossImage := fun n => by
      rw [hcentre (f n)]
      exact (f n).property
    cover := by simpa only [core, U, T] using hf
    exact_live_COV := by
      intro n priorMeasure prior epsilon hepsilon
      exact (T (f n)).exact_live_COV prior hepsilon }⟩

end
end VPSP.N1AffineEpsilonIndependentC1LiveCoreTubeCover20260924

#print axioms VPSP.N1AffineEpsilonIndependentC1LiveCoreTubeCover20260924.AffinePairEpsilonIndependentLiveTube.exact_live_COV
#print axioms VPSP.N1AffineEpsilonIndependentC1LiveCoreTubeCover20260924.common_localCOV_source_does_not_force_allocated_subset_candidate
#print axioms VPSP.N1AffineEpsilonIndependentC1LiveCoreTubeCover20260924.exists_epsilonIndependentLiveTube_at_corePoint
#print axioms VPSP.N1AffineEpsilonIndependentC1LiveCoreTubeCover20260924.exists_affinePairCountableEpsilonIndependentLiveTubeCover
