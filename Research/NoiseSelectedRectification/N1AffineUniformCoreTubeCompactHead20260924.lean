import Research.NoiseSelectedRectification.N1AffineCountableC1LiveCoreTubeCover20260924
import Research.NoiseSelectedRectification.N1AffineHorizontalGaussianTransport20260924
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Epsilon-independent affine core tubes and compact-head thickness

The geometric C1 refinement and its compact chart sandwich do not depend on
the Gaussian prior or on the positive noise parameter.  This file chooses
that geometry first, extracts a countable open cover of one safe core, and
only afterwards instantiates exact live COV for arbitrary `prior, epsilon`.

The final result is deliberately conditional on literal compact containment
in the open candidate union.  The safe cores cover the zero fibre only almost
everywhere, so no setwise coverage of an arbitrary closed tangent segment is
asserted here.
-/

namespace VPSP.N1AffineUniformCoreTubeCompactHead20260924

open Set Metric Topology MeasureTheory
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
open VPSP.N1AffineCountableCorePhysicalTubeCover20260924
open VPSP.N1AffineAllChildLiveMeasureCOV20260924
open VPSP.N1AffinePairC1ExactLiveCOVClosure20260924
open VPSP.N1AffineHorizontalGaussianTransport20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- Geometry selected before a prior or noise scale is supplied. -/
structure AffineCorePointUniformLiveTube
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (p : ℕ × ℕ)
    (x : affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) where
  tube : AffinePairC1AlignedNormalTubeCell A hnonescape hne p 0
  centre_eq_point : (tube.P.relativeCentre.center : Plane) = (x : Plane)
  compactContainment :
    ∃ K : Set (WithLp 2
      ((fderiv ℝ affineSheetNSRSSkeleton.forward
        (tube.P.R.A.allocation.anchored.center 0 : Plane)).toLinearMap.range ×
       (fderiv ℝ (derivativeRangeResidual affineSheetNSRSSkeleton.forward
        (tube.P.R.A.allocation.anchored.center 0 : Plane))
        (tube.P.R.A.allocation.anchored.center 0 : Plane)).toLinearMap.ker)),
      IsCompact K ∧
      euclideanRankSelectedProductChart affineSheetNSRSSkeleton.forward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (tube.P.R.A.allocation.anchored.center 0 : Plane) ''
        (affinePairAlignedNormalTubeCellToCOVData tube.P).cell ⊆ K ∧
      K ⊆ ball
        (euclideanRankSelectedProductCoordinate affineSheetNSRSSkeleton.forward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
          (tube.P.R.A.allocation.anchored.center 0 : Plane)
          (tube.P.R.A.allocation.anchored.center 0 : Plane)) tube.inverseRadius

/-- Every safe core point has a prior/noise-independent refined tube. -/
theorem exists_affineCorePointUniformLiveTube
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ}
    (x : affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) :
    Nonempty (AffineCorePointUniformLiveTube A hnonescape hne p x) := by
  let P := corePointPhysicalTube x
  obtain ⟨Q0, hR0, _hr0, _hcell0⟩ := exists_affinePairC1_refinement P
  obtain ⟨Q, hRQ, _hrQ, _hcellQ, K, hK, hchartK, hKball⟩ :=
    exists_affinePairC1_halfRadius_compactContainment Q0
  have hPcentre : (P.relativeCentre.center : Plane) = (x : Plane) := by
    rw [corePointPhysicalTube_relativeCentre x]
    rfl
  have hQcentre : (Q.P.relativeCentre.center : Plane) =
      (P.relativeCentre.center : Plane) := by
    calc
      (Q.P.relativeCentre.center : Plane) =
          (Q.P.R.A.allocation.anchored.center 0 : Plane) :=
            congrArg Subtype.val Q.P.centre_eq.symm
      _ = (Q0.P.R.A.allocation.anchored.center 0 : Plane) := by rw [hRQ]
      _ = (P.R.A.allocation.anchored.center 0 : Plane) := by rw [hR0]
      _ = (P.relativeCentre.center : Plane) :=
            congrArg Subtype.val P.centre_eq
  exact ⟨{
    tube := Q
    centre_eq_point := hQcentre.trans hPcentre
    compactContainment := ⟨K, hK, hchartK, hKball⟩ }⟩

/-- The fixed geometric tube has exact live COV for every compatible prior
and every positive noise scale. -/
theorem AffineCorePointUniformLiveTube.exactLiveCOV
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ}
    {x : affineAnchoredCanonicalCoreCrossImage A hnonescape hne p}
    (G : AffineCorePointUniformLiveTube A hnonescape hne p x)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    HasAffineAllChildMeasurableSubsetCOV
      (affinePairAlignedNormalTubeCellToCOVData G.tube.P) prior epsilon := by
  rcases G.compactContainment with ⟨K, hK, hchartK, hKball⟩
  apply (hasAffineAllChildMeasurableSubsetCOV_iff_map_eq
    (affinePairAlignedNormalTubeCellToCOVData G.tube.P) prior epsilon).mpr
  exact (affinePairC1_exact_live_measureCOV_of_compactContainment
    G.tube prior epsilon hepsilon K hK hchartK hKball).1

/-- A countable safe-core cover whose geometry is independent of prior and
noise. -/
structure AffinePairCountableUniformLiveTubeCover
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (p : ℕ × ℕ) where
  centre : ℕ → affineAnchoredCanonicalCoreCrossImage A hnonescape hne p
  geometry : ∀ n, AffineCorePointUniformLiveTube A hnonescape hne p (centre n)
  cover : affineAnchoredCanonicalCoreCrossImage A hnonescape hne p ⊆
    ⋃ n, affinePairAlignedNormalTubeCell (geometry n).tube.P

theorem exists_affinePairCountableUniformLiveTubeCover
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ}
    (hp : (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p).Nonempty) :
    Nonempty (AffinePairCountableUniformLiveTubeCover A hnonescape hne p) := by
  let core := affineAnchoredCanonicalCoreCrossImage A hnonescape hne p
  let G : ∀ x : core, AffineCorePointUniformLiveTube A hnonescape hne p x :=
    fun x => Classical.choice (exists_affineCorePointUniformLiveTube x)
  let U : core → Set Plane := fun x => affinePairAlignedNormalTubeCell (G x).tube.P
  letI : Nonempty core := ⟨⟨Classical.choose hp, Classical.choose_spec hp⟩⟩
  have hopen : ∀ x : core, IsOpen (U x) := fun x =>
    isOpen_affinePairAlignedNormalTubeCell (G x).tube.P
  have hcover : core ⊆ ⋃ x, U x := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    have hc := centre_mem_affinePairAlignedNormalTubeCell (G ⟨x, hx⟩).tube.P
    rw [(G ⟨x, hx⟩).centre_eq_point] at hc
    exact hc
  obtain ⟨f, hf⟩ :=
    (HereditarilyLindelofSpace.isLindelof core).indexed_countable_subcover
      U hopen hcover
  exact ⟨{
    centre := f
    geometry := fun n => G (f n)
    cover := by simpa only [core, U, G] using hf }⟩

/-- Literal open union of one fixed uniform geometric cover. -/
def AffinePairCountableUniformLiveTubeCover.candidateUnion
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ}
    (C : AffinePairCountableUniformLiveTubeCover A hnonescape hne p) : Set Plane :=
  ⋃ n, affinePairAlignedNormalTubeCell (C.geometry n).tube.P

theorem AffinePairCountableUniformLiveTubeCover.isOpen_candidateUnion
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ}
    (C : AffinePairCountableUniformLiveTubeCover A hnonescape hne p) :
    IsOpen C.candidateUnion := by
  apply isOpen_iUnion
  intro n
  exact isOpen_affinePairAlignedNormalTubeCell (C.geometry n).tube.P

/-- A compact subset literally covered by the refined candidates has one
positive ambient thickness contained in their union. -/
theorem AffinePairCountableUniformLiveTubeCover.exists_compactHead_thickening
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ}
    (C : AffinePairCountableUniformLiveTubeCover A hnonescape hne p)
    {head : Set Plane} (hcompact : IsCompact head)
    (hhead : head ⊆ C.candidateUnion) :
    ∃ delta : ℝ, 0 < delta ∧ thickening delta head ⊆ C.candidateUnion :=
  hcompact.exists_thickening_subset_open C.isOpen_candidateUnion hhead

/-- Ball-union form of the same genuine two-dimensional ambient tube. -/
theorem AffinePairCountableUniformLiveTubeCover.exists_compactHead_ballTube
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ}
    (C : AffinePairCountableUniformLiveTubeCover A hnonescape hne p)
    {head : Set Plane} (hcompact : IsCompact head)
    (hhead : head ⊆ C.candidateUnion) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ z ∈ head, ball z delta ⊆ C.candidateUnion := by
  obtain ⟨delta, hdelta, htube⟩ := C.exists_compactHead_thickening hcompact hhead
  refine ⟨delta, hdelta, ?_⟩
  intro z hz
  exact (ball_subset_thickening hz delta).trans htube

/-- A bounded horizontal tangent head is compact.  To obtain a positive
ambient band around it one still needs literal containment in the candidate
union; a.e. coverage of the zero fibre is insufficient. -/
theorem isCompact_affineHorizontalTangentHead (R : ℝ) :
    IsCompact (affineSheetHorizontalParam '' Set.Icc (-R) R) :=
  isCompact_Icc.image affineSheetHorizontalParam_isometry.continuous

end
end VPSP.N1AffineUniformCoreTubeCompactHead20260924

#print axioms VPSP.N1AffineUniformCoreTubeCompactHead20260924.AffineCorePointUniformLiveTube.exactLiveCOV
#print axioms VPSP.N1AffineUniformCoreTubeCompactHead20260924.exists_affinePairCountableUniformLiveTubeCover
#print axioms VPSP.N1AffineUniformCoreTubeCompactHead20260924.AffinePairCountableUniformLiveTubeCover.exists_compactHead_thickening
#print axioms VPSP.N1AffineUniformCoreTubeCompactHead20260924.AffinePairCountableUniformLiveTubeCover.exists_compactHead_ballTube
