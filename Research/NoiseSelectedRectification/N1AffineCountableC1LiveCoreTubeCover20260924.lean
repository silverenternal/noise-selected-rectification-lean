import Research.NoiseSelectedRectification.N1AffinePairC1ExactLiveCOVClosure20260924
import Research.NoiseSelectedRectification.N1AffineCountableCorePhysicalTubeCover20260924
import Mathlib.Topology.Compactness.Lindelof

/-!
# Countable affine core tubes selected only after exact live-COV refinement

The earlier countable physical-tube cover first applied Lindelof to the raw
positive-radius tubes.  Refining those already selected tubes afterwards to
obtain inverse agreement and exact live COV can destroy the cover.

This module reverses those two operations.  At every point of a safe
old-row/new-child core cross-image it first constructs a raw tube centred at
that point, applies `exists_affinePair_refinement_exact_live_measureCOV`, and
proves that the refined tube is still centred at the same point.  Only this
refined open family is passed to Lindelof.  Consequently each selected term
simultaneously carries

* coverage of the original safe core;
* the exact all-child measurable-subset COV on its literal cell; and
* the unchanged external canonical child `p.2` in its area certificate.

No post-extraction shrinking occurs in this construction.
-/

namespace VPSP.N1AffineCountableC1LiveCoreTubeCover20260924

open Set Topology MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSameCrossImageAreaCertificate20260924
open VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
open VPSP.N1AffineSetwiseRelativeInteriorCoreCoverObstruction20260924
open VPSP.N1AffineAllChildLiveMeasureCOV20260924
open VPSP.N1AffinePairC1ExactLiveCOVClosure20260924
open VPSP.N1AffineCountableCorePhysicalTubeCover20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- A refined tube attached to one literal core point.  The equality of
centres is recorded explicitly, since it is the fact which keeps the
pointwise family a cover after the live-COV refinement. -/
structure AffineCorePointExactLiveTube
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (p : ℕ × ℕ)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (x : affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) where
  tube : AffinePairAlignedNormalTubeCell A hnonescape hne p 0
  centre_eq_point : (tube.relativeCentre.center : Plane) = (x : Plane)
  exact_live_COV : HasAffineAllChildMeasurableSubsetCOV
    (affinePairAlignedNormalTubeCellToCOVData tube) prior epsilon

/-- Refinement preserves the retained allocation.  Since both the raw and
refined tubes identify their relative centre with label zero of that same
allocation, the refined tube remains centred at the original core point. -/
theorem exists_affineCorePointExactLiveTube
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (x : affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) :
    Nonempty (AffineCorePointExactLiveTube A hnonescape hne p prior epsilon x) := by
  let P := corePointPhysicalTube x
  obtain ⟨Q, hR, _hradius, _hcell, hCOV⟩ :=
    exists_affinePair_refinement_exact_live_measureCOV P prior epsilon hepsilon
  have hPcentre : (P.relativeCentre.center : Plane) = (x : Plane) := by
    rw [corePointPhysicalTube_relativeCentre x]
    rfl
  have hQcentre : (Q.relativeCentre.center : Plane) =
      (P.relativeCentre.center : Plane) := by
    calc
      (Q.relativeCentre.center : Plane) =
          (Q.R.A.allocation.anchored.center 0 : Plane) := by
            exact congrArg Subtype.val Q.centre_eq.symm
      _ = (P.R.A.allocation.anchored.center 0 : Plane) := by rw [hR]
      _ = (P.relativeCentre.center : Plane) := by
            exact congrArg Subtype.val P.centre_eq
  refine ⟨{
    tube := Q
    centre_eq_point := hQcentre.trans hPcentre
    exact_live_COV := ?_ }⟩
  exact (hasAffineAllChildMeasurableSubsetCOV_iff_map_eq
    (affinePairAlignedNormalTubeCellToCOVData Q) prior epsilon).mpr hCOV.1

/-- Canonical pointwise refined tube.  It is chosen before any countable
subcover is extracted. -/
def affineCorePointExactLiveTube
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (x : affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) :
    AffineCorePointExactLiveTube A hnonescape hne p prior epsilon x :=
  Classical.choice (exists_affineCorePointExactLiveTube prior hepsilon x)

/-- The original core point belongs to its already-refined live-COV tube. -/
theorem corePoint_mem_exactLiveTube
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (x : affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) :
    (x : Plane) ∈ affinePairAlignedNormalTubeCell
      (affineCorePointExactLiveTube prior hepsilon x).tube := by
  have hcentre := centre_mem_affinePairAlignedNormalTubeCell
    (affineCorePointExactLiveTube prior hepsilon x).tube
  rw [(affineCorePointExactLiveTube prior hepsilon x).centre_eq_point] at hcentre
  exact hcentre

/-- A sequential cover obtained from the already-refined open tubes. -/
structure AffinePairCountableExactLiveTubeCover
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (p : ℕ × ℕ)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) where
  tube : ℕ → AffinePairAlignedNormalTubeCell A hnonescape hne p 0
  centre_mem_coreCrossImage : ∀ n,
    ((tube n).relativeCentre.center : Plane) ∈
      affineAnchoredCanonicalCoreCrossImage A hnonescape hne p
  cover : affineAnchoredCanonicalCoreCrossImage A hnonescape hne p ⊆
    ⋃ n, affinePairAlignedNormalTubeCell (tube n)
  exact_live_COV : ∀ n, HasAffineAllChildMeasurableSubsetCOV
    (affinePairAlignedNormalTubeCellToCOVData (tube n)) prior epsilon

/-- Lindelof is applied only after every pointwise tube has exact live COV.
Thus every selected member still contains the point which indexed it. -/
theorem exists_affinePairCountableExactLiveTubeCover
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hp : (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p).Nonempty) :
    Nonempty (AffinePairCountableExactLiveTubeCover
      A hnonescape hne p prior epsilon) := by
  let core := affineAnchoredCanonicalCoreCrossImage A hnonescape hne p
  let T : core → AffinePairAlignedNormalTubeCell A hnonescape hne p 0 :=
    fun x => (affineCorePointExactLiveTube prior hepsilon x).tube
  let U : core → Set Plane := fun x => affinePairAlignedNormalTubeCell (T x)
  letI : Nonempty core := by
    rcases hp with ⟨x, hx⟩
    exact ⟨⟨x, hx⟩⟩
  have hopen : ∀ x : core, IsOpen (U x) := fun x =>
    isOpen_affinePairAlignedNormalTubeCell (T x)
  have hcover : core ⊆ ⋃ x, U x := by
    intro x hx
    exact Set.mem_iUnion.mpr
      ⟨⟨x, hx⟩, corePoint_mem_exactLiveTube prior hepsilon ⟨x, hx⟩⟩
  obtain ⟨f, hf⟩ :=
    (HereditarilyLindelofSpace.isLindelof core).indexed_countable_subcover
      U hopen hcover
  exact ⟨{
    tube := fun n => T (f n)
    centre_mem_coreCrossImage := by
      intro n
      rw [(affineCorePointExactLiveTube prior hepsilon (f n)).centre_eq_point]
      exact (f n).property
    cover := by simpa only [core, U, T] using hf
    exact_live_COV := fun n =>
      (affineCorePointExactLiveTube prior hepsilon (f n)).exact_live_COV }⟩

/-- Canonical refined sequential cover of an active pair. -/
def affinePairCountableExactLiveTubeCover
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    (p : ℕ × ℕ)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hp : (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p).Nonempty) :
    AffinePairCountableExactLiveTubeCover A hnonescape hne p prior epsilon :=
  Classical.choice
    (exists_affinePairCountableExactLiveTubeCover prior hepsilon hp)

/-- Global countable index, retaining old row, external child, and the local
number chosen only after live-COV refinement. -/
abbrev AffineC1LiveCoreTubeTripleIndex := (ℕ × ℕ) × ℕ

/-- Literal refined candidate family.  Inactive pair rows contribute the
empty set, while every active term is an exact-live-COV cell. -/
def affineC1LiveCoreTubeTripleCandidate
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (t : AffineC1LiveCoreTubeTripleIndex) : Set Plane := by
  classical
  exact if hp :
      (affineAnchoredCanonicalCoreCrossImage A hnonescape hne t.1).Nonempty then
    affinePairAlignedNormalTubeCell
      ((affinePairCountableExactLiveTubeCover t.1 prior hepsilon hp).tube t.2)
  else ∅

/-- The literal live-COV view at one active refined triple. -/
def activeAffineC1LiveCoreTubeCOVData
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (p : ℕ × ℕ)
    (hp : (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p).Nonempty)
    (n : ℕ) : AffineAlignedNormalTubeCOVData 0 :=
  affinePairAlignedNormalTubeCellToCOVData
    ((affinePairCountableExactLiveTubeCover p prior hepsilon hp).tube n)

/-- Active-COV interface matching the refined triple family. -/
def HasAffineC1LiveCoreTubeActiveCOV
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) : Prop :=
  ∀ (p : ℕ × ℕ)
    (hp : (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p).Nonempty)
    (n : ℕ),
    HasAffineAllChildMeasurableSubsetCOV
      (activeAffineC1LiveCoreTubeCOVData prior hepsilon p hp n) prior epsilon

/-- Unlike the old post-shrinking interface, the active COV obligation is
closed by construction. -/
theorem hasAffineC1LiveCoreTubeActiveCOV
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    HasAffineC1LiveCoreTubeActiveCOV
      A hnonescape hne prior epsilon hepsilon := by
  intro p hp n
  exact (affinePairCountableExactLiveTubeCover p prior hepsilon hp).exact_live_COV n

/-- The safe core cross-images are covered by the same countable triple
family whose active terms satisfy exact live COV. -/
theorem iUnion_coreCrossImage_subset_iUnion_C1LiveTripleCandidate
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (⋃ p, affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) ⊆
      ⋃ t : AffineC1LiveCoreTubeTripleIndex,
        affineC1LiveCoreTubeTripleCandidate (A := A)
          (hnonescape := hnonescape) (hne := hne) prior hepsilon t := by
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨p, hxp⟩
  let hp : (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p).Nonempty :=
    ⟨x, hxp⟩
  have hcovered :=
    (affinePairCountableExactLiveTubeCover p prior hepsilon hp).cover hxp
  rcases Set.mem_iUnion.mp hcovered with ⟨n, hxn⟩
  refine Set.mem_iUnion.mpr ⟨(p, n), ?_⟩
  simp only [affineC1LiveCoreTubeTripleCandidate, dif_pos hp]
  exact hxn

/-- Each selected active term keeps the exact external child `p.2`; the
live-COV refinement uses `AffineSameCrossImageAreaCertificate.mono` and does
not relabel the child. -/
theorem active_C1Live_triple_has_literal_child_areaCertificate
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (p : ℕ × ℕ)
    (hp : (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p).Nonempty)
    (n : ℕ) :
    let P := (affinePairCountableExactLiveTubeCover p prior hepsilon hp).tube n
    (P.relativeCentre.center : Plane) ∈
        affineAnchoredCanonicalCoreCrossImage A hnonescape hne p ∧
      0 < P.squareRadius ∧
      AffineSameCrossImageAreaCertificate P.R.A hnonescape hne
        (affinePairAlignedNormalTubeCell P) 0 p.2 ∧
      HasAffineAllChildMeasurableSubsetCOV
        (affinePairAlignedNormalTubeCellToCOVData P) prior epsilon := by
  dsimp only
  exact ⟨
    (affinePairCountableExactLiveTubeCover p prior hepsilon hp).centre_mem_coreCrossImage n,
    ((affinePairCountableExactLiveTubeCover p prior hepsilon hp).tube n).window.criterion.square_radius_pos,
    ((affinePairCountableExactLiveTubeCover p prior hepsilon hp).tube n).areaCertificate,
    (affinePairCountableExactLiveTubeCover p prior hepsilon hp).exact_live_COV n⟩

end
end VPSP.N1AffineCountableC1LiveCoreTubeCover20260924

#print axioms VPSP.N1AffineCountableC1LiveCoreTubeCover20260924.exists_affineCorePointExactLiveTube
#print axioms VPSP.N1AffineCountableC1LiveCoreTubeCover20260924.exists_affinePairCountableExactLiveTubeCover
#print axioms VPSP.N1AffineCountableC1LiveCoreTubeCover20260924.hasAffineC1LiveCoreTubeActiveCOV
#print axioms VPSP.N1AffineCountableC1LiveCoreTubeCover20260924.iUnion_coreCrossImage_subset_iUnion_C1LiveTripleCandidate
#print axioms VPSP.N1AffineCountableC1LiveCoreTubeCover20260924.active_C1Live_triple_has_literal_child_areaCertificate
