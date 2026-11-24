import Research.NoiseSelectedRectification.N1AffineSetwiseRelativeInteriorCoreCoverObstruction20260924
import Research.NoiseSelectedRectification.G2_2AffineExplicitRawCoordinateBridge20260924
import Mathlib.Topology.Compactness.Lindelof

/-!
# Countable positive-radius physical tubes on the affine safe cores

For a fixed old-row/new-child pair `p`, every point of the literal safe
core cross-image is a pair-specific relative-interior centre.  The existing
localization theorem then produces a positive selected square centred at
that same point and carrying an area certificate for the same literal child
`p.2`.  Second countability of the affine plane reduces this point-indexed
open cover to a sequence.

The global index is the literal triple `(old row, child, local number)`,
encoded as `(ℕ × ℕ) × ℕ`.  Empty pair cross-images contribute empty
candidates.  This file deliberately stops at the retained local area-COV
certificate.  The existing downstream C1/live-COV structures are specialized
to child zero, so an all-child C1/live-COV consumer remains a separate typed
middleware task.
-/

namespace VPSP.N1AffineCountableCorePhysicalTubeCover20260924

open Filter Set Topology MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineSelectedSquareAreaBallShrink20260924
open VPSP.G2_2AffineSameCrossImageAreaCertificate20260924
open VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
open VPSP.N1AffineSetwiseRelativeInteriorCoreCoverObstruction20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The literal physical selected square carried by an all-child local tube. -/
abbrev affinePairAlignedNormalTubeCell
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ} {q : ℕ}
    (P : AffinePairAlignedNormalTubeCell A hnonescape hne p q) : Set Plane :=
  affineSquareAmbientPullback
    (affineSheetGlobalProductCoordinate
      (P.R.A.allocation.anchored.center 0 : Plane)) P.squareRadius

/-- The selected square is an ambient open set. -/
theorem isOpen_affinePairAlignedNormalTubeCell
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ} {q : ℕ}
    (P : AffinePairAlignedNormalTubeCell A hnonescape hne p q) :
    IsOpen (affinePairAlignedNormalTubeCell P) := by
  apply (isOpen_Ioo.prod isOpen_Ioo).preimage
  exact continuous_affineSheetGlobalProductCoordinate

/-- The retained centre belongs to its positive-radius selected square. -/
theorem centre_mem_affinePairAlignedNormalTubeCell
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {p : ℕ × ℕ} {q : ℕ}
    (P : AffinePairAlignedNormalTubeCell A hnonescape hne p q) :
    (P.relativeCentre.center : Plane) ∈ affinePairAlignedNormalTubeCell P := by
  change affineSheetGlobalProductCoordinate (P.relativeCentre.center : Plane) ∈
    affineCoordinateSquare
      (affineSheetGlobalProductCoordinate
        (P.R.A.allocation.anchored.center 0 : Plane)) P.squareRadius
  rw [P.centre_eq]
  constructor <;> constructor <;>
    linarith [P.window.criterion.square_radius_pos]

/-- A version of the local producer which records that the output uses the
given centre, rather than merely returning an unlabelled inhabitant. -/
theorem exists_pairAlignedNormalTubeCell_with_relativeCentre
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} {p : ℕ × ℕ}
    (C : AffinePairRelativeInteriorCentre A hnonescape hne p) (q : ℕ) :
    ∃ P : AffinePairAlignedNormalTubeCell A hnonescape hne p q,
      P.relativeCentre = C := by
  rcases C.exists_pairSpecific_localIncidence q with
    ⟨R, hcentre, r, c, delta, H, harea⟩
  exact ⟨{
    relativeCentre := C
    R := R
    centre_eq := hcentre
    covRadius := r
    covShift := c
    squareRadius := delta
    window := H
    areaCertificate := harea }, rfl⟩

/-- The canonical strengthened centre attached to a point of one safe
old-row/new-child cross-image. -/
def relativeInteriorCentreAtCorePoint
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} {p : ℕ × ℕ}
    (x : affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) :
    AffinePairRelativeInteriorCentre A hnonescape hne p where
  center := ⟨x, x.property.2.2⟩
  center_mem_anchoredSliceImage := x.property.1
  child_mem_nhdsWithin :=
    affineCanonicalChild_mem_nhdsWithin_of_mem_relativeInteriorCore
      hnonescape hne p.2 x.property.2

/-- Choose one positive-radius physical tube at each literal core point. -/
def corePointPhysicalTube
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} {p : ℕ × ℕ}
    (x : affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) :
    AffinePairAlignedNormalTubeCell A hnonescape hne p 0 :=
  Classical.choose
    (exists_pairAlignedNormalTubeCell_with_relativeCentre
      (relativeInteriorCentreAtCorePoint x) 0)

theorem corePointPhysicalTube_relativeCentre
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} {p : ℕ × ℕ}
    (x : affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) :
    (corePointPhysicalTube x).relativeCentre =
      relativeInteriorCentreAtCorePoint x :=
  Classical.choose_spec
    (exists_pairAlignedNormalTubeCell_with_relativeCentre
      (relativeInteriorCentreAtCorePoint x) 0)

theorem corePoint_mem_physicalTube
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} {p : ℕ × ℕ}
    (x : affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) :
    (x : Plane) ∈ affinePairAlignedNormalTubeCell (corePointPhysicalTube x) := by
  have hmem := centre_mem_affinePairAlignedNormalTubeCell (corePointPhysicalTube x)
  rw [corePointPhysicalTube_relativeCentre x] at hmem
  exact hmem

/-- A sequential subcover for one nonempty literal pair cross-image.  Every
term retains its own centre and its same-`p.2` local area-COV certificate. -/
structure AffinePairCountablePhysicalTubeCover
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (p : ℕ × ℕ) where
  tube : ℕ → AffinePairAlignedNormalTubeCell A hnonescape hne p 0
  centre_mem_coreCrossImage : ∀ n,
    ((tube n).relativeCentre.center : Plane) ∈
      affineAnchoredCanonicalCoreCrossImage A hnonescape hne p
  cover : affineAnchoredCanonicalCoreCrossImage A hnonescape hne p ⊆
    ⋃ n, affinePairAlignedNormalTubeCell (tube n)

/-- Lindelöf reduction of the pointwise positive-radius family. -/
theorem exists_affinePairCountablePhysicalTubeCover
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} {p : ℕ × ℕ}
    (hp : (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p).Nonempty) :
    Nonempty (AffinePairCountablePhysicalTubeCover A hnonescape hne p) := by
  let core := affineAnchoredCanonicalCoreCrossImage A hnonescape hne p
  let U : core → Set Plane := fun x => affinePairAlignedNormalTubeCell (corePointPhysicalTube x)
  letI : Nonempty core := by
    rcases hp with ⟨x, hx⟩
    exact ⟨⟨x, hx⟩⟩
  have hopen : ∀ x : core, IsOpen (U x) := fun x =>
    isOpen_affinePairAlignedNormalTubeCell (corePointPhysicalTube x)
  have hcover : core ⊆ ⋃ x, U x := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, corePoint_mem_physicalTube ⟨x, hx⟩⟩
  obtain ⟨f, hf⟩ :=
    (HereditarilyLindelofSpace.isLindelof core).indexed_countable_subcover
      U hopen hcover
  exact ⟨{
    tube := fun n => corePointPhysicalTube (f n)
    centre_mem_coreCrossImage := by
      intro n
      rw [corePointPhysicalTube_relativeCentre (f n)]
      exact (f n).property
    cover := by simpa only [core, U] using hf }⟩

/-- Canonical choice of the sequential pair cover when the pair is active. -/
def affinePairCountablePhysicalTubeCover
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} (p : ℕ × ℕ)
    (hp : (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p).Nonempty) :
    AffinePairCountablePhysicalTubeCover A hnonescape hne p :=
  Classical.choice (exists_affinePairCountablePhysicalTubeCover hp)

/-- The global literal triple `(old row, child, local number)`. -/
abbrev AffineCoreTubeTripleIndex := (ℕ × ℕ) × ℕ

/-- Active pairs use their Lindelöf-selected positive physical square; empty
pairs contribute the empty set. -/
def affineCoreTubeTripleCandidate
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    (t : AffineCoreTubeTripleIndex) : Set Plane := by
  classical
  exact
    if hp : (affineAnchoredCanonicalCoreCrossImage A hnonescape hne t.1).Nonempty then
      affinePairAlignedNormalTubeCell ((affinePairCountablePhysicalTubeCover t.1 hp).tube t.2)
    else ∅

/-- On an active pair, the global triple candidate is definitionally the
selected term of that pair's sequential cover (up to proof irrelevance). -/
theorem affineCoreTubeTripleCandidate_eq_of_nonempty
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} (p : ℕ × ℕ)
    (hp : (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p).Nonempty)
    (n : ℕ) :
    affineCoreTubeTripleCandidate (A := A) (hnonescape := hnonescape)
        (hne := hne) (p, n) =
      affinePairAlignedNormalTubeCell ((affinePairCountablePhysicalTubeCover p hp).tube n) := by
  simp only [affineCoreTubeTripleCandidate, dif_pos hp]

theorem isOpen_affineCoreTubeTripleCandidate
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    (t : AffineCoreTubeTripleIndex) :
    IsOpen (affineCoreTubeTripleCandidate (A := A)
      (hnonescape := hnonescape) (hne := hne) t) := by
  unfold affineCoreTubeTripleCandidate
  split_ifs
  · exact isOpen_affinePairAlignedNormalTubeCell _
  · exact isOpen_empty

/-- All safe core cross-images are covered by the triple-indexed physical
tube candidates. -/
theorem iUnion_coreCrossImage_subset_iUnion_tripleCandidate
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} :
    (⋃ p, affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) ⊆
      ⋃ t : AffineCoreTubeTripleIndex,
        affineCoreTubeTripleCandidate (A := A)
          (hnonescape := hnonescape) (hne := hne) t := by
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨p, hxp⟩
  let hp : (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p).Nonempty :=
    ⟨x, hxp⟩
  have hcovered := (affinePairCountablePhysicalTubeCover p hp).cover hxp
  rcases Set.mem_iUnion.mp hcovered with ⟨n, hxn⟩
  refine Set.mem_iUnion.mpr ⟨(p, n), ?_⟩
  simp only [affineCoreTubeTripleCandidate, dif_pos hp]
  exact hxn

/-- On an active pair the candidate is backed by a literal typed tube.  In
particular its radius is positive and its retained area certificate names
the unchanged external child `p.2`. -/
theorem active_triple_has_literal_child_areaCertificate
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} (p : ℕ × ℕ)
    (hp : (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p).Nonempty)
    (n : ℕ) :
    let P := (affinePairCountablePhysicalTubeCover p hp).tube n
    (P.relativeCentre.center : Plane) ∈
        affineAnchoredCanonicalCoreCrossImage A hnonescape hne p ∧
      0 < P.squareRadius ∧
      AffineSameCrossImageAreaCertificate P.R.A hnonescape hne
        (affinePairAlignedNormalTubeCell P) 0 p.2 := by
  dsimp only
  exact ⟨(affinePairCountablePhysicalTubeCover p hp).centre_mem_coreCrossImage n,
    ((affinePairCountablePhysicalTubeCover p hp).tube n).window.criterion.square_radius_pos,
    ((affinePairCountablePhysicalTubeCover p hp).tube n).areaCertificate⟩

end
end VPSP.N1AffineCountableCorePhysicalTubeCover20260924

#print axioms VPSP.N1AffineCountableCorePhysicalTubeCover20260924.exists_affinePairCountablePhysicalTubeCover
#print axioms VPSP.N1AffineCountableCorePhysicalTubeCover20260924.iUnion_coreCrossImage_subset_iUnion_tripleCandidate
#print axioms VPSP.N1AffineCountableCorePhysicalTubeCover20260924.active_triple_has_literal_child_areaCertificate
