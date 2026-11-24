import Research.NoiseSelectedRectification.N1AffineUniformCoreTubeCompactHead20260924
import Research.NoiseSelectedRectification.N1AffineAllChildOwnedRestrictionCOV20260924
import Research.NoiseSelectedRectification.N1AffineLiveSelectedTailMajorant20260924
import Research.NoiseSelectedRectification.N1AffineTripleTubeOwnedRestrictionBridge20260924
import Research.NoiseSelectedRectification.N1AffineCanonicalBoundaryHausdorffNull20260924
import Research.NoiseSelectedRectification.P2NSRSGaussianCellDomination
import Research.NoiseSelectedRectification.P2NSRSClosedGridTaylor
import Research.NoiseSelectedRectification.G2_2AffineExplicitRawCoordinateBridge20260924

/-!
# One fixed countable affine tube family for every positive noise scale

This module globalizes the prior- and epsilon-independent tubes selected in
`N1AffineUniformCoreTubeCompactHead20260924`.  The triple candidates, their
pair encoding, and their least-index owned cells are fixed before a prior or
noise scale is supplied.  A compatible prior and `epsilon > 0` enter only
when exact COV and the component measures are instantiated.
-/

namespace VPSP.N1AffineUniformGlobalOwnedCOV20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianCellDomination
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSClosedGridTaylor
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.N1AffinePairIndexedC1CoverAwareRepartition20260924
open VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
open VPSP.N1AffineCanonicalBoundaryHausdorffNull20260924
open VPSP.N1AffineAllChildLiveMeasureCOV20260924
open VPSP.N1AffineAllChildOwnedRestrictionCOV20260924
open VPSP.N1AffineTripleTubeOwnedRestrictionBridge20260924
open VPSP.N1AffineCountablePiecewiseMapCOVAssembly20260924
open VPSP.N1AffineLiveSelectedTailMajorant20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineUniformCoreTubeCompactHead20260924
open VPSP.N1AffineCountableCorePhysicalTubeCover20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane
abbrev PairIndex := ℕ × ℕ
abbrev UniformTripleIndex := (ℕ × ℕ) × ℕ

/-- Canonical uniform cover of one active old-row/child pair. -/
def affinePairUniformCover
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    (p : ℕ × ℕ)
    (hp : (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p).Nonempty) :
    AffinePairCountableUniformLiveTubeCover A hnonescape hne p :=
  Classical.choice (exists_affinePairCountableUniformLiveTubeCover hp)

/-- Fixed geometric candidate at a global triple.  Inactive pair rows are
represented by the empty set. -/
def affineUniformTripleCandidate
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    (t : UniformTripleIndex) : Set Plane := by
  classical
  exact if hp :
      (affineAnchoredCanonicalCoreCrossImage A hnonescape hne t.1).Nonempty then
    affinePairAlignedNormalTubeCell
      ((affinePairUniformCover t.1 hp).geometry t.2).tube.P
  else ∅

/-- COV data belonging to an active fixed geometric triple. -/
def activeAffineUniformCOVData
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    (p : ℕ × ℕ)
    (hp : (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p).Nonempty)
    (n : ℕ) : AffineAlignedNormalTubeCOVData 0 :=
  affinePairAlignedNormalTubeCellToCOVData
    ((affinePairUniformCover p hp).geometry n).tube.P

/-- Every active member of the one fixed family has exact COV for every
compatible prior and every positive noise scale. -/
theorem activeAffineUniformCOVData_exactLiveCOV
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
    HasAffineAllChildMeasurableSubsetCOV
      (activeAffineUniformCOVData p hp n) prior epsilon :=
  ((affinePairUniformCover p hp).geometry n).exactLiveCOV prior hepsilon

/-- The safe cores are covered by the one fixed global triple family. -/
theorem iUnion_coreCrossImage_subset_iUnion_affineUniformTripleCandidate
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} :
    (⋃ p, affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) ⊆
      ⋃ t : UniformTripleIndex,
        affineUniformTripleCandidate (A := A) (hnonescape := hnonescape)
          (hne := hne) t := by
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨p, hxp⟩
  let hp : (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p).Nonempty :=
    ⟨x, hxp⟩
  rcases Set.mem_iUnion.mp ((affinePairUniformCover p hp).cover hxp) with ⟨n, hxn⟩
  refine Set.mem_iUnion.mpr ⟨(p, n), ?_⟩
  simpa only [affineUniformTripleCandidate, dif_pos hp] using hxn

def encodeAffineUniformTriple (t : UniformTripleIndex) : PairIndex :=
  (Nat.pair t.1.1 t.1.2, t.2)

def decodeAffineUniformPair (p : PairIndex) : UniformTripleIndex :=
  (Nat.unpair p.1, p.2)

@[simp] theorem decode_encodeAffineUniformTriple (t : UniformTripleIndex) :
    decodeAffineUniformPair (encodeAffineUniformTriple t) = t := by
  simp [decodeAffineUniformPair, encodeAffineUniformTriple]

@[simp] theorem encode_decodeAffineUniformPair (p : PairIndex) :
    encodeAffineUniformTriple (decodeAffineUniformPair p) = p := by
  simp [decodeAffineUniformPair, encodeAffineUniformTriple]

/-- Pair enumeration of the fixed triple candidates. -/
def affineUniformPairCandidate
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    (i : PairIndex) : Set Plane :=
  affineUniformTripleCandidate (A := A) (hnonescape := hnonescape) (hne := hne)
    (decodeAffineUniformPair i)

@[simp] theorem affineUniformPairCandidate_encode
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    (t : UniformTripleIndex) :
    affineUniformPairCandidate (A := A) (hnonescape := hnonescape) (hne := hne)
        (encodeAffineUniformTriple t) =
      affineUniformTripleCandidate (A := A) (hnonescape := hnonescape)
        (hne := hne) t := by
  simp [affineUniformPairCandidate]

/-- Least-index ownership, still independent of prior and epsilon. -/
def affineUniformOwnedCell
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    (i : PairIndex) : Set Plane :=
  pairOwnedC1Cell
    (affineUniformPairCandidate (A := A) (hnonescape := hnonescape) (hne := hne)) i

theorem isOpen_affineUniformTripleCandidate
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    (t : UniformTripleIndex) :
    IsOpen (affineUniformTripleCandidate (A := A) (hnonescape := hnonescape)
      (hne := hne) t) := by
  unfold affineUniformTripleCandidate
  split_ifs
  · exact isOpen_affinePairAlignedNormalTubeCell _
  · exact isOpen_empty

theorem measurableSet_affineUniformOwnedCell
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    (i : PairIndex) :
    MeasurableSet (affineUniformOwnedCell (A := A) (hnonescape := hnonescape)
      (hne := hne) i) := by
  apply measurableSet_pairOwnedC1Cell
  intro j
  exact (isOpen_affineUniformTripleCandidate (A := A)
    (hnonescape := hnonescape) (hne := hne)
    (decodeAffineUniformPair j)).measurableSet

theorem pairwiseDisjoint_affineUniformOwnedCell
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} :
    Pairwise (Function.onFun Disjoint
      (affineUniformOwnedCell (A := A) (hnonescape := hnonescape) (hne := hne))) :=
  pairwiseDisjoint_pairOwnedC1Cell _

/-- Ownership preserves exactly the fixed candidate union. -/
theorem iUnion_affineUniformOwnedCell_eq_candidateUnion
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} :
    (⋃ i, affineUniformOwnedCell (A := A) (hnonescape := hnonescape)
      (hne := hne) i) =
    ⋃ i, affineUniformPairCandidate (A := A) (hnonescape := hnonescape)
      (hne := hne) i :=
  iUnion_pairOwnedC1Cell _

theorem activeAffineUniformCOVData_cell_eq_candidate
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    (p : ℕ × ℕ)
    (hp : (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p).Nonempty)
    (n : ℕ) :
    (activeAffineUniformCOVData p hp n).cell =
      affineUniformPairCandidate (A := A) (hnonescape := hnonescape)
        (hne := hne) (encodeAffineUniformTriple (p, n)) := by
  rw [affineUniformPairCandidate_encode]
  simp only [affineUniformTripleCandidate, dif_pos hp]
  rfl

theorem affineUniformOwnedCell_encode_eq_empty_of_inactive
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    (t : UniformTripleIndex)
    (ht : ¬(affineAnchoredCanonicalCoreCrossImage A hnonescape hne t.1).Nonempty) :
    affineUniformOwnedCell (A := A) (hnonescape := hnonescape) (hne := hne)
      (encodeAffineUniformTriple t) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hc := pairOwnedC1Cell_subset_candidate
    (affineUniformPairCandidate (A := A) (hnonescape := hnonescape) (hne := hne))
    (encodeAffineUniformTriple t) hx
  rw [affineUniformPairCandidate_encode] at hc
  simp [affineUniformTripleCandidate, ht] at hc

/-- Harmless total view on inactive empty candidates. -/
def defaultAffineUniformCOVData
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership) :
    AffineAlignedNormalTubeCOVData 0 :=
  affineAlignedFirstNormalTubeCellToCOVData
    (Classical.choice (exists_affineAlignedFirstNormalTubeCell 0 hnonescape))

/-- Total COV-data family determined entirely by the fixed geometry. -/
def affineUniformTotalCOVData
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (i : PairIndex) : AffineAlignedNormalTubeCOVData 0 := by
  classical
  let t := decodeAffineUniformPair i
  exact if hp :
      (affineAnchoredCanonicalCoreCrossImage A hnonescape hne t.1).Nonempty then
    activeAffineUniformCOVData t.1 hp t.2
  else defaultAffineUniformCOVData hnonescape

theorem affineUniformOwnedCell_subset_totalCOVData_cell
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (i : PairIndex) :
    affineUniformOwnedCell (A := A) (hnonescape := hnonescape) (hne := hne) i ⊆
      (affineUniformTotalCOVData A hnonescape hne i).cell := by
  classical
  let t := decodeAffineUniformPair i
  by_cases hp :
      (affineAnchoredCanonicalCoreCrossImage A hnonescape hne t.1).Nonempty
  · have hencode : encodeAffineUniformTriple t = i := by simp [t]
    rw [← hencode]
    simp only [affineUniformTotalCOVData, decode_encodeAffineUniformTriple,
      dif_pos hp]
    rw [activeAffineUniformCOVData_cell_eq_candidate
      (A := A) (hnonescape := hnonescape) (hne := hne) t.1 hp t.2]
    exact pairOwnedC1Cell_subset_candidate _ _
  · have hempty := affineUniformOwnedCell_encode_eq_empty_of_inactive
      (A := A) (hnonescape := hnonescape) (hne := hne) t hp
    have hencode : encodeAffineUniformTriple t = i := by simp [t]
    rw [hencode] at hempty
    rw [hempty]
    exact empty_subset _

/-- The fixed candidate union, named without a prior or noise argument. -/
def affineUniformCandidateUnion
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} : Set Plane :=
  ⋃ i, affineUniformPairCandidate (A := A) (hnonescape := hnonescape)
    (hne := hne) i

theorem iUnion_affineUniformOwnedCell_eq_candidateUnion'
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} :
    (⋃ i, affineUniformOwnedCell (A := A) (hnonescape := hnonescape)
      (hne := hne) i) =
      affineUniformCandidateUnion (A := A) (hnonescape := hnonescape)
        (hne := hne) :=
  iUnion_affineUniformOwnedCell_eq_candidateUnion

theorem iUnion_coreCrossImage_subset_affineUniformCandidateUnion
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} :
    (⋃ p, affineAnchoredCanonicalCoreCrossImage A hnonescape hne p) ⊆
      affineUniformCandidateUnion (A := A) (hnonescape := hnonescape)
        (hne := hne) := by
  intro x hx
  rcases Set.mem_iUnion.mp
    (iUnion_coreCrossImage_subset_iUnion_affineUniformTripleCandidate hx) with
    ⟨t, hxt⟩
  exact Set.mem_iUnion.mpr ⟨encodeAffineUniformTriple t, by simpa using hxt⟩

/-- Exact restricted COV for every member of the fixed total family, for an
arbitrary compatible prior and arbitrary positive noise scale. -/
theorem affineUniformTotal_termwise_ownedRestriction_COV
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (i : PairIndex) :
    let P := affineUniformTotalCOVData A hnonescape hne
    let cell := affineUniformOwnedCell (A := A) (hnonescape := hnonescape)
      (hne := hne)
    Measure.map (affineAllChildOwnedCommonLocalMap P i)
        (((P i).correctedExplicitCellMeasure prior epsilon).restrict (cell i)) =
      affineAllChildOwnedCommonLiveMeasure P prior epsilon cell i := by
  classical
  dsimp only
  let t := decodeAffineUniformPair i
  by_cases hp :
      (affineAnchoredCanonicalCoreCrossImage A hnonescape hne t.1).Nonempty
  · have hencode : encodeAffineUniformTriple t = i := by simp [t]
    have hview :
        affineUniformTotalCOVData A hnonescape hne i =
          activeAffineUniformCOVData t.1 hp t.2 := by
      rw [affineUniformTotalCOVData, dif_pos hp]
    have hsubset : affineUniformOwnedCell (A := A) (hnonescape := hnonescape)
        (hne := hne) i ⊆ (activeAffineUniformCOVData t.1 hp t.2).cell := by
      rw [← hencode, activeAffineUniformCOVData_cell_eq_candidate
        (A := A) (hnonescape := hnonescape) (hne := hne) t.1 hp t.2]
      exact pairOwnedC1Cell_subset_candidate _ _
    have hlocal := map_restrict_corrected_measurable_subset
      (activeAffineUniformCOVData t.1 hp t.2) prior epsilon
      (activeAffineUniformCOVData_exactLiveCOV prior hepsilon t.1 hp t.2)
      (affineUniformOwnedCell (A := A) (hnonescape := hnonescape)
        (hne := hne) i)
      (measurableSet_affineUniformOwnedCell (A := A)
        (hnonescape := hnonescape) (hne := hne) i) hsubset
    let localCOVAt : AffineAlignedNormalTubeCOVData 0 → Prop := fun V =>
      Measure.map V.physicalToSelected
          ((V.correctedExplicitCellMeasure prior epsilon).restrict
            (affineUniformOwnedCell (A := A) (hnonescape := hnonescape)
              (hne := hne) i)) =
        (V.liveSelectedCellMeasure prior epsilon).restrict
          (V.physicalToSelected '' affineUniformOwnedCell (A := A)
            (hnonescape := hnonescape) (hne := hne) i)
    have hlocalTyped : localCOVAt (activeAffineUniformCOVData t.1 hp t.2) := hlocal
    have hlocalTotal : localCOVAt (affineUniformTotalCOVData A hnonescape hne i) :=
      (congrArg localCOVAt hview).symm.mp hlocalTyped
    rw [affineAllChildOwnedCommonLocalMap,
      affineAllChildOwnedCommonLiveMeasure,
      ← Measure.map_map
        (measurable_affineAllChildOwnedCommonEmbedding
          (affineUniformTotalCOVData A hnonescape hne) i)
        (affineUniformTotalCOVData A hnonescape hne i).measurable_physicalToSelected]
    exact congrArg (Measure.map
      (affineAllChildOwnedCommonEmbedding
        (affineUniformTotalCOVData A hnonescape hne) i)) hlocalTotal
  · have hempty := affineUniformOwnedCell_encode_eq_empty_of_inactive
      (A := A) (hnonescape := hnonescape) (hne := hne) t hp
    have hencode : encodeAffineUniformTriple t = i := by simp [t]
    rw [hencode] at hempty
    simp [hempty, affineAllChildOwnedCommonLiveMeasure]

/-- A component mass is bounded by the Gaussian prior budget on the same
owned cell. -/
theorem affineUniform_correctedRestriction_le_gaussianPriorCellBudget
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (S : Set Plane) (hS : MeasurableSet S) (hsubset : S ⊆ P.cell) :
    (P.correctedExplicitCellMeasure prior epsilon).restrict S Set.univ ≤
      affineGaussianPriorCellBudget prior S := by
  rw [Measure.restrict_apply MeasurableSet.univ]
  simp only [univ_inter]
  rw [P.correctedExplicitCellMeasure_eq_physical prior epsilon,
    withDensity_apply _ hS, Measure.restrict_restrict hS,
    show S ∩ P.cell = S from inter_eq_self_of_subset_left hsubset]
  simpa only [AffineAlignedNormalTubeCOVData.physicalWeight,
    affineGaussianPriorCellBudget, mul_assoc] using
    (lintegral_gaussianWeighted_residual_le_weight
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility hepsilon
      prior.normalizingConstant prior.normalizingConstant_pos.le S hS)

theorem tsum_affineUniformOwnedCorrected_ne_top
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∑' i, ((affineUniformTotalCOVData A hnonescape hne i).correctedExplicitCellMeasure
      prior epsilon).restrict
        (affineUniformOwnedCell (A := A) (hnonescape := hnonescape)
          (hne := hne) i) Set.univ) ≠ ∞ := by
  apply ne_top_of_le_ne_top
    (tsum_affineGaussianPriorCellBudget_ne_top prior
      (affineUniformOwnedCell (A := A) (hnonescape := hnonescape) (hne := hne))
      (measurableSet_affineUniformOwnedCell (A := A)
        (hnonescape := hnonescape) (hne := hne))
      (pairwiseDisjoint_affineUniformOwnedCell (A := A)
        (hnonescape := hnonescape) (hne := hne)))
  apply ENNReal.tsum_le_tsum
  intro i
  exact affineUniform_correctedRestriction_le_gaussianPriorCellBudget
    (affineUniformTotalCOVData A hnonescape hne i) prior hepsilon _
    (measurableSet_affineUniformOwnedCell (A := A)
      (hnonescape := hnonescape) (hne := hne) i)
    (affineUniformOwnedCell_subset_totalCOVData_cell A hnonescape hne i)

/-- The zero-th canonical source centre belongs to its safe core. -/
theorem affineCanonicalSourceCentre_zero_mem_uniformRelativeInteriorCore
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    affineCanonicalSourceCentre hnonescape hne 0 ∈
      affineCanonicalRelativeInteriorCore hnonescape hne 0 := by
  refine ⟨⟨?_, ?_⟩,
    affineCanonicalSourceCentre_mem_zeroFibre hnonescape hne 0⟩
  · rw [nearLevelCanonicalAllocationSource_eq_ball hnonescape hne 0]
    exact Metric.mem_ball_self (affineCanonicalSourceRadius_pos hnonescape hne 0)
  · simp [affineCanonicalPreviousSources]

/-- At least one member of the fixed candidate family is nonempty. -/
theorem exists_nonempty_affineUniformPairCandidate
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    ∃ i : PairIndex, (affineUniformPairCandidate (A := A)
      (hnonescape := hnonescape) (hne := hne) i).Nonempty := by
  let x := affineCanonicalSourceCentre hnonescape hne 0
  have hxzero : x ∈ affineSheetNSRSSkeleton.zeroFibre :=
    affineCanonicalSourceCentre_mem_zeroFibre hnonescape hne 0
  have hxjoint : x ∈ ⋃ p, affineJointImage A hnonescape hne p := by
    rw [iUnion_affineJointImage_eq_zeroFibre A hnonescape hne]
    exact hxzero
  rcases Set.mem_iUnion.mp hxjoint with ⟨p, hxp⟩
  have hxrow : x ∈ affineAnchoredSliceImage A p.1 := by
    rw [show affineJointImage A hnonescape hne p =
        affineAnchoredSliceImage A p.1 ∩ affineCanonicalChild hnonescape hne p.2 by
      exact affineJointCell_image_eq_anchoredImage_inter_canonicalChild
        A hnonescape hne p.1 p.2] at hxp
    exact hxp.1
  let a : ℕ × ℕ := (p.1, 0)
  have ha : (affineAnchoredCanonicalCoreCrossImage A hnonescape hne a).Nonempty := by
    refine ⟨x, hxrow, ?_⟩
    exact affineCanonicalSourceCentre_zero_mem_uniformRelativeInteriorCore
      hnonescape hne
  refine ⟨encodeAffineUniformTriple (a, 0), ?_⟩
  rw [← activeAffineUniformCOVData_cell_eq_candidate
    (A := A) (hnonescape := hnonescape) (hne := hne) a ha 0]
  exact affineAlignedNormalTubeCOVData_cell_nonempty
    (activeAffineUniformCOVData a ha 0)

theorem exists_affineUniformOwnedCell_eq_totalCOVData_cell
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    ∃ i : PairIndex, affineUniformOwnedCell (A := A) (hnonescape := hnonescape)
      (hne := hne) i = (affineUniformTotalCOVData A hnonescape hne i).cell := by
  classical
  let candidate := affineUniformPairCandidate (A := A)
    (hnonescape := hnonescape) (hne := hne)
  have hnonempty : ∃ i, (candidate i).Nonempty :=
    exists_nonempty_affineUniformPairCandidate A hnonescape hne
  have hencoded : ∃ n, (pairEncodedCandidate candidate n).Nonempty := by
    rcases hnonempty with ⟨i, hi⟩
    refine ⟨Nat.pair i.1 i.2, ?_⟩
    simpa [pairEncodedCandidate] using hi
  let n := Nat.find hencoded
  let i := Nat.unpair n
  have hn : (pairEncodedCandidate candidate n).Nonempty := Nat.find_spec hencoded
  have hicandidate : (candidate i).Nonempty := by
    simpa [i, pairEncodedCandidate] using hn
  have hiowned : pairOwnedC1Cell candidate i = candidate i := by
    ext x
    constructor
    · intro hx
      exact pairOwnedC1Cell_subset_candidate candidate i hx
    · intro hx
      change x ∈ disjointifyCover (pairEncodedCandidate candidate)
        (Nat.pair i.1 i.2)
      have hpair : Nat.pair i.1 i.2 = n := by simp [i]
      rw [hpair]
      refine ⟨?_, ?_⟩
      · simpa [i, pairEncodedCandidate] using hx
      · intro hxprevious
        rcases Set.mem_iUnion.mp hxprevious with ⟨k, hxprevious⟩
        rcases Set.mem_iUnion.mp hxprevious with ⟨hk, hxk⟩
        have hklt : k < n := Finset.mem_range.mp hk
        have hle : n ≤ k := Nat.find_min' hencoded ⟨x, hxk⟩
        exact (not_lt_of_ge hle) hklt
  let t := decodeAffineUniformPair i
  have hactive :
      (affineAnchoredCanonicalCoreCrossImage A hnonescape hne t.1).Nonempty := by
    by_contra ht
    have hicandidate' : (affineUniformPairCandidate (A := A)
        (hnonescape := hnonescape) (hne := hne) i).Nonempty := by
      simpa [candidate] using hicandidate
    have hcandidate : affineUniformPairCandidate (A := A)
        (hnonescape := hnonescape) (hne := hne) i =
        affineUniformTripleCandidate (A := A) (hnonescape := hnonescape)
          (hne := hne) t := by
      rw [← encode_decodeAffineUniformPair i]
      exact affineUniformPairCandidate_encode t
    rw [hcandidate] at hicandidate'
    simp only [affineUniformTripleCandidate, dif_neg ht] at hicandidate'
    exact hicandidate'.ne_empty rfl
  refine ⟨i, hiowned.trans ?_⟩
  have hcandidate : (activeAffineUniformCOVData t.1 hactive t.2).cell =
      affineUniformPairCandidate (A := A) (hnonescape := hnonescape)
        (hne := hne) i := by
    rw [← encode_decodeAffineUniformPair i]
    exact activeAffineUniformCOVData_cell_eq_candidate
      (A := A) (hnonescape := hnonescape) (hne := hne) t.1 hactive t.2
  rw [affineUniformTotalCOVData, dif_pos hactive]
  exact hcandidate.symm

/-- The corrected physical density gives every positive-radius total view
strictly positive mass. -/
theorem affineUniform_correctedExplicitCellMeasure_univ_pos
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    0 < P.correctedExplicitCellMeasure prior epsilon Set.univ := by
  rw [P.correctedExplicitCellMeasure_eq_physical prior epsilon,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [setLIntegral_pos_iff]
  · have hsupport : Function.support (P.physicalWeight prior epsilon) = Set.univ := by
      ext z
      simp only [Function.mem_support, mem_univ, iff_true]
      apply ne_of_gt
      apply ENNReal.ofReal_pos.mpr
      apply mul_pos
      · exact mul_pos prior.normalizingConstant_pos (by
          unfold NSRSFibreSkeleton.gaussianWeight
          exact Real.exp_pos _)
      · unfold residualGaussianLikelihood
        exact Real.exp_pos _
    rw [hsupport, univ_inter]
    have hopen : IsOpen P.cell :=
      (isOpen_Ioo.prod isOpen_Ioo).preimage
        continuous_affineSheetGlobalProductCoordinate
    exact hopen.measure_pos volume (affineAlignedNormalTubeCOVData_cell_nonempty P)
  · exact (((measurable_const.mul
      (measurable_gaussianWeight affineSheetNSRSSkeleton)).mul
        (measurable_residualGaussianLikelihood affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility epsilon)).ennreal_ofReal)

theorem exists_positive_affineUniformOwnedCorrectedRestriction
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    ∃ i, 0 < ((affineUniformTotalCOVData A hnonescape hne i).correctedExplicitCellMeasure
      prior epsilon).restrict
        (affineUniformOwnedCell (A := A) (hnonescape := hnonescape)
          (hne := hne) i) Set.univ := by
  obtain ⟨i, hi⟩ :=
    exists_affineUniformOwnedCell_eq_totalCOVData_cell A hnonescape hne
  refine ⟨i, ?_⟩
  rw [hi, Measure.restrict_eq_self_of_ae_mem
    (correctedExplicitCellMeasure_ae_mem_cell
      (affineUniformTotalCOVData A hnonescape hne i) prior epsilon)]
  exact affineUniform_correctedExplicitCellMeasure_univ_pos
    (affineUniformTotalCOVData A hnonescape hne i) prior epsilon

/-- Named source components of the fixed owned family. -/
def affineUniformOwnedSourceMeasure
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (i : PairIndex) : Measure Plane :=
  ((affineUniformTotalCOVData A hnonescape hne i).correctedExplicitCellMeasure
    prior epsilon).restrict
      (affineUniformOwnedCell (A := A) (hnonescape := hnonescape) (hne := hne) i)

/-- The normalized global conclusion, while retaining mutual singularity and
the exact piecewise pushforward. -/
structure AffineUniformNormalizedGlobalPackage
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (fallback : Plane → AffineAllChildOwnedCommonTarget
      (affineUniformTotalCOVData A hnonescape hne)) : Prop where
  source_mutuallySingular : Pairwise fun i j => Measure.MutuallySingular
    (affineUniformOwnedSourceMeasure A hnonescape hne prior epsilon i)
    (affineUniformOwnedSourceMeasure A hnonescape hne prior epsilon j)
  target_mutuallySingular : Pairwise fun i j => Measure.MutuallySingular
    (affineAllChildOwnedCommonLiveMeasure
      (affineUniformTotalCOVData A hnonescape hne) prior epsilon
      (affineUniformOwnedCell (A := A) (hnonescape := hnonescape) (hne := hne)) i)
    (affineAllChildOwnedCommonLiveMeasure
      (affineUniformTotalCOVData A hnonescape hne) prior epsilon
      (affineUniformOwnedCell (A := A) (hnonescape := hnonescape) (hne := hne)) j)
  source_probability : IsProbabilityMeasure (affineNormalizeMeasure
    (Measure.sum (affineUniformOwnedSourceMeasure A hnonescape hne prior epsilon)))
  target_probability : IsProbabilityMeasure (affineNormalizeMeasure
    (Measure.sum (affineAllChildOwnedCommonLiveMeasure
      (affineUniformTotalCOVData A hnonescape hne) prior epsilon
      (affineUniformOwnedCell (A := A) (hnonescape := hnonescape) (hne := hne)))))
  normalized_map_eq : Measure.map
      (countablePiecewiseMap
        (affineUniformOwnedCell (A := A) (hnonescape := hnonescape) (hne := hne))
        (affineAllChildOwnedCommonLocalMap
          (affineUniformTotalCOVData A hnonescape hne)) fallback)
      (affineNormalizeMeasure
        (Measure.sum (affineUniformOwnedSourceMeasure
          A hnonescape hne prior epsilon))) =
    affineNormalizeMeasure
      (Measure.sum (affineAllChildOwnedCommonLiveMeasure
        (affineUniformTotalCOVData A hnonescape hne) prior epsilon
        (affineUniformOwnedCell (A := A) (hnonescape := hnonescape) (hne := hne))))

/-- One fixed candidate/ownership geometry gives the normalized global COV
package simultaneously for every compatible prior and every `epsilon > 0`. -/
theorem affineUniform_normalizedGlobalPackage
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (fallback : Plane → AffineAllChildOwnedCommonTarget
      (affineUniformTotalCOVData A hnonescape hne))
    (hfallback : Measurable fallback) :
    AffineUniformNormalizedGlobalPackage
      A hnonescape hne prior epsilon fallback := by
  have H := countable_piecewise_normalized_probability_COV_package
    (affineUniformOwnedCell (A := A) (hnonescape := hnonescape) (hne := hne))
    (affineAllChildOwnedCommonLocalMap (affineUniformTotalCOVData A hnonescape hne))
    fallback
    (affineUniformOwnedSourceMeasure A hnonescape hne prior epsilon)
    (affineAllChildOwnedCommonLiveMeasure
      (affineUniformTotalCOVData A hnonescape hne) prior epsilon
      (affineUniformOwnedCell (A := A) (hnonescape := hnonescape) (hne := hne)))
    (affineAllChildOwnedCommonTargetSupport
      (affineUniformTotalCOVData A hnonescape hne))
    (measurableSet_affineUniformOwnedCell (A := A)
      (hnonescape := hnonescape) (hne := hne))
    (pairwiseDisjoint_affineUniformOwnedCell (A := A)
      (hnonescape := hnonescape) (hne := hne))
    (measurable_affineAllChildOwnedCommonLocalMap _) hfallback
    (affineUniformTotal_termwise_ownedRestriction_COV
      A hnonescape hne prior hepsilon)
    (by
      intro i
      unfold affineUniformOwnedSourceMeasure
      rw [Measure.restrict_apply
        (measurableSet_affineUniformOwnedCell (A := A)
          (hnonescape := hnonescape) (hne := hne) i).compl]
      simp)
    (affineAllChildOwnedCommonLiveMeasure_compl_support _ prior epsilon _)
    (pairwiseDisjoint_affineAllChildOwnedCommonTargetSupport _)
    (exists_positive_affineUniformOwnedCorrectedRestriction
      A hnonescape hne prior epsilon)
    (tsum_affineUniformOwnedCorrected_ne_top
      A hnonescape hne prior hepsilon)
  exact ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2⟩

end
end VPSP.N1AffineUniformGlobalOwnedCOV20260924

#print axioms VPSP.N1AffineUniformGlobalOwnedCOV20260924.activeAffineUniformCOVData_exactLiveCOV
#print axioms VPSP.N1AffineUniformGlobalOwnedCOV20260924.affineUniformTotal_termwise_ownedRestriction_COV
#print axioms VPSP.N1AffineUniformGlobalOwnedCOV20260924.tsum_affineUniformOwnedCorrected_ne_top
#print axioms VPSP.N1AffineUniformGlobalOwnedCOV20260924.affineUniform_normalizedGlobalPackage
