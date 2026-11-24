import Research.NoiseSelectedRectification.N1AffineCountableC1LiveCoreTubeCover20260924
import Research.NoiseSelectedRectification.N1AffineAllChildOwnedRestrictionCOV20260924
import Research.NoiseSelectedRectification.N1AffineLiveSelectedTailMajorant20260924
import Research.NoiseSelectedRectification.P2NSRSGaussianCellDomination

/-!
# Owned restriction and global COV for the refine-before-Lindelof family

This module performs least-index ownership on the exact candidate family
constructed in `N1AffineCountableC1LiveCoreTubeCover20260924`.  Every active
total view is the literal view of that same refined candidate.  Thus the
termwise restriction COV uses the exact live-COV field already carried by
the countable cover; no old pre-refinement triple is used.
-/

namespace VPSP.N1AffineC1LiveTripleOwnedGlobalInstantiation20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianCellDomination
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
open VPSP.N1AffinePairIndexedC1CoverAwareRepartition20260924
open VPSP.N1AffineCountablePiecewiseMapCOVAssembly20260924
open VPSP.N1AffineAllChildLiveMeasureCOV20260924
open VPSP.N1AffineAllChildOwnedRestrictionCOV20260924
open VPSP.N1AffineLiveSelectedTailMajorant20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineCountableC1LiveCoreTubeCover20260924
open VPSP.N1AffineCountableCorePhysicalTubeCover20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane
abbrev PairIndex := ℕ × ℕ

/-- Lossless encoding of `(old row, child, refined local number)`. -/
def encodeAffineC1LiveCoreTubeTriple
    (t : AffineC1LiveCoreTubeTripleIndex) : PairIndex :=
  (Nat.pair t.1.1 t.1.2, t.2)

/-- Literal inverse of the refined triple encoding. -/
def decodeAffineC1LiveCoreTubePair
    (p : PairIndex) : AffineC1LiveCoreTubeTripleIndex :=
  (Nat.unpair p.1, p.2)

@[simp] theorem decode_encodeAffineC1LiveCoreTubeTriple
    (t : AffineC1LiveCoreTubeTripleIndex) :
    decodeAffineC1LiveCoreTubePair (encodeAffineC1LiveCoreTubeTriple t) = t := by
  simp [decodeAffineC1LiveCoreTubePair, encodeAffineC1LiveCoreTubeTriple]

@[simp] theorem encode_decodeAffineC1LiveCoreTubePair (p : PairIndex) :
    encodeAffineC1LiveCoreTubeTriple (decodeAffineC1LiveCoreTubePair p) = p := by
  simp [decodeAffineC1LiveCoreTubePair, encodeAffineC1LiveCoreTubeTriple]

/-- Pair-indexed presentation of the new refined triple candidates. -/
def affineC1LiveCoreTubePairCandidate
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (p : PairIndex) : Set Plane :=
  affineC1LiveCoreTubeTripleCandidate (A := A) (hnonescape := hnonescape)
    (hne := hne) prior hepsilon
    (decodeAffineC1LiveCoreTubePair p)

@[simp] theorem affineC1LiveCoreTubePairCandidate_encode
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (t : AffineC1LiveCoreTubeTripleIndex) :
    affineC1LiveCoreTubePairCandidate (A := A) (hnonescape := hnonescape)
        (hne := hne) prior hepsilon
        (encodeAffineC1LiveCoreTubeTriple t) =
      affineC1LiveCoreTubeTripleCandidate (A := A) (hnonescape := hnonescape)
        (hne := hne) prior hepsilon t := by
  simp [affineC1LiveCoreTubePairCandidate]

/-- Least-index cells of the exact refined family. -/
def affineC1LiveCoreTubeOwnedCell
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (p : PairIndex) : Set Plane :=
  pairOwnedC1Cell
    (affineC1LiveCoreTubePairCandidate (A := A) (hnonescape := hnonescape)
      (hne := hne) prior hepsilon) p

theorem isOpen_affineC1LiveCoreTubeTripleCandidate
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (t : AffineC1LiveCoreTubeTripleIndex) :
    IsOpen (affineC1LiveCoreTubeTripleCandidate (A := A)
      (hnonescape := hnonescape) (hne := hne) prior hepsilon t) := by
  unfold affineC1LiveCoreTubeTripleCandidate
  split_ifs
  · exact isOpen_affinePairAlignedNormalTubeCell _
  · exact isOpen_empty

theorem measurableSet_affineC1LiveCoreTubeOwnedCell
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (p : PairIndex) :
    MeasurableSet (affineC1LiveCoreTubeOwnedCell (A := A)
      (hnonescape := hnonescape) (hne := hne) prior hepsilon p) := by
  apply measurableSet_pairOwnedC1Cell
  intro i
  exact (isOpen_affineC1LiveCoreTubeTripleCandidate (A := A)
    (hnonescape := hnonescape) (hne := hne) prior hepsilon
    (decodeAffineC1LiveCoreTubePair i)).measurableSet

theorem pairwiseDisjoint_affineC1LiveCoreTubeOwnedCell
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Pairwise (Function.onFun Disjoint
      (affineC1LiveCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
        (hne := hne) prior hepsilon)) :=
  pairwiseDisjoint_pairOwnedC1Cell _

/-- On an active refined triple, candidate and active COV cell are literally
the same selected square. -/
theorem activeAffineC1LiveCoreTubeCOVData_cell_eq_candidate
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
    (activeAffineC1LiveCoreTubeCOVData (A := A) (hnonescape := hnonescape)
      (hne := hne) prior hepsilon p hp n).cell =
      affineC1LiveCoreTubePairCandidate (A := A) (hnonescape := hnonescape)
        (hne := hne) prior hepsilon
        (encodeAffineC1LiveCoreTubeTriple (p, n)) := by
  rw [affineC1LiveCoreTubePairCandidate_encode]
  simp only [affineC1LiveCoreTubeTripleCandidate, dif_pos hp]
  rfl

theorem affineC1LiveCoreTubeOwnedCell_subset_activeCOVData_cell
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
    affineC1LiveCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
        (hne := hne) prior hepsilon
        (encodeAffineC1LiveCoreTubeTriple (p, n)) ⊆
      (activeAffineC1LiveCoreTubeCOVData (A := A) (hnonescape := hnonescape)
        (hne := hne) prior hepsilon p hp n).cell := by
  rw [activeAffineC1LiveCoreTubeCOVData_cell_eq_candidate
    (A := A) (hnonescape := hnonescape) (hne := hne)
    prior hepsilon p hp n]
  exact pairOwnedC1Cell_subset_candidate _ _

theorem affineC1LiveCoreTubeOwnedCell_encode_eq_empty_of_inactive
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (t : AffineC1LiveCoreTubeTripleIndex)
    (ht : ¬(affineAnchoredCanonicalCoreCrossImage A hnonescape hne t.1).Nonempty) :
    affineC1LiveCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
      (hne := hne) prior hepsilon
      (encodeAffineC1LiveCoreTubeTriple t) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hcandidate := pairOwnedC1Cell_subset_candidate
    (affineC1LiveCoreTubePairCandidate (A := A) (hnonescape := hnonescape)
      (hne := hne) prior hepsilon)
    (encodeAffineC1LiveCoreTubeTriple t) hx
  rw [affineC1LiveCoreTubePairCandidate_encode] at hcandidate
  simp [affineC1LiveCoreTubeTripleCandidate, ht] at hcandidate

/-- Fixed harmless view for inactive empty cells. -/
def defaultAffineC1LiveCoreTubeCOVData
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership) :
    AffineAlignedNormalTubeCOVData 0 :=
  affineAlignedFirstNormalTubeCellToCOVData
    (Classical.choice (exists_affineAlignedFirstNormalTubeCell 0 hnonescape))

/-- Total view family for the same refined candidates. -/
def affineC1LiveCoreTubeTotalCOVData
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (i : PairIndex) : AffineAlignedNormalTubeCOVData 0 := by
  classical
  let t := decodeAffineC1LiveCoreTubePair i
  exact if hp :
      (affineAnchoredCanonicalCoreCrossImage A hnonescape hne t.1).Nonempty then
    activeAffineC1LiveCoreTubeCOVData (A := A) (hnonescape := hnonescape)
      (hne := hne) prior hepsilon t.1 hp t.2
  else defaultAffineC1LiveCoreTubeCOVData hnonescape

theorem affineC1LiveCoreTubeOwnedCell_subset_totalCOVData_cell
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (i : PairIndex) :
    affineC1LiveCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
      (hne := hne) prior hepsilon i ⊆
      (affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon i).cell := by
  classical
  let t := decodeAffineC1LiveCoreTubePair i
  by_cases hp :
      (affineAnchoredCanonicalCoreCrossImage A hnonescape hne t.1).Nonempty
  · have hactive := affineC1LiveCoreTubeOwnedCell_subset_activeCOVData_cell
      (A := A) (hnonescape := hnonescape) (hne := hne)
      prior hepsilon t.1 hp t.2
    have hencode : encodeAffineC1LiveCoreTubeTriple t = i := by simp [t]
    rw [← hencode]
    simpa only [affineC1LiveCoreTubeTotalCOVData,
      decode_encodeAffineC1LiveCoreTubeTriple, dif_pos hp] using hactive
  · have hempty := affineC1LiveCoreTubeOwnedCell_encode_eq_empty_of_inactive
      (A := A) (hnonescape := hnonescape) (hne := hne)
      prior hepsilon t hp
    have hencode : encodeAffineC1LiveCoreTubeTriple t = i := by simp [t]
    rw [hencode] at hempty
    rw [hempty]
    exact empty_subset _

/-- Exact restricted COV for every total refined triple. -/
theorem affineC1LiveCoreTubeTotal_termwise_ownedRestriction_COV
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (i : PairIndex) :
    let P := affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon
    let cell := affineC1LiveCoreTubeOwnedCell (A := A)
      (hnonescape := hnonescape) (hne := hne) prior hepsilon
    Measure.map (affineAllChildOwnedCommonLocalMap P i)
        (((P i).correctedExplicitCellMeasure prior epsilon).restrict (cell i)) =
      affineAllChildOwnedCommonLiveMeasure P prior epsilon cell i := by
  classical
  dsimp only
  let t := decodeAffineC1LiveCoreTubePair i
  by_cases hp :
      (affineAnchoredCanonicalCoreCrossImage A hnonescape hne t.1).Nonempty
  · have hencode : encodeAffineC1LiveCoreTubeTriple t = i := by simp [t]
    have hview :
        affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon i =
          activeAffineC1LiveCoreTubeCOVData (A := A)
            (hnonescape := hnonescape) (hne := hne)
            prior hepsilon t.1 hp t.2 := by
      rw [affineC1LiveCoreTubeTotalCOVData, dif_pos hp]
    have hsubset : affineC1LiveCoreTubeOwnedCell (A := A)
        (hnonescape := hnonescape) (hne := hne) prior hepsilon i ⊆
        (activeAffineC1LiveCoreTubeCOVData (A := A)
          (hnonescape := hnonescape) (hne := hne)
          prior hepsilon t.1 hp t.2).cell := by
      rw [← hencode]
      exact affineC1LiveCoreTubeOwnedCell_subset_activeCOVData_cell
        (A := A) (hnonescape := hnonescape) (hne := hne)
        prior hepsilon t.1 hp t.2
    have hlocal := map_restrict_corrected_measurable_subset
      (activeAffineC1LiveCoreTubeCOVData (A := A)
        (hnonescape := hnonescape) (hne := hne)
        prior hepsilon t.1 hp t.2)
      prior epsilon
      ((affinePairCountableExactLiveTubeCover (A := A)
        (hnonescape := hnonescape) (hne := hne) t.1 prior hepsilon hp).exact_live_COV t.2)
      (affineC1LiveCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
        (hne := hne) prior hepsilon i)
      (measurableSet_affineC1LiveCoreTubeOwnedCell (A := A)
        (hnonescape := hnonescape) (hne := hne) prior hepsilon i) hsubset
    let localCOVAt : AffineAlignedNormalTubeCOVData 0 → Prop := fun V =>
      Measure.map V.physicalToSelected
          ((V.correctedExplicitCellMeasure prior epsilon).restrict
            (affineC1LiveCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
              (hne := hne) prior hepsilon i)) =
        (V.liveSelectedCellMeasure prior epsilon).restrict
          (V.physicalToSelected ''
            affineC1LiveCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
              (hne := hne) prior hepsilon i)
    have hlocalTyped : localCOVAt
        (activeAffineC1LiveCoreTubeCOVData (A := A)
          (hnonescape := hnonescape) (hne := hne)
          prior hepsilon t.1 hp t.2) := hlocal
    have hlocalTotal : localCOVAt
        (affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon i) :=
      (congrArg localCOVAt hview).symm.mp hlocalTyped
    rw [affineAllChildOwnedCommonLocalMap,
      affineAllChildOwnedCommonLiveMeasure,
      ← Measure.map_map
        (measurable_affineAllChildOwnedCommonEmbedding
          (affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon) i)
        (affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon i).measurable_physicalToSelected]
    exact congrArg (Measure.map
      (affineAllChildOwnedCommonEmbedding
        (affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon) i))
      hlocalTotal
  · have hempty := affineC1LiveCoreTubeOwnedCell_encode_eq_empty_of_inactive
      (A := A) (hnonescape := hnonescape) (hne := hne)
      prior hepsilon t hp
    have hencode : encodeAffineC1LiveCoreTubeTriple t = i := by simp [t]
    rw [hencode] at hempty
    simp [hempty, affineAllChildOwnedCommonLiveMeasure]

/-- Every refined owned component is dominated by the compatible Gaussian
budget on the same literal owned cell. -/
theorem affineC1Live_correctedRestriction_le_gaussianPriorCellBudget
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

/-- Finiteness of the refined owned source sum. -/
theorem tsum_affineC1LiveCoreTubeOwnedCorrected_ne_top
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∑' i,
      ((affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon i).correctedExplicitCellMeasure
        prior epsilon).restrict
          (affineC1LiveCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
            (hne := hne) prior hepsilon i) Set.univ) ≠ ∞ := by
  apply ne_top_of_le_ne_top
    (tsum_affineGaussianPriorCellBudget_ne_top prior
      (affineC1LiveCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
        (hne := hne) prior hepsilon)
      (measurableSet_affineC1LiveCoreTubeOwnedCell (A := A)
        (hnonescape := hnonescape) (hne := hne) prior hepsilon)
      (pairwiseDisjoint_affineC1LiveCoreTubeOwnedCell (A := A)
        (hnonescape := hnonescape) (hne := hne) prior hepsilon))
  apply ENNReal.tsum_le_tsum
  intro i
  exact affineC1Live_correctedRestriction_le_gaussianPriorCellBudget
    (affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon i)
    prior hepsilon _
    (measurableSet_affineC1LiveCoreTubeOwnedCell (A := A)
      (hnonescape := hnonescape) (hne := hne) prior hepsilon i)
    (affineC1LiveCoreTubeOwnedCell_subset_totalCOVData_cell
      A hnonescape hne prior hepsilon i)

/-- Full global normalized piecewise-COV package for the new
refine-before-Lindelof family.  Positivity is the only remaining external
nondegeneracy premise. -/
theorem affineC1LiveCoreTube_ownedRestriction_global_COV_package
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
      (affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon))
    (hfallback : Measurable fallback)
    (hpos : ∃ i, 0 <
      ((affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon i).correctedExplicitCellMeasure
        prior epsilon).restrict
          (affineC1LiveCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
            (hne := hne) prior hepsilon i) Set.univ) :
    (Pairwise fun i j => Measure.MutuallySingular
      (((affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon i).correctedExplicitCellMeasure
          prior epsilon).restrict
          (affineC1LiveCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
            (hne := hne) prior hepsilon i))
      (((affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon j).correctedExplicitCellMeasure
          prior epsilon).restrict
          (affineC1LiveCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
            (hne := hne) prior hepsilon j))) ∧
    (Pairwise fun i j => Measure.MutuallySingular
      (affineAllChildOwnedCommonLiveMeasure
        (affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon)
        prior epsilon (affineC1LiveCoreTubeOwnedCell (A := A)
          (hnonescape := hnonescape) (hne := hne) prior hepsilon) i)
      (affineAllChildOwnedCommonLiveMeasure
        (affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon)
        prior epsilon (affineC1LiveCoreTubeOwnedCell (A := A)
          (hnonescape := hnonescape) (hne := hne) prior hepsilon) j)) ∧
    IsProbabilityMeasure (affineNormalizeMeasure
      (Measure.sum fun i =>
        ((affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon i).correctedExplicitCellMeasure
          prior epsilon).restrict
            (affineC1LiveCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
              (hne := hne) prior hepsilon i))) ∧
    IsProbabilityMeasure (affineNormalizeMeasure
      (Measure.sum (affineAllChildOwnedCommonLiveMeasure
        (affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon)
        prior epsilon (affineC1LiveCoreTubeOwnedCell (A := A)
        (hnonescape := hnonescape) (hne := hne) prior hepsilon)))) ∧
    Measure.map
        (countablePiecewiseMap
          (affineC1LiveCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
            (hne := hne) prior hepsilon)
          (affineAllChildOwnedCommonLocalMap
            (affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon))
          fallback)
        (affineNormalizeMeasure
          (Measure.sum fun i =>
            ((affineC1LiveCoreTubeTotalCOVData
              A hnonescape hne prior hepsilon i).correctedExplicitCellMeasure
                prior epsilon).restrict
                  (affineC1LiveCoreTubeOwnedCell (A := A)
                    (hnonescape := hnonescape) (hne := hne) prior hepsilon i))) =
      affineNormalizeMeasure
        (Measure.sum (affineAllChildOwnedCommonLiveMeasure
          (affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon)
          prior epsilon (affineC1LiveCoreTubeOwnedCell (A := A)
            (hnonescape := hnonescape) (hne := hne) prior hepsilon))) := by
  have H := countable_piecewise_normalized_probability_COV_package
    (affineC1LiveCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
      (hne := hne) prior hepsilon)
    (affineAllChildOwnedCommonLocalMap
      (affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon)) fallback
    (fun i =>
      ((affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon i).correctedExplicitCellMeasure
        prior epsilon).restrict
          (affineC1LiveCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
            (hne := hne) prior hepsilon i))
    (affineAllChildOwnedCommonLiveMeasure
      (affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon)
      prior epsilon (affineC1LiveCoreTubeOwnedCell (A := A)
        (hnonescape := hnonescape) (hne := hne) prior hepsilon))
    (affineAllChildOwnedCommonTargetSupport
      (affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon))
    (measurableSet_affineC1LiveCoreTubeOwnedCell (A := A)
      (hnonescape := hnonescape) (hne := hne) prior hepsilon)
    (pairwiseDisjoint_affineC1LiveCoreTubeOwnedCell (A := A)
      (hnonescape := hnonescape) (hne := hne) prior hepsilon)
    (measurable_affineAllChildOwnedCommonLocalMap _)
    hfallback
    (affineC1LiveCoreTubeTotal_termwise_ownedRestriction_COV
      A hnonescape hne prior hepsilon)
    (by
      intro i
      rw [Measure.restrict_apply
        (measurableSet_affineC1LiveCoreTubeOwnedCell (A := A)
          (hnonescape := hnonescape) (hne := hne) prior hepsilon i).compl]
      simp)
    (affineAllChildOwnedCommonLiveMeasure_compl_support _ prior epsilon _)
    (pairwiseDisjoint_affineAllChildOwnedCommonTargetSupport _)
    hpos
    (tsum_affineC1LiveCoreTubeOwnedCorrected_ne_top
      A hnonescape hne prior hepsilon)
  exact H

/-- Probability components of the full global package. -/
theorem affineC1LiveCoreTube_ownedRestriction_global_COV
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
      (affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon))
    (hfallback : Measurable fallback)
    (hpos : ∃ i, 0 <
      ((affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon i).correctedExplicitCellMeasure
        prior epsilon).restrict
          (affineC1LiveCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
            (hne := hne) prior hepsilon i) Set.univ) :
    IsProbabilityMeasure (affineNormalizeMeasure
      (Measure.sum fun i =>
        ((affineC1LiveCoreTubeTotalCOVData
          A hnonescape hne prior hepsilon i).correctedExplicitCellMeasure
            prior epsilon).restrict
              (affineC1LiveCoreTubeOwnedCell (A := A)
                (hnonescape := hnonescape) (hne := hne) prior hepsilon i))) ∧
    IsProbabilityMeasure (affineNormalizeMeasure
      (Measure.sum (affineAllChildOwnedCommonLiveMeasure
        (affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon)
        prior epsilon (affineC1LiveCoreTubeOwnedCell (A := A)
          (hnonescape := hnonescape) (hne := hne) prior hepsilon)))) := by
  have H := affineC1LiveCoreTube_ownedRestriction_global_COV_package
    A hnonescape hne prior hepsilon fallback hfallback hpos
  exact ⟨H.2.2.1, H.2.2.2.1⟩

end
end VPSP.N1AffineC1LiveTripleOwnedGlobalInstantiation20260924

#print axioms VPSP.N1AffineC1LiveTripleOwnedGlobalInstantiation20260924.affineC1LiveCoreTubeTotal_termwise_ownedRestriction_COV
#print axioms VPSP.N1AffineC1LiveTripleOwnedGlobalInstantiation20260924.tsum_affineC1LiveCoreTubeOwnedCorrected_ne_top
#print axioms VPSP.N1AffineC1LiveTripleOwnedGlobalInstantiation20260924.affineC1LiveCoreTube_ownedRestriction_global_COV_package
#print axioms VPSP.N1AffineC1LiveTripleOwnedGlobalInstantiation20260924.affineC1LiveCoreTube_ownedRestriction_global_COV
