import Research.NoiseSelectedRectification.N1AffineAllChildOwnedRestrictionCOV20260924
import Research.NoiseSelectedRectification.N1AffineLiveSelectedTailMajorant20260924
import Research.NoiseSelectedRectification.P2NSRSGaussianCellDomination

/-!
# Triple-family instance of the owned-restriction global caller

Active encoded triples retain their literal countable physical-tube view.
Inactive triples use one fixed child-zero default view; their owned cell is
empty, so the choice changes no source or target component.  This produces a
total pair-indexed family without asserting that empty cells are positive
radius tubes.
-/

namespace VPSP.N1AffineTripleOwnedRestrictionGlobalInstantiation20260924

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
open VPSP.N1AffineCountablePiecewiseMapCOVAssembly20260924
open VPSP.N1AffineAllChildLiveMeasureCOV20260924
open VPSP.N1AffineLiveSelectedTailMajorant20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineTripleTubeOwnedRestrictionBridge20260924
open VPSP.N1AffineAllChildOwnedRestrictionCOV20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane
abbrev PairIndex := ℕ × ℕ

/-- One fixed positive-radius view used only at inactive indices. -/
def defaultAffineCoreTubeCOVData
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership) :
    AffineAlignedNormalTubeCOVData 0 :=
  affineAlignedFirstNormalTubeCellToCOVData
    (Classical.choice (exists_affineAlignedFirstNormalTubeCell 0 hnonescape))

/-- Total view family: the literal tube on active triples and the fixed
default view on inactive triples. -/
def affineCoreTubeTotalCOVData
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    (i : PairIndex) : AffineAlignedNormalTubeCOVData 0 := by
  classical
  let t := decodeAffineCoreTubePair i
  exact if hp :
      (affineAnchoredCanonicalCoreCrossImage A hnonescape hne t.1).Nonempty then
    activeAffineCoreTubeCOVData t.1 hp t.2
  else
    defaultAffineCoreTubeCOVData hnonescape

/-- Every owned triple cell lies in its total view.  The active branch is the
literal tube containment; the inactive branch is empty. -/
theorem affineCoreTubeOwnedCell_subset_totalCOVData_cell
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) (i : PairIndex) :
    affineCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
        (hne := hne) i ⊆
      (affineCoreTubeTotalCOVData A hnonescape hne i).cell := by
  classical
  let t := decodeAffineCoreTubePair i
  by_cases hp :
      (affineAnchoredCanonicalCoreCrossImage A hnonescape hne t.1).Nonempty
  · have hactive := affineCoreTubeOwnedCell_subset_activeCOVData_cell
      t.1 hp t.2
    have hencode : encodeAffineCoreTubeTriple t = i := by simp [t]
    rw [← hencode]
    simpa only [affineCoreTubeTotalCOVData,
      decode_encodeAffineCoreTubeTriple, dif_pos hp] using hactive
  · have hempty :=
      affineCoreTubeOwnedCell_encode_eq_empty_of_inactive t hp
    have hencode : encodeAffineCoreTubeTriple t = i := by
      simp [t]
    rw [hencode] at hempty
    rw [hempty]
    exact empty_subset _

/-- Active-view COV hypotheses only.  No analytic COV is requested from the
arbitrary default view used on empty owned cells. -/
def HasAffineCoreTubeActiveCOV
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) : Prop :=
  ∀ (p : ℕ × ℕ)
    (hp : (affineAnchoredCanonicalCoreCrossImage A hnonescape hne p).Nonempty)
    (n : ℕ),
    HasAffineAllChildMeasurableSubsetCOV
      (activeAffineCoreTubeCOVData p hp n) prior epsilon

/-- Exact termwise restricted COV for the total triple family.  Inactive
terms reduce to `map _ 0 = 0`; active terms use the restriction-stable theorem
on the literal view and owned cell. -/
theorem affineCoreTubeTotal_termwise_ownedRestriction_COV
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hActiveCOV : HasAffineCoreTubeActiveCOV A hnonescape hne prior epsilon)
    (i : PairIndex) :
    let P := affineCoreTubeTotalCOVData A hnonescape hne
    let cell := affineCoreTubeOwnedCell (A := A)
      (hnonescape := hnonescape) (hne := hne)
    Measure.map (affineAllChildOwnedCommonLocalMap P i)
        (((P i).correctedExplicitCellMeasure prior epsilon).restrict (cell i)) =
      affineAllChildOwnedCommonLiveMeasure P prior epsilon cell i := by
  classical
  dsimp only
  let t := decodeAffineCoreTubePair i
  by_cases hp :
      (affineAnchoredCanonicalCoreCrossImage A hnonescape hne t.1).Nonempty
  · have hencode : encodeAffineCoreTubeTriple t = i := by simp [t]
    have hview : affineCoreTubeTotalCOVData A hnonescape hne i =
        activeAffineCoreTubeCOVData t.1 hp t.2 := by
      rw [affineCoreTubeTotalCOVData, dif_pos hp]
    have hsubset :
        affineCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
            (hne := hne) i ⊆
          (activeAffineCoreTubeCOVData t.1 hp t.2).cell := by
      rw [← hencode]
      exact affineCoreTubeOwnedCell_subset_activeCOVData_cell t.1 hp t.2
    have hlocal := map_restrict_corrected_measurable_subset
      (activeAffineCoreTubeCOVData t.1 hp t.2) prior epsilon
      (hActiveCOV t.1 hp t.2)
      (affineCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
        (hne := hne) i)
      (measurableSet_affineCoreTubeOwnedCell i)
      hsubset
    let localCOVAt : AffineAlignedNormalTubeCOVData 0 → Prop := fun V =>
      Measure.map V.physicalToSelected
          ((V.correctedExplicitCellMeasure prior epsilon).restrict
            (affineCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
              (hne := hne) i)) =
        (V.liveSelectedCellMeasure prior epsilon).restrict
          (V.physicalToSelected ''
            affineCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
              (hne := hne) i)
    have hlocalTyped : localCOVAt (activeAffineCoreTubeCOVData t.1 hp t.2) :=
      hlocal
    have hlocalTotal :
        Measure.map
            (affineCoreTubeTotalCOVData A hnonescape hne i).physicalToSelected
            (((affineCoreTubeTotalCOVData A hnonescape hne i).correctedExplicitCellMeasure
              prior epsilon).restrict
                (affineCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
                  (hne := hne) i)) =
          ((affineCoreTubeTotalCOVData A hnonescape hne i).liveSelectedCellMeasure
            prior epsilon).restrict
              ((affineCoreTubeTotalCOVData A hnonescape hne i).physicalToSelected ''
                affineCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
                  (hne := hne) i) := by
      exact (congrArg localCOVAt hview).symm.mp hlocalTyped
    rw [affineAllChildOwnedCommonLocalMap,
      affineAllChildOwnedCommonLiveMeasure,
      ← Measure.map_map
        (measurable_affineAllChildOwnedCommonEmbedding
        (affineCoreTubeTotalCOVData A hnonescape hne) i)
        (affineCoreTubeTotalCOVData A hnonescape hne i).measurable_physicalToSelected]
    exact congrArg (Measure.map
        (affineAllChildOwnedCommonEmbedding
          (affineCoreTubeTotalCOVData A hnonescape hne) i)) hlocalTotal
  · have hempty := affineCoreTubeOwnedCell_encode_eq_empty_of_inactive t hp
    have hencode : encodeAffineCoreTubeTriple t = i := by simp [t]
    rw [hencode] at hempty
    simp [hempty, affineAllChildOwnedCommonLiveMeasure]

/-- The exact Gaussian-budget premise still needed for global finiteness.
It is pointwise and names the already proved summable budget on the same
owned cells. -/
def HasAffineCoreTubeOwnedGaussianBudget
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) : Prop :=
  ∀ i,
    ((affineCoreTubeTotalCOVData A hnonescape hne i).correctedExplicitCellMeasure
      prior epsilon).restrict
        (affineCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
          (hne := hne) i) Set.univ ≤
      affineGaussianPriorCellBudget prior
        (affineCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
          (hne := hne) i)

/-- A corrected restriction on any measurable subcell is bounded directly
by the compatible Gaussian-prior budget on that same subcell. -/
theorem correctedExplicitRestriction_le_gaussianPriorCellBudget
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

/-- Positive noise automatically supplies the pointwise Gaussian budget. -/
theorem hasAffineCoreTubeOwnedGaussianBudget
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    HasAffineCoreTubeOwnedGaussianBudget A hnonescape hne prior epsilon := by
  intro i
  exact correctedExplicitRestriction_le_gaussianPriorCellBudget
    (affineCoreTubeTotalCOVData A hnonescape hne i) prior hepsilon _
    (measurableSet_affineCoreTubeOwnedCell i)
    (affineCoreTubeOwnedCell_subset_totalCOVData_cell A hnonescape hne i)

theorem tsum_affineCoreTubeOwnedCorrected_ne_top
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ)
    (hbudget : HasAffineCoreTubeOwnedGaussianBudget
      A hnonescape hne prior epsilon) :
    (∑' i,
      ((affineCoreTubeTotalCOVData A hnonescape hne i).correctedExplicitCellMeasure
        prior epsilon).restrict
          (affineCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
            (hne := hne) i) Set.univ) ≠ ∞ := by
  apply ne_top_of_le_ne_top
    (tsum_affineGaussianPriorCellBudget_ne_top prior
      (affineCoreTubeOwnedCell (A := A) (hnonescape := hnonescape) (hne := hne))
      measurableSet_affineCoreTubeOwnedCell
      pairwiseDisjoint_affineCoreTubeOwnedCell)
  exact ENNReal.tsum_le_tsum hbudget

/-- Concrete triple-family global caller.  Positivity is retained as the
minimal nondegeneracy premise: ownership alone permits an entirely empty
family, and a probability normalization cannot be inferred in that case. -/
theorem affineCoreTube_ownedRestriction_global_COV
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hActiveCOV : HasAffineCoreTubeActiveCOV A hnonescape hne prior epsilon)
    (fallback : Plane → AffineAllChildOwnedCommonTarget
      (affineCoreTubeTotalCOVData A hnonescape hne))
    (hfallback : Measurable fallback)
    (hpos : ∃ i, 0 <
      ((affineCoreTubeTotalCOVData A hnonescape hne i).correctedExplicitCellMeasure
        prior epsilon).restrict
          (affineCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
            (hne := hne) i) Set.univ) :
    IsProbabilityMeasure (affineNormalizeMeasure
      (Measure.sum fun i =>
        ((affineCoreTubeTotalCOVData A hnonescape hne i).correctedExplicitCellMeasure
          prior epsilon).restrict
            (affineCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
              (hne := hne) i))) ∧
    IsProbabilityMeasure (affineNormalizeMeasure
      (Measure.sum (affineAllChildOwnedCommonLiveMeasure
        (affineCoreTubeTotalCOVData A hnonescape hne) prior epsilon
        (affineCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
          (hne := hne))))) := by
  have H := countable_piecewise_normalized_probability_COV_package
    (affineCoreTubeOwnedCell (A := A) (hnonescape := hnonescape) (hne := hne))
    (affineAllChildOwnedCommonLocalMap
      (affineCoreTubeTotalCOVData A hnonescape hne)) fallback
    (fun i =>
      ((affineCoreTubeTotalCOVData A hnonescape hne i).correctedExplicitCellMeasure
        prior epsilon).restrict
          (affineCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
            (hne := hne) i))
    (affineAllChildOwnedCommonLiveMeasure
      (affineCoreTubeTotalCOVData A hnonescape hne) prior epsilon
      (affineCoreTubeOwnedCell (A := A) (hnonescape := hnonescape) (hne := hne)))
    (affineAllChildOwnedCommonTargetSupport
      (affineCoreTubeTotalCOVData A hnonescape hne))
    measurableSet_affineCoreTubeOwnedCell
    pairwiseDisjoint_affineCoreTubeOwnedCell
    (measurable_affineAllChildOwnedCommonLocalMap _)
    hfallback
    (affineCoreTubeTotal_termwise_ownedRestriction_COV
      A hnonescape hne prior epsilon hActiveCOV)
    (by
      intro i
      rw [Measure.restrict_apply
        (measurableSet_affineCoreTubeOwnedCell i).compl]
      simp)
    (affineAllChildOwnedCommonLiveMeasure_compl_support _ prior epsilon _)
    (pairwiseDisjoint_affineAllChildOwnedCommonTargetSupport _)
    hpos
    (tsum_affineCoreTubeOwnedCorrected_ne_top
      A hnonescape hne prior epsilon
      (hasAffineCoreTubeOwnedGaussianBudget
        A hnonescape hne prior hepsilon))
  exact ⟨H.2.2.1, H.2.2.2.1⟩

end
end VPSP.N1AffineTripleOwnedRestrictionGlobalInstantiation20260924

#print axioms VPSP.N1AffineTripleOwnedRestrictionGlobalInstantiation20260924.affineCoreTubeTotal_termwise_ownedRestriction_COV
#print axioms VPSP.N1AffineTripleOwnedRestrictionGlobalInstantiation20260924.tsum_affineCoreTubeOwnedCorrected_ne_top
#print axioms VPSP.N1AffineTripleOwnedRestrictionGlobalInstantiation20260924.correctedExplicitRestriction_le_gaussianPriorCellBudget
#print axioms VPSP.N1AffineTripleOwnedRestrictionGlobalInstantiation20260924.affineCoreTube_ownedRestriction_global_COV
