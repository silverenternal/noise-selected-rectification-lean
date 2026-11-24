import Research.NoiseSelectedRectification.N1AffineC1LiveTripleOwnedGlobalInstantiation20260924
import Research.NoiseSelectedRectification.N1AffineTripleOwnedPositiveMassClosure20260924

/-!
# Positive owned component for the refine-before-Lindelof family

This middleware applies the generic first-nonempty ownership and all-child
corrected-mass positivity theorems to the exact refined C1/live triple family.
It changes none of that family's candidates, encoding, views, cells, maps, or
measures.
-/

namespace VPSP.N1AffineC1LiveTripleOwnedPositiveMassClosure20260924

open Set MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffinePairIndexedC1CoverAwareRepartition20260924
open VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
open VPSP.N1AffineCanonicalBoundaryHausdorffNull20260924
open VPSP.N1AffineAllChildLiveMeasureCOV20260924
open VPSP.N1AffineAllChildOwnedRestrictionCOV20260924
open VPSP.N1AffineCountablePiecewiseMapCOVAssembly20260924
open VPSP.N1AffineTripleTubeOwnedRestrictionBridge20260924
open VPSP.N1AffineCountableC1LiveCoreTubeCover20260924
open VPSP.N1AffineC1LiveTripleOwnedGlobalInstantiation20260924
open VPSP.N1AffineTripleOwnedPositiveMassClosure20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane
abbrev PairIndex := ℕ × ℕ

/-- The refined family has a nonempty candidate because the already proved
affine safe-core geometry gives an active pair, and every selected refined
tube has a positive-radius nonempty cell. -/
theorem exists_nonempty_affineC1LiveCoreTubePairCandidate
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ i : PairIndex,
      (affineC1LiveCoreTubePairCandidate (A := A) (hnonescape := hnonescape)
        (hne := hne) prior hepsilon i).Nonempty := by
  let x := affineCanonicalSourceCentre hnonescape hne 0
  have hxzero : x ∈ affineSheetNSRSSkeleton.zeroFibre :=
    affineCanonicalSourceCentre_mem_zeroFibre hnonescape hne 0
  have hxjoint : x ∈ ⋃ p, affineJointImage A hnonescape hne p := by
    rw [iUnion_affineJointImage_eq_zeroFibre A hnonescape hne]
    exact hxzero
  rcases Set.mem_iUnion.mp hxjoint with ⟨p, hxp⟩
  have hxrow : x ∈ affineAnchoredSliceImage A p.1 := by
    rw [show affineJointImage A hnonescape hne p =
        affineAnchoredSliceImage A p.1 ∩
          affineCanonicalChild hnonescape hne p.2 by
      exact affineJointCell_image_eq_anchoredImage_inter_canonicalChild
        A hnonescape hne p.1 p.2] at hxp
    exact hxp.1
  let a : ℕ × ℕ := (p.1, 0)
  have ha : (affineAnchoredCanonicalCoreCrossImage A hnonescape hne a).Nonempty := by
    refine ⟨x, hxrow, ?_⟩
    exact affineCanonicalSourceCentre_zero_mem_relativeInteriorCore hnonescape hne
  refine ⟨encodeAffineC1LiveCoreTubeTriple (a, 0), ?_⟩
  rw [← activeAffineC1LiveCoreTubeCOVData_cell_eq_candidate
    (A := A) (hnonescape := hnonescape) (hne := hne)
    prior hepsilon a ha 0]
  exact affineAlignedNormalTubeCOVData_cell_nonempty
    (activeAffineC1LiveCoreTubeCOVData (A := A) (hnonescape := hnonescape)
      (hne := hne) prior hepsilon a ha 0)

/-- One refined candidate survives least-index ownership literally and is
the cell of the same active total COV view. -/
theorem exists_affineC1LiveCoreTubeOwnedCell_eq_totalCOVData_cell
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ i : PairIndex,
      affineC1LiveCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
        (hne := hne) prior hepsilon i =
        (affineC1LiveCoreTubeTotalCOVData
          A hnonescape hne prior hepsilon i).cell := by
  classical
  obtain ⟨i, hicandidate, hiowned⟩ :=
    exists_pairOwnedC1Cell_eq_candidate_of_exists_nonempty
      (affineC1LiveCoreTubePairCandidate (A := A) (hnonescape := hnonescape)
        (hne := hne) prior hepsilon)
      (exists_nonempty_affineC1LiveCoreTubePairCandidate
        A hnonescape hne prior hepsilon)
  let t := decodeAffineC1LiveCoreTubePair i
  have hactive :
      (affineAnchoredCanonicalCoreCrossImage A hnonescape hne t.1).Nonempty := by
    by_contra ht
    have hcandidate :
        affineC1LiveCoreTubePairCandidate (A := A) (hnonescape := hnonescape)
            (hne := hne) prior hepsilon i =
          affineC1LiveCoreTubeTripleCandidate (A := A) (hnonescape := hnonescape)
            (hne := hne) prior hepsilon t := by
      rw [← encode_decodeAffineC1LiveCoreTubePair i]
      exact affineC1LiveCoreTubePairCandidate_encode prior hepsilon t
    rw [hcandidate] at hicandidate
    simp only [affineC1LiveCoreTubeTripleCandidate, dif_neg ht] at hicandidate
    rcases hicandidate with ⟨z, hz⟩
    exact hz
  refine ⟨i, hiowned.trans ?_⟩
  have hcandidate :
      (activeAffineC1LiveCoreTubeCOVData (A := A) (hnonescape := hnonescape)
          (hne := hne) prior hepsilon
          t.1 hactive t.2).cell =
        affineC1LiveCoreTubePairCandidate (A := A) (hnonescape := hnonescape)
          (hne := hne) prior hepsilon i := by
    rw [← encode_decodeAffineC1LiveCoreTubePair i]
    exact activeAffineC1LiveCoreTubeCOVData_cell_eq_candidate
      (A := A) (hnonescape := hnonescape) (hne := hne)
      prior hepsilon t.1 hactive t.2
  rw [affineC1LiveCoreTubeTotalCOVData, dif_pos hactive]
  exact hcandidate.symm

/-- The exact existential `hpos` consumed by the refined global caller. -/
theorem exists_positive_affineC1LiveCoreTubeOwnedCorrectedRestriction
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ i, 0 <
      ((affineC1LiveCoreTubeTotalCOVData
          A hnonescape hne prior hepsilon i).correctedExplicitCellMeasure
        prior epsilon).restrict
          (affineC1LiveCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
            (hne := hne) prior hepsilon i) Set.univ := by
  obtain ⟨i, hi⟩ :=
    exists_affineC1LiveCoreTubeOwnedCell_eq_totalCOVData_cell
      A hnonescape hne prior hepsilon
  refine ⟨i, ?_⟩
  rw [hi, Measure.restrict_eq_self_of_ae_mem
    (correctedExplicitCellMeasure_ae_mem_cell
      (affineC1LiveCoreTubeTotalCOVData
        A hnonescape hne prior hepsilon i) prior epsilon)]
  exact affineAlignedNormalTube_correctedExplicitCellMeasure_univ_pos
    (affineC1LiveCoreTubeTotalCOVData
      A hnonescape hne prior hepsilon i) prior epsilon

/-- Full refined global normalized piecewise-COV package with positivity
discharged internally. -/
theorem affineC1LiveCoreTube_ownedRestriction_global_COV_package_without_hpos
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
    (hfallback : Measurable fallback) :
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
        ((affineC1LiveCoreTubeTotalCOVData
          A hnonescape hne prior hepsilon i).correctedExplicitCellMeasure
            prior epsilon).restrict
              (affineC1LiveCoreTubeOwnedCell (A := A)
                (hnonescape := hnonescape) (hne := hne) prior hepsilon i))) ∧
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
  exact affineC1LiveCoreTube_ownedRestriction_global_COV_package
    A hnonescape hne prior hepsilon fallback hfallback
    (exists_positive_affineC1LiveCoreTubeOwnedCorrectedRestriction
      A hnonescape hne prior hepsilon)

/-- Probability components of the full refined package. -/
theorem affineC1LiveCoreTube_ownedRestriction_global_COV_without_hpos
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
    (hfallback : Measurable fallback) :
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
  have H := affineC1LiveCoreTube_ownedRestriction_global_COV_package_without_hpos
    A hnonescape hne prior hepsilon fallback hfallback
  exact ⟨H.2.2.1, H.2.2.2.1⟩

end
end VPSP.N1AffineC1LiveTripleOwnedPositiveMassClosure20260924

#print axioms VPSP.N1AffineC1LiveTripleOwnedPositiveMassClosure20260924.exists_affineC1LiveCoreTubeOwnedCell_eq_totalCOVData_cell
#print axioms VPSP.N1AffineC1LiveTripleOwnedPositiveMassClosure20260924.exists_positive_affineC1LiveCoreTubeOwnedCorrectedRestriction
#print axioms VPSP.N1AffineC1LiveTripleOwnedPositiveMassClosure20260924.affineC1LiveCoreTube_ownedRestriction_global_COV_package_without_hpos
#print axioms VPSP.N1AffineC1LiveTripleOwnedPositiveMassClosure20260924.affineC1LiveCoreTube_ownedRestriction_global_COV_without_hpos
