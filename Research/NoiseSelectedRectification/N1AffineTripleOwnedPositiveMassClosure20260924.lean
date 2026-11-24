import Research.NoiseSelectedRectification.N1AffineTripleOwnedRestrictionGlobalInstantiation20260924
import Research.NoiseSelectedRectification.N1AffineCanonicalBoundaryHausdorffNull20260924
import Research.NoiseSelectedRectification.P2NSRSClosedGridTaylor
import Research.NoiseSelectedRectification.G2_2AffineExplicitRawCoordinateBridge20260924
import Research.NoiseSelectedRectification.N1AffinePairSpecificRelativeInteriorCentres20260924

/-!
# Positive mass of the first nonempty affine triple tube

The concrete triple family does not need an externally supplied positive
component.  Its candidate family is nonempty already from the affine
geometry.  After encoding by `Nat`, choose the least nonempty candidate.
Every earlier candidate is then empty, so least-index ownership leaves this
whole positive-radius open square unchanged.  The all-child corrected
density is strictly positive everywhere, hence its restriction to that
owned square has positive mass.

This is a literal ownership argument.  No tube is reordered and no selected
map, child label, cell, density, or measure is replaced.
-/

namespace VPSP.N1AffineTripleOwnedPositiveMassClosure20260924

open Set Metric Topology MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSClosedGridTaylor
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G1_2AffineJointCanonicalChildBridge20260924
open VPSP.G1_2AffineCrossIndexedOneTimeImageReassembly20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.N1AffinePairIndexedC1CoverAwareRepartition20260924
open VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
open VPSP.N1AffineCanonicalBoundaryHausdorffNull20260924
open VPSP.N1AffineCountableCorePhysicalTubeCover20260924
open VPSP.N1AffineAllChildLiveMeasureCOV20260924
open VPSP.N1AffineAllChildOwnedRestrictionCOV20260924
open VPSP.N1AffineTripleTubeOwnedRestrictionBridge20260924
open VPSP.N1AffineTripleOwnedRestrictionGlobalInstantiation20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane
abbrev PairIndex := ℕ × ℕ

/-- The child-independent physical weight is measurable directly from its
literal Gaussian-times-likelihood formula. -/
theorem measurable_affineAlignedNormalTubePhysicalWeight
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    Measurable (P.physicalWeight prior epsilon) := by
  exact (((measurable_const.mul
    (measurable_gaussianWeight affineSheetNSRSSkeleton)).mul
      (measurable_residualGaussianLikelihood
        affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility epsilon)).ennreal_ofReal)

/-- The literal all-child physical density is strictly positive at every
ambient point. -/
theorem affineAlignedNormalTubePhysicalWeight_pos
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (z : Plane) :
    0 < P.physicalWeight prior epsilon z := by
  apply ENNReal.ofReal_pos.mpr
  apply mul_pos
  · exact mul_pos prior.normalizingConstant_pos (by
      unfold NSRSFibreSkeleton.gaussianWeight
      exact Real.exp_pos _)
  · unfold residualGaussianLikelihood
    exact Real.exp_pos _

/-- Every positive-radius all-child COV view has positive corrected mass.
This is the child-independent version of the earlier child-zero lemma. -/
theorem affineAlignedNormalTube_correctedExplicitCellMeasure_univ_pos
    {q : ℕ} (P : AffineAlignedNormalTubeCOVData q)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    0 < P.correctedExplicitCellMeasure prior epsilon Set.univ := by
  rw [P.correctedExplicitCellMeasure_eq_physical prior epsilon,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [setLIntegral_pos_iff
    (measurable_affineAlignedNormalTubePhysicalWeight P prior epsilon)]
  have hsupport : Function.support (P.physicalWeight prior epsilon) = Set.univ := by
    ext z
    simp only [Function.mem_support, mem_univ, iff_true]
    exact ne_of_gt
      (affineAlignedNormalTubePhysicalWeight_pos P prior epsilon z)
  rw [hsupport, univ_inter]
  have hopen : IsOpen P.cell :=
    (isOpen_Ioo.prod isOpen_Ioo).preimage
      continuous_affineSheetGlobalProductCoordinate
  exact hopen.measure_pos volume
    (affineAlignedNormalTubeCOVData_cell_nonempty P)

/-- The explicit centre of canonical source zero lies in its safe relative
interior core.  At index zero there are no previous sources to subtract. -/
theorem affineCanonicalSourceCentre_zero_mem_relativeInteriorCore
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    affineCanonicalSourceCentre hnonescape hne 0 ∈
      affineCanonicalRelativeInteriorCore hnonescape hne 0 := by
  refine ⟨⟨?_, ?_⟩,
    affineCanonicalSourceCentre_mem_zeroFibre hnonescape hne 0⟩
  · rw [nearLevelCanonicalAllocationSource_eq_ball hnonescape hne 0]
    exact mem_ball_self (affineCanonicalSourceRadius_pos hnonescape hne 0)
  · simp [affineCanonicalPreviousSources]

/-- The literal triple candidate family is nonempty.  A row containing the
source-zero centre is obtained from the already registered exact joint-image
cover; the active pair's first selected tube is a nonempty open square. -/
theorem exists_nonempty_affineCoreTubePairCandidate
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    ∃ i : PairIndex,
      (affineCoreTubePairCandidate (A := A) (hnonescape := hnonescape)
        (hne := hne) i).Nonempty := by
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
    exact affineCanonicalSourceCentre_zero_mem_relativeInteriorCore
      hnonescape hne
  let t : AffineCoreTubeTripleIndex := (a, 0)
  refine ⟨encodeAffineCoreTubeTriple t, ?_⟩
  rw [← activeAffineCoreTubeCOVData_cell_eq_candidate a ha 0]
  exact affineAlignedNormalTubeCOVData_cell_nonempty
    (activeAffineCoreTubeCOVData a ha 0)

/-- Designated-first middleware: if every encoded predecessor of a chosen
pair is empty, ownership preserves that chosen candidate literally. -/
theorem pairOwnedC1Cell_eq_candidate_of_earlier_empty
    {X : Type*} (candidate : PairIndex → Set X) (i : PairIndex)
    (hearlier : ∀ k < Nat.pair i.1 i.2,
      pairEncodedCandidate candidate k = ∅) :
    pairOwnedC1Cell candidate i = candidate i := by
  ext x
  constructor
  · intro hx
    exact pairOwnedC1Cell_subset_candidate candidate i hx
  · intro hx
    refine ⟨?_, ?_⟩
    · simpa [pairEncodedCandidate] using hx
    · intro hxprevious
      rcases Set.mem_iUnion.mp hxprevious with ⟨k, hxprevious⟩
      rcases Set.mem_iUnion.mp hxprevious with ⟨hk, hxk⟩
      rw [hearlier k (Finset.mem_range.mp hk)] at hxk
      exact hxk

/-- Least-index ownership preserves the first nonempty member of any
pair-indexed family exactly. -/
theorem exists_pairOwnedC1Cell_eq_candidate_of_exists_nonempty
    {X : Type*} (candidate : PairIndex → Set X)
    (hne : ∃ i, (candidate i).Nonempty) :
    ∃ i, (candidate i).Nonempty ∧ pairOwnedC1Cell candidate i = candidate i := by
  classical
  have hencoded : ∃ n, (pairEncodedCandidate candidate n).Nonempty := by
    rcases hne with ⟨i, hi⟩
    refine ⟨Nat.pair i.1 i.2, ?_⟩
    simpa [pairEncodedCandidate] using hi
  let n := Nat.find hencoded
  let i := Nat.unpair n
  have hn : (pairEncodedCandidate candidate n).Nonempty := Nat.find_spec hencoded
  have hi : (candidate i).Nonempty := by
    simpa [i, pairEncodedCandidate] using hn
  refine ⟨i, hi, ?_⟩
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

/-- The concrete triple family has a literally owned full tube cell. -/
theorem exists_affineCoreTubeOwnedCell_eq_totalCOVData_cell
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty) :
    ∃ i : PairIndex,
      affineCoreTubeOwnedCell (A := A) (hnonescape := hnonescape) (hne := hne) i =
        (affineCoreTubeTotalCOVData A hnonescape hne i).cell := by
  classical
  obtain ⟨i, hicandidate, hiowned⟩ :=
    exists_pairOwnedC1Cell_eq_candidate_of_exists_nonempty
      (affineCoreTubePairCandidate (A := A) (hnonescape := hnonescape) (hne := hne))
      (exists_nonempty_affineCoreTubePairCandidate A hnonescape hne)
  let t := decodeAffineCoreTubePair i
  have hactive :
      (affineAnchoredCanonicalCoreCrossImage A hnonescape hne t.1).Nonempty := by
    by_contra ht
    have hcandidate : affineCoreTubePairCandidate (A := A)
        (hnonescape := hnonescape) (hne := hne) i =
          affineCoreTubeTripleCandidate (A := A) (hnonescape := hnonescape)
            (hne := hne) t := by
      rw [← encode_decodeAffineCoreTubePair i]
      exact affineCoreTubePairCandidate_encode t
    rw [hcandidate] at hicandidate
    simp only [affineCoreTubeTripleCandidate, dif_neg ht] at hicandidate
    rcases hicandidate with ⟨x, hx⟩
    exact hx
  refine ⟨i, hiowned.trans ?_⟩
  have hcandidate :
      (activeAffineCoreTubeCOVData t.1 hactive t.2).cell =
        affineCoreTubePairCandidate (A := A) (hnonescape := hnonescape)
          (hne := hne) i := by
    rw [← encode_decodeAffineCoreTubePair i]
    exact activeAffineCoreTubeCOVData_cell_eq_candidate t.1 hactive t.2
  rw [affineCoreTubeTotalCOVData, dif_pos hactive]
  exact hcandidate.symm

/-- The `hpos` premise of the concrete triple global caller follows from the
existing affine geometry and literal least-index ownership. -/
theorem exists_positive_affineCoreTubeOwnedCorrectedRestriction
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    ∃ i, 0 <
      ((affineCoreTubeTotalCOVData A hnonescape hne i).correctedExplicitCellMeasure
        prior epsilon).restrict
          (affineCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
            (hne := hne) i) Set.univ := by
  obtain ⟨i, hi⟩ :=
    exists_affineCoreTubeOwnedCell_eq_totalCOVData_cell A hnonescape hne
  refine ⟨i, ?_⟩
  rw [hi, Measure.restrict_eq_self_of_ae_mem
    (correctedExplicitCellMeasure_ae_mem_cell
      (affineCoreTubeTotalCOVData A hnonescape hne i) prior epsilon)]
  exact affineAlignedNormalTube_correctedExplicitCellMeasure_univ_pos
    (affineCoreTubeTotalCOVData A hnonescape hne i) prior epsilon

/-- Concrete normalized global COV with positivity discharged internally. -/
theorem affineCoreTube_ownedRestriction_global_COV_without_hpos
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
    (hfallback : Measurable fallback) :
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
  exact affineCoreTube_ownedRestriction_global_COV A hnonescape hne prior
    hepsilon hActiveCOV fallback hfallback
    (exists_positive_affineCoreTubeOwnedCorrectedRestriction
      A hnonescape hne prior epsilon)

end
end VPSP.N1AffineTripleOwnedPositiveMassClosure20260924

#print axioms VPSP.N1AffineTripleOwnedPositiveMassClosure20260924.affineAlignedNormalTube_correctedExplicitCellMeasure_univ_pos
#print axioms VPSP.N1AffineTripleOwnedPositiveMassClosure20260924.pairOwnedC1Cell_eq_candidate_of_earlier_empty
#print axioms VPSP.N1AffineTripleOwnedPositiveMassClosure20260924.exists_affineCoreTubeOwnedCell_eq_totalCOVData_cell
#print axioms VPSP.N1AffineTripleOwnedPositiveMassClosure20260924.exists_positive_affineCoreTubeOwnedCorrectedRestriction
#print axioms VPSP.N1AffineTripleOwnedPositiveMassClosure20260924.affineCoreTube_ownedRestriction_global_COV_without_hpos
