import Research.NoiseSelectedRectification.N1AffineC1LiveTripleOwnedPositiveMassClosure20260924

/-!
# Exact numerator boundary of the refine-before-Lindelof affine family

All affine corrected cell measures use the same ambient two-dimensional
Gaussian-likelihood density; only their physical cell restrictions differ.
This file names that complete ambient numerator and identifies the source sum
of the new C1/live triple family with its restriction to the literal union of
the new refined candidates.

The safe-core cover proves that the one-dimensional zero-fibre cores lie in
this union.  It does not prove that the union has full measure for the
two-dimensional physical numerator.  The final theorems expose the exact
full-numerator condition and the complementary positive-mass obstruction.
-/

namespace VPSP.N1AffineC1LiveFullPhysicalNumeratorBridge20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
open VPSP.N1AffinePairIndexedC1CoverAwareRepartition20260924
open VPSP.N1AffineAllChildLiveMeasureCOV20260924
open VPSP.N1AffineAllChildOwnedRestrictionCOV20260924
open VPSP.N1AffineCountablePiecewiseMapCOVAssembly20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineCountableC1LiveCoreTubeCover20260924
open VPSP.N1AffineC1LiveTripleOwnedGlobalInstantiation20260924
open VPSP.N1AffineC1LiveTripleOwnedPositiveMassClosure20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane
abbrev PairIndex := ℕ × ℕ

/-- The literal complete ambient physical numerator whose restriction to
each aligned tube is `correctedExplicitCellMeasure`. -/
def affineCompletePhysicalNumeratorMeasure
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) : Measure Plane :=
  (volume : Measure Plane).withDensity fun z =>
    ENNReal.ofReal
      ((prior.normalizingConstant * affineSheetNSRSSkeleton.gaussianWeight z) *
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z)

/-- The literal Bayesian numerator: likelihood with respect to the supplied
compatible prior measure. -/
def affineActualPhysicalNumeratorMeasure
    {priorMeasure : Measure Plane}
    (epsilon : ℝ) : Measure Plane :=
  priorMeasure.withDensity fun z =>
    ENNReal.ofReal
      (residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z)

/-- Gaussian-prior compatibility identifies the literal Bayesian numerator
with the complete ambient density named above. -/
theorem affineActualPhysicalNumeratorMeasure_eq_complete
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    affineActualPhysicalNumeratorMeasure
        (priorMeasure := priorMeasure) epsilon =
      affineCompletePhysicalNumeratorMeasure prior epsilon := by
  rcases prior with ⟨normalizingConstant, hconstant, hprior⟩
  subst priorMeasure
  rw [affineActualPhysicalNumeratorMeasure]
  ext S hS
  rw [withDensity_apply _ hS,
    setLIntegral_withDensity_eq_setLIntegral_mul volume
      (GaussianPriorCompatibility.density_measurable
        (data := affineSheetNSRSSkeleton)
        ⟨normalizingConstant, hconstant, rfl⟩)
      ((measurable_residualGaussianLikelihood affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility epsilon).ennreal_ofReal)
      hS,
    affineCompletePhysicalNumeratorMeasure, withDensity_apply _ hS]
  apply lintegral_congr
  intro z
  rw [ENNReal.ofReal_mul
    (GaussianPriorCompatibility.density_nonneg
      (data := affineSheetNSRSSkeleton)
      ⟨normalizingConstant, hconstant, rfl⟩ z)]
  rfl

/-- Literal union of the refine-before-Lindelof candidate cells. -/
def affineC1LivePhysicalCandidateUnion
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) : Set Plane :=
  ⋃ i : PairIndex,
    affineC1LiveCoreTubePairCandidate (A := A) (hnonescape := hnonescape)
      (hne := hne) prior hepsilon i

/-- The source numerator sum used by the new global caller. -/
def affineC1LiveOwnedPhysicalNumeratorSum
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) : Measure Plane :=
  Measure.sum fun i =>
    ((affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon i).correctedExplicitCellMeasure
      prior epsilon).restrict
        (affineC1LiveCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
          (hne := hne) prior hepsilon i)

theorem measurableSet_affineC1LivePhysicalCandidateUnion
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    MeasurableSet (affineC1LivePhysicalCandidateUnion
      (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon) := by
  apply MeasurableSet.iUnion
  intro i
  exact (isOpen_affineC1LiveCoreTubeTripleCandidate
    (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon
    (decodeAffineC1LiveCoreTubePair i)).measurableSet

/-- Least-index ownership changes no point of the candidate union. -/
theorem iUnion_affineC1LiveOwnedCell_eq_candidateUnion
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (⋃ i : PairIndex,
      affineC1LiveCoreTubeOwnedCell (A := A) (hnonescape := hnonescape)
        (hne := hne) prior hepsilon i) =
      affineC1LivePhysicalCandidateUnion
        (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon := by
  exact iUnion_pairOwnedC1Cell _

/-- The already proved safe-core cover, reindexed onto the exact pair family
used by ownership.  This is a setwise zero-fibre statement, not a claim that
the ambient numerator is exhausted. -/
theorem iUnion_coreCrossImage_subset_affineC1LivePhysicalCandidateUnion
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
      affineC1LivePhysicalCandidateUnion
        (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon := by
  intro x hx
  have ht := iUnion_coreCrossImage_subset_iUnion_C1LiveTripleCandidate
    (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon hx
  rcases Set.mem_iUnion.mp ht with ⟨t, hxt⟩
  exact Set.mem_iUnion.mpr
    ⟨encodeAffineC1LiveCoreTubeTriple t, by
      simpa only [affineC1LiveCoreTubePairCandidate_encode] using hxt⟩

/-- On every owned subcell, the view-dependent corrected numerator is the
restriction of the single complete ambient numerator. -/
theorem restrict_correctedExplicit_eq_completePhysical_restrict_owned
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (i : PairIndex) :
    let P := affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon i
    let owned := affineC1LiveCoreTubeOwnedCell
      (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon i
    (P.correctedExplicitCellMeasure prior epsilon).restrict owned =
      (affineCompletePhysicalNumeratorMeasure prior epsilon).restrict owned := by
  dsimp only
  rw [(affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon i).correctedExplicitCellMeasure_eq_physical
    prior epsilon]
  rw [← restrict_withDensity
    (affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon i).cell_measurable]
  rw [Measure.restrict_restrict
    (measurableSet_affineC1LiveCoreTubeOwnedCell
      (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon i)]
  rw [inter_eq_self_of_subset_left
    (affineC1LiveCoreTubeOwnedCell_subset_totalCOVData_cell
      A hnonescape hne prior hepsilon i)]
  rfl

/-- Exact strongest unconditional reassembly: the owned numerator sum is
the complete physical numerator restricted to the union of the same refined
candidates. -/
theorem affineC1LiveOwnedPhysicalNumeratorSum_eq_complete_restrict_candidateUnion
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    affineC1LiveOwnedPhysicalNumeratorSum A hnonescape hne prior hepsilon =
      (affineCompletePhysicalNumeratorMeasure prior epsilon).restrict
        (affineC1LivePhysicalCandidateUnion
          (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon) := by
  calc
    affineC1LiveOwnedPhysicalNumeratorSum A hnonescape hne prior hepsilon =
        Measure.sum (fun i =>
          (affineCompletePhysicalNumeratorMeasure prior epsilon).restrict
            (affineC1LiveCoreTubeOwnedCell
              (A := A) (hnonescape := hnonescape) (hne := hne)
              prior hepsilon i)) := by
      unfold affineC1LiveOwnedPhysicalNumeratorSum
      congr 1
      funext i
      exact restrict_correctedExplicit_eq_completePhysical_restrict_owned
        prior hepsilon i
    _ = (affineCompletePhysicalNumeratorMeasure prior epsilon).restrict
        (⋃ i : PairIndex, affineC1LiveCoreTubeOwnedCell
          (A := A) (hnonescape := hnonescape) (hne := hne)
          prior hepsilon i) :=
      (Measure.restrict_iUnion
        (pairwiseDisjoint_affineC1LiveCoreTubeOwnedCell
          (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon)
        (measurableSet_affineC1LiveCoreTubeOwnedCell
          (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon)).symm
    _ = (affineCompletePhysicalNumeratorMeasure prior epsilon).restrict
        (affineC1LivePhysicalCandidateUnion
          (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon) := by
      rw [iUnion_affineC1LiveOwnedCell_eq_candidateUnion]

/-- The normalized source in the global piecewise pushforward is literally
the common ambient Gaussian-likelihood numerator restricted to the refined
candidate union.  No whole-plane coverage premise is used. -/
theorem affineC1Live_restrictedPhysicalNumerator_probability_COV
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
      ((affineCompletePhysicalNumeratorMeasure prior epsilon).restrict
        (affineC1LivePhysicalCandidateUnion
          (A := A) (hnonescape := hnonescape) (hne := hne)
          prior hepsilon))) ∧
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
          ((affineCompletePhysicalNumeratorMeasure prior epsilon).restrict
            (affineC1LivePhysicalCandidateUnion
              (A := A) (hnonescape := hnonescape) (hne := hne)
              prior hepsilon))) =
      affineNormalizeMeasure
        (Measure.sum (affineAllChildOwnedCommonLiveMeasure
          (affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon)
          prior epsilon (affineC1LiveCoreTubeOwnedCell (A := A)
            (hnonescape := hnonescape) (hne := hne) prior hepsilon))) := by
  have H :=
    affineC1LiveCoreTube_ownedRestriction_global_COV_package_without_hpos
      A hnonescape hne prior hepsilon fallback hfallback
  have hsum :=
    affineC1LiveOwnedPhysicalNumeratorSum_eq_complete_restrict_candidateUnion
      A hnonescape hne prior hepsilon
  rw [← hsum]
  change IsProbabilityMeasure (affineNormalizeMeasure
      (affineC1LiveOwnedPhysicalNumeratorSum A hnonescape hne prior hepsilon)) ∧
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
          (affineC1LiveOwnedPhysicalNumeratorSum
            A hnonescape hne prior hepsilon)) =
      affineNormalizeMeasure
        (Measure.sum (affineAllChildOwnedCommonLiveMeasure
          (affineC1LiveCoreTubeTotalCOVData A hnonescape hne prior hepsilon)
          prior epsilon (affineC1LiveCoreTubeOwnedCell (A := A)
            (hnonescape := hnonescape) (hne := hne) prior hepsilon)))
  exact ⟨H.2.2.1, H.2.2.2.1, H.2.2.2.2⟩

/-- Exact middleware needed to promote the restricted reassembly to the
complete physical numerator: full-measure coverage for the same ambient
two-dimensional numerator. -/
theorem affineC1LiveOwnedPhysicalNumeratorSum_eq_complete_of_ae_cover
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hfull : ∀ᵐ z ∂affineCompletePhysicalNumeratorMeasure prior epsilon,
      z ∈ affineC1LivePhysicalCandidateUnion
        (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon) :
    affineC1LiveOwnedPhysicalNumeratorSum A hnonescape hne prior hepsilon =
      affineCompletePhysicalNumeratorMeasure prior epsilon := by
  rw [affineC1LiveOwnedPhysicalNumeratorSum_eq_complete_restrict_candidateUnion]
  exact Measure.restrict_eq_self_of_ae_mem hfull

/-- Precise obstruction: any positive physical-numerator mass outside the
refined candidate union rules out equality with the complete numerator. -/
theorem affineC1LiveOwnedPhysicalNumeratorSum_ne_complete_of_compl_pos
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hloss : 0 < affineCompletePhysicalNumeratorMeasure prior epsilon
      (affineC1LivePhysicalCandidateUnion
        (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon)ᶜ) :
    affineC1LiveOwnedPhysicalNumeratorSum A hnonescape hne prior hepsilon ≠
      affineCompletePhysicalNumeratorMeasure prior epsilon := by
  intro hfull
  have hrestrict :=
    affineC1LiveOwnedPhysicalNumeratorSum_eq_complete_restrict_candidateUnion
      A hnonescape hne prior hepsilon
  rw [hfull] at hrestrict
  have happly := congrArg (fun μ : Measure Plane => μ
    (affineC1LivePhysicalCandidateUnion
      (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon)ᶜ) hrestrict
  rw [Measure.restrict_apply
    (measurableSet_affineC1LivePhysicalCandidateUnion
      (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon).compl]
    at happly
  simp only [compl_inter_self, measure_empty] at happly
  exact hloss.ne' happly

end
end VPSP.N1AffineC1LiveFullPhysicalNumeratorBridge20260924

#print axioms VPSP.N1AffineC1LiveFullPhysicalNumeratorBridge20260924.iUnion_coreCrossImage_subset_affineC1LivePhysicalCandidateUnion
#print axioms VPSP.N1AffineC1LiveFullPhysicalNumeratorBridge20260924.affineActualPhysicalNumeratorMeasure_eq_complete
#print axioms VPSP.N1AffineC1LiveFullPhysicalNumeratorBridge20260924.affineC1LiveOwnedPhysicalNumeratorSum_eq_complete_restrict_candidateUnion
#print axioms VPSP.N1AffineC1LiveFullPhysicalNumeratorBridge20260924.affineC1Live_restrictedPhysicalNumerator_probability_COV
#print axioms VPSP.N1AffineC1LiveFullPhysicalNumeratorBridge20260924.affineC1LiveOwnedPhysicalNumeratorSum_eq_complete_of_ae_cover
#print axioms VPSP.N1AffineC1LiveFullPhysicalNumeratorBridge20260924.affineC1LiveOwnedPhysicalNumeratorSum_ne_complete_of_compl_pos
