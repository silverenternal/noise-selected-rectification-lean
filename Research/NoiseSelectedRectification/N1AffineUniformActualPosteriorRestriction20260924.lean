import Research.NoiseSelectedRectification.N1AffineUniformGlobalOwnedCOV20260924
import Research.NoiseSelectedRectification.N1AffineFullPosteriorCandidateUnionMiddleware20260924

/-!
# Fixed-union reassembly of the genuine affine posterior numerator

The source components are the prior/noise-independent owned cells from
`N1AffineUniformGlobalOwnedCOV20260924`.  They reassemble the literal Bayesian
likelihood numerator restricted to the same fixed candidate union.  The
normalized source is then identified with the genuine residual posterior
conditioned on that union.
-/

namespace VPSP.N1AffineUniformActualPosteriorRestriction20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineAllChildLiveMeasureCOV20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineC1LiveFullPhysicalNumeratorBridge20260924
open VPSP.N1AffineFullPosteriorCandidateUnionMiddleware20260924
open VPSP.N1AffineUniformGlobalOwnedCOV20260924
open VPSP.N1AffineCountableMeasureCOVAssembly20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane
abbrev PairIndex := ℕ × ℕ

theorem measurableSet_affineUniformCandidateUnion
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} :
    MeasurableSet (affineUniformCandidateUnion (A := A)
      (hnonescape := hnonescape) (hne := hne)) := by
  apply MeasurableSet.iUnion
  intro i
  exact (isOpen_affineUniformTripleCandidate (A := A)
    (hnonescape := hnonescape) (hne := hne)
    (decodeAffineUniformPair i)).measurableSet

/-- Every fixed owned source component is the restriction of the one genuine
ambient Gaussian-likelihood numerator. -/
theorem affineUniformOwnedSourceMeasure_eq_complete_restrict
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) (i : PairIndex) :
    affineUniformOwnedSourceMeasure A hnonescape hne prior epsilon i =
      (affineCompletePhysicalNumeratorMeasure prior epsilon).restrict
        (affineUniformOwnedCell (A := A) (hnonescape := hnonescape)
          (hne := hne) i) := by
  unfold affineUniformOwnedSourceMeasure
  rw [(affineUniformTotalCOVData A hnonescape hne i).correctedExplicitCellMeasure_eq_physical
    prior epsilon]
  rw [← restrict_withDensity
    (affineUniformTotalCOVData A hnonescape hne i).cell_measurable]
  rw [Measure.restrict_restrict
    (measurableSet_affineUniformOwnedCell (A := A)
      (hnonescape := hnonescape) (hne := hne) i)]
  rw [inter_eq_self_of_subset_left
    (affineUniformOwnedCell_subset_totalCOVData_cell A hnonescape hne i)]
  rfl

/-- Exact fixed-union reassembly of the genuine complete physical numerator. -/
theorem sum_affineUniformOwnedSourceMeasure_eq_complete_restrict_candidateUnion
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    Measure.sum (affineUniformOwnedSourceMeasure
      A hnonescape hne prior epsilon) =
      (affineCompletePhysicalNumeratorMeasure prior epsilon).restrict
        (affineUniformCandidateUnion (A := A)
          (hnonescape := hnonescape) (hne := hne)) := by
  calc
    Measure.sum (affineUniformOwnedSourceMeasure
        A hnonescape hne prior epsilon) =
        Measure.sum (fun i =>
          (affineCompletePhysicalNumeratorMeasure prior epsilon).restrict
            (affineUniformOwnedCell (A := A) (hnonescape := hnonescape)
              (hne := hne) i)) := by
      congr 1
      funext i
      exact affineUniformOwnedSourceMeasure_eq_complete_restrict
        A hnonescape hne prior epsilon i
    _ = (affineCompletePhysicalNumeratorMeasure prior epsilon).restrict
        (⋃ i, affineUniformOwnedCell (A := A) (hnonescape := hnonescape)
          (hne := hne) i) :=
      (Measure.restrict_iUnion
        (pairwiseDisjoint_affineUniformOwnedCell (A := A)
          (hnonescape := hnonescape) (hne := hne))
        (measurableSet_affineUniformOwnedCell (A := A)
          (hnonescape := hnonescape) (hne := hne))).symm
    _ = (affineCompletePhysicalNumeratorMeasure prior epsilon).restrict
        (affineUniformCandidateUnion (A := A)
          (hnonescape := hnonescape) (hne := hne)) := by
      rw [iUnion_affineUniformOwnedCell_eq_candidateUnion']

/-- The same reassembly stated with the literal Bayesian prior-times-
likelihood numerator. -/
theorem sum_affineUniformOwnedSourceMeasure_eq_actual_restrict_candidateUnion
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane}
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (epsilon : ℝ) :
    Measure.sum (affineUniformOwnedSourceMeasure
      A hnonescape hne prior epsilon) =
      (affineActualPhysicalNumeratorMeasure
        (priorMeasure := priorMeasure) epsilon).restrict
        (affineUniformCandidateUnion (A := A)
          (hnonescape := hnonescape) (hne := hne)) := by
  rw [affineActualPhysicalNumeratorMeasure_eq_complete prior epsilon]
  exact sum_affineUniformOwnedSourceMeasure_eq_complete_restrict_candidateUnion
    A hnonescape hne prior epsilon

/-- Conditioning is unchanged if the ambient measure is first normalized.
The hypotheses exclude precisely the `0` and `∞` cases in `ENNReal` scalar
arithmetic. -/
theorem affineNormalize_restrict_affineNormalize_eq
    {X : Type*} [MeasurableSpace X]
    (mu : Measure X) {S : Set X}
    (hmuPos : 0 < mu Set.univ) (hmuFinite : mu Set.univ ≠ ∞)
    (hSPos : 0 < mu S) :
    affineNormalizeMeasure ((affineNormalizeMeasure mu).restrict S) =
      affineNormalizeMeasure (mu.restrict S) := by
  have hSFinite : mu S ≠ ∞ :=
    measure_ne_top_of_subset (Set.subset_univ S) hmuFinite
  ext T hT
  unfold affineNormalizeMeasure
  rw [Measure.restrict_smul]
  simp_rw [Measure.smul_apply]
  simp only [Measure.restrict_apply_univ, smul_eq_mul]
  let c := (mu Set.univ)⁻¹
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr hmuFinite
  have hcTop : c ≠ ∞ := ENNReal.inv_ne_top.mpr hmuPos.ne'
  have hmS0 : mu S ≠ 0 := hSPos.ne'
  rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hcTop)]
  change c⁻¹ * (mu S)⁻¹ * (c * (mu.restrict S) T) =
    (mu S)⁻¹ * (mu.restrict S) T
  calc
    c⁻¹ * (mu S)⁻¹ * (c * (mu.restrict S) T) =
        (c⁻¹ * c) * ((mu S)⁻¹ * (mu.restrict S) T) := by ac_rfl
    _ = (mu S)⁻¹ * (mu.restrict S) T := by
      rw [ENNReal.inv_mul_cancel hc0 hcTop, one_mul]

/-- The normalized fixed owned-source sum is literally the genuine residual
posterior conditioned on the same fixed candidate union. -/
theorem affineNormalize_sum_affineUniformOwnedSourceMeasure_eq_conditionedActualPosterior
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {priorMeasure : Measure Plane} [IsProbabilityMeasure priorMeasure]
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    affineNormalizeMeasure
        (Measure.sum (affineUniformOwnedSourceMeasure
          A hnonescape hne prior epsilon)) =
      affineNormalizeMeasure
        ((residualPosteriorMeasure affineSheetNSRSSkeleton priorMeasure epsilon).restrict
          (affineUniformCandidateUnion (A := A)
            (hnonescape := hnonescape) (hne := hne))) := by
  let mu := affineCompletePhysicalNumeratorMeasure prior epsilon
  let U := affineUniformCandidateUnion (A := A)
    (hnonescape := hnonescape) (hne := hne)
  have hsum :=
    sum_affineUniformOwnedSourceMeasure_eq_complete_restrict_candidateUnion
      A hnonescape hne prior epsilon
  have hmuPos : 0 < mu Set.univ := by
    change 0 < affineCompletePhysicalNumeratorMeasure prior epsilon Set.univ
    rw [← affineActualPhysicalNumeratorMeasure_eq_complete prior epsilon,
      affineActualPhysicalNumeratorMeasure_univ priorMeasure hepsilon]
    exact ENNReal.ofReal_pos.mpr
      (residualEvidence_pos affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        priorMeasure hepsilon)
  have hmuFinite : mu Set.univ ≠ ∞ := by
    change affineCompletePhysicalNumeratorMeasure prior epsilon Set.univ ≠ ∞
    rw [← affineActualPhysicalNumeratorMeasure_eq_complete prior epsilon,
      affineActualPhysicalNumeratorMeasure_univ priorMeasure hepsilon]
    exact ENNReal.ofReal_ne_top
  have hsourcePos : 0 < Measure.sum (affineUniformOwnedSourceMeasure
      A hnonescape hne prior epsilon) Set.univ :=
    sum_mass_pos_of_exists_pos _
      (exists_positive_affineUniformOwnedCorrectedRestriction
        A hnonescape hne prior epsilon)
  have hUPos : 0 < mu U := by
    have hrestrict : 0 < mu.restrict U Set.univ := by
      rw [← hsum]
      exact hsourcePos
    simpa [Measure.restrict_apply_univ] using hrestrict
  rw [hsum]
  rw [residualPosteriorMeasure_eq_affineNormalize_completeNumerator
    prior hepsilon]
  exact (affineNormalize_restrict_affineNormalize_eq mu
    hmuPos hmuFinite hUPos).symm

end
end VPSP.N1AffineUniformActualPosteriorRestriction20260924

#print axioms VPSP.N1AffineUniformActualPosteriorRestriction20260924.sum_affineUniformOwnedSourceMeasure_eq_actual_restrict_candidateUnion
#print axioms VPSP.N1AffineUniformActualPosteriorRestriction20260924.affineNormalize_sum_affineUniformOwnedSourceMeasure_eq_conditionedActualPosterior
