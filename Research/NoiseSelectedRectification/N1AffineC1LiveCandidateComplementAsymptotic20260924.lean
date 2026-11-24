import Research.NoiseSelectedRectification.N1AffineC1LiveFullPhysicalNumeratorBridge20260924
import Research.NoiseSelectedRectification.P1EnergyGapComplement
import Research.NoiseSelectedRectification.P2NSRSDerivedPosteriorComplement

/-!
# Small-noise mass of the refined affine candidate complement

This file isolates the exact missing geometric input for upgrading the
refine-before-Lindelof reassembly to an asymptotically complete physical
numerator.  The input is a positive residual-energy gap on the literal
complement of the literal `epsilon`-dependent candidate union.  Under that
input, the complete physical numerator of the existing bridge has an
exponential complement bound and hence vanishing complement mass.

The theorem deliberately does not replace the refined union by the promoted
near-level allocation.  Such a replacement would require a containment
theorem which is not currently available for this family.
-/

namespace VPSP.N1AffineC1LiveCandidateComplementAsymptotic20260924

open Filter MeasureTheory Set Topology
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSDerivedPosteriorComplement
open VPSP.P1EnergyGapComplement VPSP.P1EnergyGapPosteriorTail
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineC1LiveFullPhysicalNumeratorBridge20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- Evaluation of the complete physical numerator on a measurable set is the
`ENNReal.ofReal` of the genuine likelihood integral under the same compatible
prior.  This is the measure-valued bridge needed before applying an energy-gap
estimate. -/
theorem affineCompletePhysicalNumeratorMeasure_apply_eq_ofReal_integral
    {priorMeasure : Measure Plane} [IsProbabilityMeasure priorMeasure]
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {S : Set Plane} (hS : MeasurableSet S) :
    affineCompletePhysicalNumeratorMeasure prior epsilon S =
      ENNReal.ofReal
        (∫ z in S, residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
          ∂priorMeasure) := by
  rw [← affineActualPhysicalNumeratorMeasure_eq_complete prior epsilon]
  unfold affineActualPhysicalNumeratorMeasure
  rw [withDensity_apply _ hS, ← lintegral_indicator hS]
  have hint : Integrable
      (residualGaussianLikelihood affineSheetNSRSSkeleton epsilon) priorMeasure := by
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact integrable_energyGapLikelihood priorMeasure
      (measurable_residualEnergy affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
      (residualEnergy_nonneg affineSheetNSRSSkeleton) hepsilon
  have hind : Integrable
      (S.indicator
        (residualGaussianLikelihood affineSheetNSRSSkeleton epsilon)) priorMeasure :=
    hint.integrableOn.integrable_indicator hS
  have hnonneg : 0 ≤ᵐ[priorMeasure]
      S.indicator (residualGaussianLikelihood affineSheetNSRSSkeleton epsilon) := by
    filter_upwards with z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      exact (residualGaussianLikelihood_nonneg_le_one
        affineSheetNSRSSkeleton hepsilon z).1
    · simp [hz]
  have hconvert := ofReal_integral_eq_lintegral_ofReal hind hnonneg
  have hindicator :
      (fun z => ENNReal.ofReal
        (S.indicator (residualGaussianLikelihood affineSheetNSRSSkeleton epsilon) z)) =
      S.indicator (fun z =>
        ENNReal.ofReal (residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z)) := by
    funext z
    by_cases hz : z ∈ S <;> simp [hz]
  rw [← hindicator, ← hconvert, integral_indicator hS]

/-- A fixed positive residual-energy gap on the exact refined-candidate
complement gives an explicit bound for its complete physical numerator mass.
The candidate union and the complement in the hypothesis and conclusion are
definitionally the same objects. -/
theorem affineCompletePhysicalNumeratorMeasure_candidateCompl_le_gapExponential
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane} [IsProbabilityMeasure priorMeasure]
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {delta epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hgap : ∀ z ∈ (affineC1LivePhysicalCandidateUnion
      (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon)ᶜ,
      delta ≤ residualEnergy affineSheetNSRSSkeleton z) :
    affineCompletePhysicalNumeratorMeasure prior epsilon
        (affineC1LivePhysicalCandidateUnion
          (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon)ᶜ ≤
      ENNReal.ofReal (Real.exp (-delta / (2 * epsilon ^ 2))) := by
  rw [affineCompletePhysicalNumeratorMeasure_apply_eq_ofReal_integral
    prior hepsilon
    (measurableSet_affineC1LivePhysicalCandidateUnion
      (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon).compl]
  exact ENNReal.ofReal_le_ofReal
    (setIntegral_energyGapLikelihood_le_gapExponential priorMeasure
      (measurable_residualEnergy affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
      (residualEnergy_nonneg affineSheetNSRSSkeleton) hepsilon _
      (measurableSet_affineC1LivePhysicalCandidateUnion
        (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon).compl
      hgap)

/-- Minimal asymptotic middleware: a uniform positive gap on the exact moving
candidate complement forces its complete physical numerator mass to vanish as
`epsilon → 0+`.  No coverage or gap for a differently named region is used. -/
theorem tendsto_affineCompletePhysicalNumeratorMeasure_candidateCompl_toReal_zero
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane} [IsProbabilityMeasure priorMeasure]
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    {delta : ℝ} (hdelta : 0 < delta)
    (hgap : ∀ (epsilon : ℝ) (hepsilon : 0 < epsilon), ∀ z ∈
      (affineC1LivePhysicalCandidateUnion
        (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon)ᶜ,
      delta ≤ residualEnergy affineSheetNSRSSkeleton z) :
    Tendsto (fun epsilon : ℝ =>
      if hepsilon : 0 < epsilon then
        (affineCompletePhysicalNumeratorMeasure prior epsilon
          (affineC1LivePhysicalCandidateUnion
            (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon)ᶜ).toReal
      else 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have htail : Tendsto
      (fun epsilon : ℝ => Real.exp (-delta / (2 * epsilon ^ 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (rescaled_energyGap_tail_tendsto_zero hdelta 0)
  apply squeeze_zero'
    (Eventually.of_forall fun epsilon => by
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl) ?_ htail
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  split
  next hpositive =>
    have hmass :=
      affineCompletePhysicalNumeratorMeasure_candidateCompl_le_gapExponential
        (A := A) (hnonescape := hnonescape) (hne := hne) prior hpositive
        (hgap epsilon hpositive)
    simpa [ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass)
  next hnot => exact (hnot hepsilon).elim

/-- Concrete handoff to the already available promoted Gaussian tail: it is
enough to prove that the promoted near-level allocation is contained in each
literal refined candidate union.  This corollary turns that exact containment
into the uniform nonescape gap and applies the preceding theorem. -/
theorem tendsto_affineCompletePhysicalNumeratorMeasure_candidateCompl_toReal_zero_of_promoted_subset
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane} [IsProbabilityMeasure priorMeasure]
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (hcontain : ∀ (epsilon : ℝ) (hepsilon : 0 < epsilon),
      nearLevelCanonicalAllocatedRegion affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne ⊆
      affineC1LivePhysicalCandidateUnion
        (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon) :
    Tendsto (fun epsilon : ℝ =>
      if hepsilon : 0 < epsilon then
        (affineCompletePhysicalNumeratorMeasure prior epsilon
          (affineC1LivePhysicalCandidateUnion
            (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon)ᶜ).toReal
      else 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply tendsto_affineCompletePhysicalNumeratorMeasure_candidateCompl_toReal_zero
    prior (sq_pos_of_pos (Classical.choose_spec hnonescape).1)
  intro epsilon hepsilon z hz
  change Classical.choose hnonescape ^ 2 ≤ ‖affineSheetNSRSSkeleton.residual z‖ ^ 2
  apply residual_sq_lower_bound_outside_nearLevelCanonicalAllocatedRegion
    affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
  intro hzNear
  exact hz (hcontain epsilon hepsilon hzNear)

/-- Strong normalized conclusion on the same literal refined candidate
union.  Containment of the promoted near-level allocation reverses on
complements, so monotonicity of the genuine residual posterior measure
transfers its already proved complement decay to the refined complement. -/
theorem tendsto_residualPosteriorMeasure_affineC1LiveCandidateCompl_toReal_zero_of_promoted_subset
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {priorMeasure : Measure Plane} [IsProbabilityMeasure priorMeasure]
    (prior : GaussianPriorCompatibility affineSheetNSRSSkeleton priorMeasure)
    (hcontain : ∀ (epsilon : ℝ) (hepsilon : 0 < epsilon),
      nearLevelCanonicalAllocatedRegion affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetNSRSSkeleton_hasLocalStratumOwnership hnonescape hne ⊆
      affineC1LivePhysicalCandidateUnion
        (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon) :
    Tendsto (fun epsilon : ℝ =>
      if hepsilon : 0 < epsilon then
        (residualPosteriorMeasure affineSheetNSRSSkeleton priorMeasure epsilon
          (affineC1LivePhysicalCandidateUnion
            (A := A) (hnonescape := hnonescape) (hne := hne) prior hepsilon)ᶜ).toReal
      else 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hpromoted :=
    tendsto_residualPosteriorMeasure_complement_toReal_zero
      affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hne priorMeasure prior hnonescape
  apply squeeze_zero'
    (Eventually.of_forall fun epsilon => by
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl) ?_ hpromoted
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  split
  next hpositive =>
    letI : IsProbabilityMeasure
        (residualPosteriorMeasure affineSheetNSRSSkeleton priorMeasure epsilon) :=
      residualPosteriorMeasure_isProbability affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility priorMeasure hpositive
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    exact compl_subset_compl.mpr (hcontain epsilon hpositive)
  next hnot => exact (hnot hepsilon).elim

end

end VPSP.N1AffineC1LiveCandidateComplementAsymptotic20260924

#print axioms VPSP.N1AffineC1LiveCandidateComplementAsymptotic20260924.affineCompletePhysicalNumeratorMeasure_apply_eq_ofReal_integral
#print axioms VPSP.N1AffineC1LiveCandidateComplementAsymptotic20260924.affineCompletePhysicalNumeratorMeasure_candidateCompl_le_gapExponential
#print axioms VPSP.N1AffineC1LiveCandidateComplementAsymptotic20260924.tendsto_affineCompletePhysicalNumeratorMeasure_candidateCompl_toReal_zero
#print axioms VPSP.N1AffineC1LiveCandidateComplementAsymptotic20260924.tendsto_affineCompletePhysicalNumeratorMeasure_candidateCompl_toReal_zero_of_promoted_subset
#print axioms VPSP.N1AffineC1LiveCandidateComplementAsymptotic20260924.tendsto_residualPosteriorMeasure_affineC1LiveCandidateCompl_toReal_zero_of_promoted_subset
