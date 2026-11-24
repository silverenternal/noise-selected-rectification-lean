import Research.NoiseSelectedRectification.N3PeriodicOriginalSelectedIsolatedOffTubeRemainder20260927
import Research.NoiseSelectedRectification.N3PeriodicTaggedPhysicalRareIsolated20260927
import Research.NoiseSelectedRectification.N3PeriodicCanonicalSelectedPosteriorComposition20260927

/-! Numerical rare-event coefficients for the literal original selected
allocation and its tagged conditioning. -/

namespace VPSP.N3PeriodicCanonicalSelectedNumericalRareCoefficients20260927

open Filter Set MeasureTheory ProbabilityTheory Topology
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSGaussianDensityPrior
open VPSP.N2PeriodicSheetCanonicalIncidenceCharge20260927
open VPSP.N2PeriodicExplicitFullEvidenceSecondOrder20260927
open VPSP.N2PeriodicExplicitFullEvidenceSecondOrderPositivity20260927
open VPSP.N2PeriodicExplicitRarePosteriorRate20260927
open VPSP.N2PeriodicExplicitIsolatedAggregateSecondOrder20260927
open VPSP.N2PeriodicOriginalSelectedIsolatedPosteriorRate20260927
open VPSP.N2PeriodicPerturbedPhysicalEvidence20260927
open VPSP.N3PeriodicOriginalSelectedIsolatedOffTubeRemainder20260927
open VPSP.N3PeriodicTaggedPhysicalRareIsolated20260927
open VPSP.N3PeriodicCanonicalSelectedPosteriorComposition20260927

noncomputable section

theorem taggedPhysicalIsolatedPosteriorMass_numerical_div_epsilon_tendsto
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (fun epsilon : ℝ =>
      taggedPhysicalIsolatedPosteriorMass hnonescape hne epsilon / epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (isolatedSecondOrderTotalCoefficient /
        explicitFirstOrderEvidenceCoefficient)) :=
  taggedPhysicalIsolated_div_epsilon_tendsto_of_originalCoefficient
    hnonescape hne _
    (originalSelectedIsolatedPosteriorMass_div_epsilon_tendsto hnonescape hne)

def originalSelectedComplementLikelihood
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) (epsilon : ℝ) : ℝ :=
  ∫ z in (nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne)ᶜ,
    residualGaussianLikelihood periodicNSRSSkeleton epsilon z ∂
      periodicStandardGaussianPrior

theorem originalSelectedComplementLikelihood_secondOrder_zero
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (fun epsilon : ℝ => (epsilon ^ 2)⁻¹ *
      originalSelectedComplementLikelihood hnonescape hne epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let level : ℝ := Classical.choose hnonescape
  have hlevel : 0 < level := (Classical.choose_spec hnonescape).1
  have htail := tendsto_inv_sq_mul_exp_neg_inv_sq
    (a := level ^ 2 / 2) (by positivity)
  have hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ (epsilon ^ 2)⁻¹ *
        originalSelectedComplementLikelihood hnonescape hne epsilon := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg epsilon))
      (integral_nonneg fun z =>
        (residualGaussianLikelihood_nonneg_le_one
          periodicNSRSSkeleton hepsilon z).1)
  have hupper : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (epsilon ^ 2)⁻¹ *
        originalSelectedComplementLikelihood hnonescape hne epsilon ≤
      (epsilon ^ 2)⁻¹ * Real.exp (-(level ^ 2 / 2) / epsilon ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    letI : IsProbabilityMeasure periodicStandardGaussianPrior :=
      standardGaussianDensityPrior_isProbability periodicNSRSSkeleton
    have hb := setIntegral_residualGaussianLikelihood_le_promoted_gap_exponential
      periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne
      periodicStandardGaussianPrior hepsilon
    have hmul := mul_le_mul_of_nonneg_left hb
      (inv_nonneg.mpr (sq_nonneg epsilon))
    convert hmul using 1 <;> try rfl
    congr 2
    ring
  exact squeeze_zero' hnonneg hupper htail

theorem originalSelectedComplementPosteriorMass_div_epsilon_tendsto_zero
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (fun epsilon : ℝ =>
      originalSelectedComplementPosteriorMass hnonescape hne epsilon / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hnum := originalSelectedComplementLikelihood_secondOrder_zero hnonescape hne
  have hratio := hnum.div explicitFullGaussianEvidence_firstOrder_tendsto
    (ne_of_gt explicitFirstOrderEvidenceCoefficient_pos)
  have heq : (fun epsilon : ℝ =>
      originalSelectedComplementPosteriorMass hnonescape hne epsilon / epsilon) =ᶠ[
        𝓝[>] (0 : ℝ)]
      (fun epsilon => ((epsilon ^ 2)⁻¹ *
        originalSelectedComplementLikelihood hnonescape hne epsilon) /
        (epsilon⁻¹ * explicitFullGaussianEvidence epsilon)) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hpos : 0 < epsilon := hepsilon
    have hregion : MeasurableSet
        (nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
          periodicNSRSSkeleton_hasCleanStratumCompatibility
          periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne)ᶜ :=
      (measurableSet_nearLevelCanonicalAllocatedRegion periodicNSRSSkeleton
        periodicNSRSSkeleton_hasCleanStratumCompatibility
        periodicNSRSSkeleton_hasLocalStratumOwnership hnonescape hne).compl
    rw [show originalSelectedComplementPosteriorMass hnonescape hne epsilon =
      originalSelectedComplementLikelihood hnonescape hne epsilon /
        explicitFullGaussianEvidence epsilon by
      unfold originalSelectedComplementPosteriorMass
      exact explicitGaussianPosterior_eventMass_eq_ratio hpos _ hregion]
    field_simp [hpos.ne', (explicitFullGaussianEvidence_pos epsilon).ne']
  simpa only [zero_div] using hratio.congr' heq.symm

theorem originalSelectedSheetPosteriorMass_firstRareDefect_tendsto
    (hnonescape : HasCanonicalNearLevelNonescape periodicNSRSSkeleton
      periodicNSRSSkeleton_hasCleanStratumCompatibility
      periodicNSRSSkeleton_hasLocalStratumOwnership)
    (hne : periodicNSRSSkeleton.zeroFibre.Nonempty) :
    Tendsto (fun epsilon : ℝ =>
      (1 - originalSelectedSheetPosteriorMass hnonescape hne epsilon) / epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (isolatedSecondOrderTotalCoefficient /
        explicitFirstOrderEvidenceCoefficient)) := by
  have hi := originalSelectedIsolatedPosteriorMass_div_epsilon_tendsto hnonescape hne
  have hc := originalSelectedComplementPosteriorMass_div_epsilon_tendsto_zero
    hnonescape hne
  have hsum := hi.add hc
  have heq : (fun epsilon : ℝ =>
      (1 - originalSelectedSheetPosteriorMass hnonescape hne epsilon) / epsilon) =ᶠ[
        𝓝[>] (0 : ℝ)]
      (fun epsilon =>
        originalSelectedIsolatedPosteriorMass hnonescape hne epsilon / epsilon +
        originalSelectedComplementPosteriorMass hnonescape hne epsilon / epsilon) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hpartition := originalSelected_posterior_threeWay_exact
      hnonescape hne hepsilon
    rw [← add_div]
    congr 1
    linarith
  simpa only [add_zero] using hsum.congr' heq.symm

#print axioms taggedPhysicalIsolatedPosteriorMass_numerical_div_epsilon_tendsto
#print axioms originalSelectedComplementPosteriorMass_div_epsilon_tendsto_zero
#print axioms originalSelectedSheetPosteriorMass_firstRareDefect_tendsto

end
end VPSP.N3PeriodicCanonicalSelectedNumericalRareCoefficients20260927
