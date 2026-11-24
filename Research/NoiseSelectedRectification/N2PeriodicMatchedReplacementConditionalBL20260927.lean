import Research.NoiseSelectedRectification.N2PeriodicReplacementMatchedPosteriorCoverage20260927
import Research.NoiseSelectedRectification.N3AffineActualPromotedRegionBL20260926
import Research.NoiseSelectedRectification.P2NSRSPeriodicGenericPosteriorBridge

/-! The genuine periodic Gaussian posterior conditioned on the matched
deterministic replacement COV region. Its BL limit is the same ambient law as
the full posterior, because the unmatched physical posterior mass vanishes.
The region and charts are replacement objects, not the original canonical
least-grid source union. -/

namespace VPSP.N2PeriodicMatchedReplacementConditionalBL20260927

open Set Filter Topology MeasureTheory
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSPeriodicGenericPosteriorBridge
open VPSP.N2PeriodicExplicitRarePosteriorRate20260927
open VPSP.N2PeriodicReplacementMatchedPosteriorCoverage20260927
open VPSP.N3AffineActualPromotedRegionBL20260926
open VPSP.N1AffineNormalizeMeasureProbabilityMiddleware20260924

noncomputable section

/-- Restrict the actual normalized Gaussian posterior to the same matched
replacement COV cells and normalize its physical mass. -/
def matchedReplacementConditionalPosterior (epsilon : ℝ) : Measure Plane :=
  VPSP.N1AffineVariableCorrectionNormalizedTransport20260924.affineNormalizeMeasure
    ((explicitGaussianPosterior epsilon).restrict matchedReplacementCOVRegion)

/-- The matched replacement region has posterior probability tending to one.
This uses its actual complement estimate and genuine probability normalization. -/
theorem matchedReplacementPosteriorMass_tendsto_one :
    Tendsto (fun epsilon : ℝ =>
      (explicitGaussianPosterior epsilon matchedReplacementCOVRegion).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hcomp := explicitGaussianPosterior_unmatched_replacement_mass_tendsto_zero
  have hsub : Tendsto (fun epsilon : ℝ =>
      1 - (explicitGaussianPosterior epsilon matchedReplacementCOVRegionᶜ).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hcomp)
  apply hsub.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  letI : IsProbabilityMeasure (explicitGaussianPosterior epsilon) := by
    exact residualPosteriorMeasure_periodic_isProbability hepsilon
  have hsum := probReal_add_probReal_compl
    (μ := explicitGaussianPosterior epsilon)
    measurableSet_matchedReplacementCOVRegion
  simp only [Measure.real] at hsum
  linarith

/-- At sufficiently small positive noise, normalization of the matched
restriction is a genuine probability measure. -/
theorem eventually_matchedReplacementConditionalPosterior_isProbability :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      IsProbabilityMeasure (matchedReplacementConditionalPosterior epsilon) := by
  have hpos := matchedReplacementPosteriorMass_tendsto_one.eventually
    (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hpos, self_mem_nhdsWithin] with epsilon hmass hepsilon
  letI : IsProbabilityMeasure (explicitGaussianPosterior epsilon) := by
    exact residualPosteriorMeasure_periodic_isProbability hepsilon
  unfold matchedReplacementConditionalPosterior
  apply affineNormalizeMeasure_isProbability
  · simpa only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] using
      (ENNReal.toReal_pos_iff.mp hmass).1
  · exact measure_ne_top _ _

/-- Every unit BL observable of the conditioned replacement law has the
same limit as the unconditional genuine periodic posterior. -/
theorem matchedReplacementConditionalPosterior_boundedLipschitzConverges :
    BoundedLipschitzConverges matchedReplacementConditionalPosterior
      periodicNSRSAmbientLimitMeasure := by
  intro test htest
  have hfull : Tendsto (fun epsilon : ℝ =>
      ∫ x, test x ∂explicitGaussianPosterior epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x, test x ∂periodicNSRSAmbientLimitMeasure)) := by
    simpa [explicitGaussianPosterior, periodicStandardGaussianPrior] using
      (residualPosteriorMeasure_periodic_boundedLipschitzConverges test htest)
  have hcomp := explicitGaussianPosterior_unmatched_replacement_mass_tendsto_zero
  have hmass := matchedReplacementPosteriorMass_tendsto_one
  have hcompInt : Tendsto (fun epsilon : ℝ =>
      ∫ x in matchedReplacementCOVRegionᶜ,
        test x ∂explicitGaussianPosterior epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hcomp
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    letI : IsProbabilityMeasure (explicitGaussianPosterior epsilon) := by
      exact residualPosteriorMeasure_periodic_isProbability hepsilon
    exact norm_setIntegral_unit_test_le_mass _
      matchedReplacementCOVRegionᶜ test htest
  have hrestricted : Tendsto (fun epsilon : ℝ =>
      ∫ x in matchedReplacementCOVRegion,
        test x ∂explicitGaussianPosterior epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x, test x ∂periodicNSRSAmbientLimitMeasure)) := by
    have hsub : Tendsto (fun epsilon : ℝ =>
        (∫ x, test x ∂explicitGaussianPosterior epsilon) -
          ∫ x in matchedReplacementCOVRegionᶜ,
            test x ∂explicitGaussianPosterior epsilon)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ x, test x ∂periodicNSRSAmbientLimitMeasure)) := by
      simpa only [sub_zero] using hfull.sub hcompInt
    apply hsub.congr'
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    letI : IsProbabilityMeasure (explicitGaussianPosterior epsilon) := by
      exact residualPosteriorMeasure_periodic_isProbability hepsilon
    have hint : Integrable test (explicitGaussianPosterior epsilon) := by
      apply Integrable.of_bound (C := 1)
      · exact htest.measurable.aestronglyMeasurable
      · exact Filter.Eventually.of_forall htest.1
    have hsplit := integral_add_compl measurableSet_matchedReplacementCOVRegion hint
    linarith
  have hinv : Tendsto (fun epsilon : ℝ =>
      (explicitGaussianPosterior epsilon matchedReplacementCOVRegion).toReal⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [inv_one] using hmass.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have hmul : Tendsto (fun epsilon : ℝ =>
      (explicitGaussianPosterior epsilon matchedReplacementCOVRegion).toReal⁻¹ *
      ∫ x in matchedReplacementCOVRegion,
        test x ∂explicitGaussianPosterior epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x, test x ∂periodicNSRSAmbientLimitMeasure)) := by
    simpa only [one_mul] using hinv.mul hrestricted
  apply hmul.congr'
  filter_upwards with epsilon
  unfold matchedReplacementConditionalPosterior
  exact (integral_affineNormalize_restrict
    (explicitGaussianPosterior epsilon) matchedReplacementCOVRegion test).symm

end
end VPSP.N2PeriodicMatchedReplacementConditionalBL20260927

#print axioms VPSP.N2PeriodicMatchedReplacementConditionalBL20260927.matchedReplacementPosteriorMass_tendsto_one
#print axioms VPSP.N2PeriodicMatchedReplacementConditionalBL20260927.eventually_matchedReplacementConditionalPosterior_isProbability
#print axioms VPSP.N2PeriodicMatchedReplacementConditionalBL20260927.matchedReplacementConditionalPosterior_boundedLipschitzConverges
