import Research.NoiseSelectedRectification.N2PeriodicMatchedReplacementConditionalBL20260927
import Research.NoiseSelectedRectification.N1PeriodicExplicitNonlinearSheetInverseDensity20260927
import Research.NoiseSelectedRectification.N2PeriodicExplicitIsolatedInverseDensity20260927

/-! A genuine countably tagged chart-image measure for the deterministic
replacement allocation. Pulling it back through the explicit branch inverse
recovers the original physical posterior restricted to matched cells. Owner
tags are retained, so overlapping chart images never cause multiplicity. -/

namespace VPSP.N2PeriodicReplacementTaggedImageMeasure20260927

open Set Filter Topology MeasureTheory
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicP1Calibration
open VPSP.P2NSRSPeriodicGenericPosteriorBridge
open VPSP.N2PeriodicDeterministicCOVOwnerCoverage20260927
open VPSP.N2PeriodicReplacementMatchedPosteriorCoverage20260927
open VPSP.N2PeriodicMatchedReplacementConditionalBL20260927
open VPSP.N2PeriodicExplicitPlaneAtlasBridge20260927
open VPSP.N2PeriodicExplicitRarePosteriorRate20260927
open VPSP.N1PeriodicExplicitNonlinearSheetCOV20260927
open VPSP.N1PeriodicExplicitNonlinearSheetInverseDensity20260927
open VPSP.N2PeriodicExplicitIsolatedCOV20260927
open VPSP.N2PeriodicExplicitIsolatedInverseDensity20260927
open VPSP.N1AffineNormalizeMeasureProbabilityMiddleware20260924

noncomputable section

def matchedReplacementPlaneCell (i : ℕ) : Set Plane :=
  periodicExplicitPlaneCell 0 i ∩ periodicReplacementCOVSourceByOwner i

def replacementPairInverse : ℕ → (ℝ × ℝ → ℝ × ℝ)
  | 0 => nonlinearSheetInverse
  | _ + 1 => isolatedCOVInverse

def replacementTaggedChart (i : ℕ) (x : Plane) : ℕ × (ℝ × ℝ) :=
  (i, replacementPairChart i (planeToPair x))

def replacementTaggedDecode (t : ℕ × (ℝ × ℝ)) : Plane :=
  if t.1 = 0 then pairToPlane (nonlinearSheetInverse t.2)
  else pairToPlane (isolatedCOVInverse t.2)

theorem measurable_replacementTaggedChart (i : ℕ) :
    Measurable (replacementTaggedChart i) := by
  unfold replacementTaggedChart
  cases i with
  | zero =>
      exact measurable_const.prodMk
        (nonlinearSheetChart_contDiff.continuous.measurable.comp
          continuous_planeToPair.measurable)
  | succ i =>
      exact measurable_const.prodMk
        (isolatedCOVChart_contDiff.continuous.measurable.comp
          continuous_planeToPair.measurable)

theorem measurable_replacementPairInverse (i : ℕ) :
    Measurable (replacementPairInverse i) := by
  cases i with
  | zero =>
      change Measurable nonlinearSheetInverse
      unfold nonlinearSheetInverse
      fun_prop
  | succ i =>
      change Measurable isolatedCOVInverse
      unfold isolatedCOVInverse
      fun_prop

theorem measurable_replacementTaggedDecode :
    Measurable replacementTaggedDecode := by
  classical
  have hzero : MeasurableSet {t : ℕ × (ℝ × ℝ) | t.1 = 0} :=
    (measurableSet_singleton (0 : ℕ)).preimage measurable_fst
  have hs : Measurable (fun t : ℕ × (ℝ × ℝ) =>
      pairToPlane (nonlinearSheetInverse t.2)) :=
    measurableEmbedding_pairToPlane.measurable.comp
      ((measurable_replacementPairInverse 0).comp measurable_snd)
  have hi : Measurable (fun t : ℕ × (ℝ × ℝ) =>
      pairToPlane (isolatedCOVInverse t.2)) :=
    measurableEmbedding_pairToPlane.measurable.comp
      ((measurable_replacementPairInverse 1).comp measurable_snd)
  have h : Measurable (fun t : ℕ × (ℝ × ℝ) =>
      if t.1 = 0 then pairToPlane (nonlinearSheetInverse t.2)
      else pairToPlane (isolatedCOVInverse t.2)) :=
    Measurable.ite hzero hs hi
  exact h

theorem replacementTaggedDecode_chart_eq_self
    (i : ℕ) {x : Plane} (hx : x ∈ matchedReplacementPlaneCell i) :
    replacementTaggedDecode (replacementTaggedChart i x) = x := by
  have hsource : x ∈ periodicReplacementCOVSourceByOwner i := hx.2
  cases i with
  | zero =>
      change pairToPlane (nonlinearSheetInverse
        (nonlinearSheetChart (planeToPair x))) = x
      rw [nonlinearSheetInverse_rightInverse_on_source hsource,
        pairToPlane_planeToPair]
  | succ i =>
      change pairToPlane (isolatedCOVInverse
        (isolatedCOVChart (planeToPair x))) = x
      rw [isolatedCOVInverse_rightInverse_on_source hsource,
        pairToPlane_planeToPair]

def replacementTaggedRawImage (epsilon : ℝ) : Measure (ℕ × (ℝ × ℝ)) :=
  Measure.sum fun i : ℕ => Measure.map (replacementTaggedChart i)
    ((explicitGaussianPosterior epsilon).restrict (matchedReplacementPlaneCell i))

theorem measurableSet_matchedReplacementPlaneCell (i : ℕ) :
    MeasurableSet (matchedReplacementPlaneCell i) := by
  change MeasurableSet (periodicExplicitPlaneCell 0 i ∩
    periodicReplacementCOVSourceByOwner i)
  have hU : MeasurableSet (periodicReplacementCOVSourceByOwner i) := by
    cases i with
    | zero =>
        simpa [periodicReplacementCOVSourceByOwner] using
          nonlinearSheetSource_isOpen.measurableSet.preimage
            continuous_planeToPair.measurable
    | succ i =>
        simpa [periodicReplacementCOVSourceByOwner] using
          isolatedCOVSource_isOpen.measurableSet.preimage
            continuous_planeToPair.measurable
  exact (measurableSet_periodicExplicitPlaneCell 0 i).inter hU

theorem matchedReplacementPlaneCell_pairwise_disjoint :
    Pairwise (Function.onFun Disjoint matchedReplacementPlaneCell) := by
  intro i j hij
  exact (periodicExplicitPlaneCell_pairwise_disjoint 0 hij).mono
    Set.inter_subset_left Set.inter_subset_left

/-- Exact finite-noise measure identity: decoding and forgetting the owner
tag in the chart-image measure recovers the actual physical posterior
restricted to the matched replacement region. -/
theorem replacementTaggedRawImage_decode_eq_restricted_posterior
    (epsilon : ℝ) :
    Measure.map replacementTaggedDecode (replacementTaggedRawImage epsilon) =
      (explicitGaussianPosterior epsilon).restrict matchedReplacementCOVRegion := by
  let μ := explicitGaussianPosterior epsilon
  have hround (i : ℕ) :
      Measure.map replacementTaggedDecode
        (Measure.map (replacementTaggedChart i)
          (μ.restrict (matchedReplacementPlaneCell i))) =
        μ.restrict (matchedReplacementPlaneCell i) := by
    rw [Measure.map_map measurable_replacementTaggedDecode
      (measurable_replacementTaggedChart i)]
    have hae : (replacementTaggedDecode ∘ replacementTaggedChart i)
        =ᵐ[μ.restrict (matchedReplacementPlaneCell i)] id := by
      exact (ae_restrict_mem (measurableSet_matchedReplacementPlaneCell i)).mono
        (fun x hx => by
          simpa [Function.comp_def] using
            replacementTaggedDecode_chart_eq_self i hx)
    rw [Measure.map_congr hae, Measure.map_id]
  unfold replacementTaggedRawImage
  rw [Measure.map_sum measurable_replacementTaggedDecode.aemeasurable]
  change (Measure.sum fun i => Measure.map replacementTaggedDecode
      (Measure.map (replacementTaggedChart i)
        (μ.restrict (matchedReplacementPlaneCell i)))) =
    μ.restrict matchedReplacementCOVRegion
  rw [show (fun i => Measure.map replacementTaggedDecode
      (Measure.map (replacementTaggedChart i)
        (μ.restrict (matchedReplacementPlaneCell i)))) =
      (fun i => μ.restrict (matchedReplacementPlaneCell i)) from funext hround]
  have hregion : matchedReplacementCOVRegion =
      ⋃ i : ℕ, matchedReplacementPlaneCell i := rfl
  rw [hregion]
  exact (Measure.restrict_iUnion matchedReplacementPlaneCell_pairwise_disjoint
    measurableSet_matchedReplacementPlaneCell).symm

/-- The chart-image law with its physical total mass normalized. -/
def replacementTaggedPosterior (epsilon : ℝ) : Measure (ℕ × (ℝ × ℝ)) :=
  VPSP.N1AffineVariableCorrectionNormalizedTransport20260924.affineNormalizeMeasure
    (replacementTaggedRawImage epsilon)

theorem replacementTaggedPosterior_decode_eq_conditional (epsilon : ℝ) :
    Measure.map replacementTaggedDecode (replacementTaggedPosterior epsilon) =
      matchedReplacementConditionalPosterior epsilon := by
  unfold replacementTaggedPosterior matchedReplacementConditionalPosterior
  rw [map_affineNormalizeMeasure replacementTaggedDecode
    (replacementTaggedRawImage epsilon) measurable_replacementTaggedDecode,
    replacementTaggedRawImage_decode_eq_restricted_posterior]

theorem replacementTaggedRawImage_mass_eq_region (epsilon : ℝ) :
    replacementTaggedRawImage epsilon Set.univ =
      explicitGaussianPosterior epsilon matchedReplacementCOVRegion := by
  have h := congrArg (fun μ : Measure Plane => μ Set.univ)
    (replacementTaggedRawImage_decode_eq_restricted_posterior epsilon)
  rw [Measure.map_apply measurable_replacementTaggedDecode MeasurableSet.univ] at h
  simpa only [preimage_univ, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter] using h

theorem eventually_replacementTaggedPosterior_isProbability :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      IsProbabilityMeasure (replacementTaggedPosterior epsilon) := by
  have hpos := matchedReplacementPosteriorMass_tendsto_one.eventually
    (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hpos, self_mem_nhdsWithin] with epsilon hmass hepsilon
  letI : IsProbabilityMeasure (explicitGaussianPosterior epsilon) := by
    exact residualPosteriorMeasure_periodic_isProbability hepsilon
  unfold replacementTaggedPosterior
  apply affineNormalizeMeasure_isProbability
  · rw [replacementTaggedRawImage_mass_eq_region]
    exact (ENNReal.toReal_pos_iff.mp hmass).1
  · rw [replacementTaggedRawImage_mass_eq_region]
    exact measure_ne_top _ _

theorem replacementTaggedPosterior_integral_decode
    (epsilon : ℝ) (f : Plane → ℝ) (hf : AEStronglyMeasurable f
      (matchedReplacementConditionalPosterior epsilon)) :
    (∫ t, f (replacementTaggedDecode t) ∂replacementTaggedPosterior epsilon) =
      ∫ x, f x ∂matchedReplacementConditionalPosterior epsilon := by
  have hmap := replacementTaggedPosterior_decode_eq_conditional epsilon
  calc
    (∫ t, f (replacementTaggedDecode t) ∂replacementTaggedPosterior epsilon) =
        ∫ x, f x ∂Measure.map replacementTaggedDecode
          (replacementTaggedPosterior epsilon) :=
      (integral_map measurable_replacementTaggedDecode.aemeasurable
        (by simpa only [hmap] using hf)).symm
    _ = ∫ x, f x ∂matchedReplacementConditionalPosterior epsilon := by rw [hmap]

end
end VPSP.N2PeriodicReplacementTaggedImageMeasure20260927

#print axioms VPSP.N2PeriodicReplacementTaggedImageMeasure20260927.replacementTaggedDecode_chart_eq_self
#print axioms VPSP.N2PeriodicReplacementTaggedImageMeasure20260927.replacementTaggedRawImage_decode_eq_restricted_posterior
#print axioms VPSP.N2PeriodicReplacementTaggedImageMeasure20260927.replacementTaggedPosterior_decode_eq_conditional
#print axioms VPSP.N2PeriodicReplacementTaggedImageMeasure20260927.eventually_replacementTaggedPosterior_isProbability
#print axioms VPSP.N2PeriodicReplacementTaggedImageMeasure20260927.replacementTaggedPosterior_integral_decode
