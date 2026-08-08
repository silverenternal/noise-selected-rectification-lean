import Mathlib.MeasureTheory.Measure.Tight
import Research.NoiseSelectedRectification.P1EscapingPosteriorNonTightness

/-!
# A genuine non-tight posterior family for the P1 sharpness witness

The escaping example already gives quantitative real-valued masses of every
compact set.  This file turns those quantities into actual `withDensity`
probability measures and proves that the explicitly sampled small-noise family
is not tight in Mathlib's standard sense.  Thus the negative P1 result is not
only a divergent local-coefficient calculation or an informal statement that
mass ``escapes''.  It is a non-tight family of normalized Gaussian posteriors
for one globally smooth forward map.

The conclusion concerns the positive schedule `escapingNoise (N + 1)` only.
No zero-noise density is manufactured in order to state a sequence of
probability measures.
-/

namespace VPSP.P1EscapingPosteriorMeasureTightness

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
open VPSP.P1EscapingPosteriorCounterexample
open VPSP.P1EscapingPosteriorModel
open VPSP.P1EscapingPosteriorNonTightness

noncomputable section

/-- The actual normalized posterior density, with its evidence retained in
the definition rather than replaced by a branchwise asymptotic constant. -/
def escapingPosteriorDensity (epsilon : ℝ) (x : ℝ) : ℝ :=
  escapingUnnormalizedDensity epsilon x / escapingEvidence epsilon

/-- The genuine finite-noise posterior measure used in the sharpness result. -/
def escapingPosteriorMeasure (epsilon : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (escapingPosteriorDensity epsilon x))

theorem escapingPosteriorDensity_nonneg (epsilon x : ℝ) :
    0 ≤ escapingPosteriorDensity epsilon x := by
  unfold escapingPosteriorDensity
  exact div_nonneg (escapingUnnormalizedDensity_nonneg epsilon x)
    (escapingEvidence_nonneg epsilon)

theorem integrable_escapingPosteriorDensity {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Integrable (escapingPosteriorDensity epsilon) := by
  unfold escapingPosteriorDensity
  exact (escapingUnnormalizedDensity_integrable hepsilon).div_const _

theorem integral_escapingPosteriorDensity_eq_one {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ x : ℝ, escapingPosteriorDensity epsilon x) = 1 := by
  unfold escapingPosteriorDensity escapingEvidence
  rw [MeasureTheory.integral_div]
  exact div_self (ne_of_gt (escapingEvidence_pos hepsilon))

/-- Every positive-noise measure is a genuine probability measure. -/
theorem escapingPosteriorMeasure_univ {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    escapingPosteriorMeasure epsilon Set.univ = 1 := by
  unfold escapingPosteriorMeasure
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (integrable_escapingPosteriorDensity hepsilon)
      (Filter.Eventually.of_forall (escapingPosteriorDensity_nonneg epsilon)),
    integral_escapingPosteriorDensity_eq_one hepsilon]
  norm_num

theorem escapingPosteriorMeasure_isProbability {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    IsProbabilityMeasure (escapingPosteriorMeasure epsilon) :=
  ⟨escapingPosteriorMeasure_univ hepsilon⟩

/-- On every measurable event, the actual measure agrees with the previously
proved real-valued normalized posterior mass. -/
theorem escapingPosteriorMeasure_apply {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (s : Set ℝ) (hs : MeasurableSet s) :
    escapingPosteriorMeasure epsilon s = ENNReal.ofReal (escapingPosteriorMass epsilon s) := by
  have hintegrable : Integrable (s.indicator (escapingPosteriorDensity epsilon)) :=
    (integrable_escapingPosteriorDensity hepsilon).integrableOn.integrable_indicator hs
  have hnonneg : 0 ≤ᵐ[volume] s.indicator (escapingPosteriorDensity epsilon) := by
    filter_upwards with x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      exact escapingPosteriorDensity_nonneg epsilon x
    · simp [hx]
  have hconvert := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hintegrable hnonneg
  have hindicator :
      (fun x : ℝ => ENNReal.ofReal (s.indicator (escapingPosteriorDensity epsilon) x)) =
        s.indicator (fun x => ENNReal.ofReal (escapingPosteriorDensity epsilon x)) := by
    funext x
    by_cases hx : x ∈ s <;> simp [hx]
  unfold escapingPosteriorMeasure
  rw [MeasureTheory.withDensity_apply _ hs, ← MeasureTheory.lintegral_indicator hs,
    ← hindicator, ← hconvert, MeasureTheory.integral_indicator hs]
  unfold escapingPosteriorMass escapingPosteriorDensity
  rw [MeasureTheory.integral_div]
  ring_nf

/-- The explicit positive-noise subsequence used by the sharpness proof.
Using `N + 1` avoids a fictitious zero-noise probability measure at index
zero. -/
def escapingPosteriorSequence (N : ℕ) : Measure ℝ :=
  escapingPosteriorMeasure (escapingNoise (N + 1))

theorem escapingPosteriorSequence_isProbability (N : ℕ) :
    IsProbabilityMeasure (escapingPosteriorSequence N) := by
  unfold escapingPosteriorSequence
  apply escapingPosteriorMeasure_isProbability
  exact escapingNoise_pos (N + 1) (Nat.succ_pos _)

/-- **Sharpness in standard measure-theoretic form.** The posterior family
along the explicit escaping schedule is not tight.  A proposed P1 theorem
therefore cannot replace its global intrinsic tail condition by branchwise
clean asymptotics alone. -/
theorem not_isTightMeasureSet_range_escapingPosteriorSequence :
    ¬ IsTightMeasureSet (Set.range escapingPosteriorSequence) := by
  intro htight
  let half : ENNReal := ENNReal.ofReal (1 / 2 : ℝ)
  have hhalf_pos : 0 < half := by
    dsimp [half]
    positivity
  obtain ⟨K, hKcompact, hKcomplement⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight half hhalf_pos
  obtain ⟨N0, hN0⟩ := compact_posterior_mass_eventually_lt_of_isCompact K hKcompact
    (eta := (1 / 2 : ℝ)) (by norm_num)
  let N : ℕ := N0 + 1
  have hNge : N0 ≤ N := Nat.le_succ _
  have hnoise_pos : 0 < escapingNoise N :=
    escapingNoise_pos N (Nat.succ_pos _)
  have hKreal : escapingPosteriorMass (escapingNoise N) K < 1 / 2 := hN0 N hNge
  have hKmeasure : escapingPosteriorSequence (N - 1) K < half := by
    have hNsub : N - 1 + 1 = N := by
      dsimp [N]
    unfold escapingPosteriorSequence
    rw [hNsub, escapingPosteriorMeasure_apply hnoise_pos K hKcompact.measurableSet]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : 0 < (1 / 2 : ℝ))).mpr hKreal
  have hsequence_mem : escapingPosteriorSequence (N - 1) ∈ Set.range escapingPosteriorSequence :=
    ⟨N - 1, rfl⟩
  have hcomplement : escapingPosteriorSequence (N - 1) Kᶜ ≤ half :=
    hKcomplement (escapingPosteriorSequence (N - 1)) hsequence_mem
  letI : IsProbabilityMeasure (escapingPosteriorSequence (N - 1)) :=
    escapingPosteriorSequence_isProbability (N - 1)
  have hsum := prob_add_prob_compl (μ := escapingPosteriorSequence (N - 1))
    hKcompact.measurableSet
  have hstrict :
      escapingPosteriorSequence (N - 1) K +
        escapingPosteriorSequence (N - 1) Kᶜ < 1 := by
    calc
      escapingPosteriorSequence (N - 1) K +
          escapingPosteriorSequence (N - 1) Kᶜ < half + half :=
        ENNReal.add_lt_add_of_lt_of_le (by finiteness) hKmeasure hcomplement
      _ = 1 := by
        dsimp [half]
        rw [← ENNReal.ofReal_add (by norm_num : 0 ≤ (1 / 2 : ℝ))
          (by norm_num : 0 ≤ (1 / 2 : ℝ))]
        norm_num
  exact (ne_of_lt hstrict) hsum

end

end VPSP.P1EscapingPosteriorMeasureTightness

#print axioms VPSP.P1EscapingPosteriorMeasureTightness.escapingPosteriorMeasure_isProbability
#print axioms VPSP.P1EscapingPosteriorMeasureTightness.escapingPosteriorMeasure_apply
#print axioms VPSP.P1EscapingPosteriorMeasureTightness.not_isTightMeasureSet_range_escapingPosteriorSequence
