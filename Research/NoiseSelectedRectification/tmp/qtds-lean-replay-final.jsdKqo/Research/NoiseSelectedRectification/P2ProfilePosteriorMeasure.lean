import Research.NoiseSelectedRectification.P2ProfileFullObservable
import Research.NoiseSelectedRectification.P1StratifiedTaggedPosteriorLaw

/-!
# Genuine posterior measures for the nonperiodic profile calibration

The profile proof already closes the full-space quotient for bounded
continuous observables. This module promotes that quotient to honest finite
posterior probability measures and to an ambient selected-sheet probability
measure. The latter is a pushforward of the normalized rescaled-sheet law:
it is not a fictitious Lebesgue density on the zero-area sheet.
-/

namespace VPSP.P2ProfilePosteriorMeasure

open Filter Topology MeasureTheory Set
open VPSP.P1UniformlySeparatedCleanFibreClass
open VPSP.P1UniformlySeparatedCleanFibreClass.UniformlySeparatedSimpleRootProfile
open VPSP.P2ProfileGaussianDensity
open VPSP.P2ProfileSheetEvidence
open VPSP.P2ProfileSheetObservable
open VPSP.P2ProfileFullObservable

noncomputable section

/-- The global evidence is formed from the one genuine ambient finite-noise density. -/
def profileEvidence (profile : UniformlySeparatedSimpleRootProfile) (epsilon : ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, profileDensity profile epsilon z ∂volume

theorem profileDensity_pos (profile : UniformlySeparatedSimpleRootProfile)
    (epsilon : ℝ) (z : ℝ × ℝ) : 0 < profileDensity profile epsilon z := by
  unfold profileDensity gaussianPrior profileLikelihood
  positivity

theorem profileEvidence_pos (profile : UniformlySeparatedSimpleRootProfile)
    (epsilon : ℝ) : 0 < profileEvidence profile epsilon := by
  unfold profileEvidence
  exact integral_pos_of_integrable_nonneg_nonzero
    (continuous_profileDensity profile epsilon)
    (integrable_profileDensity profile epsilon)
    (fun z => profileDensity_nonneg profile epsilon z)
    (profileDensity_pos profile epsilon (0, 0)).ne'

/-- The normalized density of the actual finite-noise posterior. -/
def profilePosteriorWeight (profile : UniformlySeparatedSimpleRootProfile)
    (epsilon : ℝ) (z : ℝ × ℝ) : ℝ :=
  profileDensity profile epsilon z / profileEvidence profile epsilon

theorem profilePosteriorWeight_nonneg (profile : UniformlySeparatedSimpleRootProfile)
    (epsilon : ℝ) (z : ℝ × ℝ) : 0 ≤ profilePosteriorWeight profile epsilon z :=
  div_nonneg (profileDensity_nonneg profile epsilon z) (profileEvidence_pos profile epsilon).le

theorem continuous_profilePosteriorWeight (profile : UniformlySeparatedSimpleRootProfile)
    (epsilon : ℝ) : Continuous (profilePosteriorWeight profile epsilon) := by
  unfold profilePosteriorWeight
  exact (continuous_profileDensity profile epsilon).div_const _

theorem integrable_profilePosteriorWeight (profile : UniformlySeparatedSimpleRootProfile)
    (epsilon : ℝ) : Integrable (profilePosteriorWeight profile epsilon) volume := by
  unfold profilePosteriorWeight
  exact (integrable_profileDensity profile epsilon).div_const _

theorem integral_profilePosteriorWeight_eq_one
    (profile : UniformlySeparatedSimpleRootProfile) (epsilon : ℝ) :
    ∫ z : ℝ × ℝ, profilePosteriorWeight profile epsilon z ∂volume = 1 := by
  unfold profilePosteriorWeight profileEvidence
  rw [MeasureTheory.integral_div]
  exact div_self (profileEvidence_pos profile epsilon).ne'

/-- The actual finite-noise posterior probability measure. -/
def profilePosteriorMeasure (profile : UniformlySeparatedSimpleRootProfile)
    (epsilon : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun z => ENNReal.ofReal (profilePosteriorWeight profile epsilon z))

theorem profilePosteriorMeasure_univ (profile : UniformlySeparatedSimpleRootProfile)
    (epsilon : ℝ) : profilePosteriorMeasure profile epsilon Set.univ = 1 := by
  unfold profilePosteriorMeasure
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (integrable_profilePosteriorWeight profile epsilon)
      (Filter.Eventually.of_forall (profilePosteriorWeight_nonneg profile epsilon)),
    integral_profilePosteriorWeight_eq_one]
  norm_num

theorem profilePosteriorMeasure_isProbability
    (profile : UniformlySeparatedSimpleRootProfile) (epsilon : ℝ) :
    IsProbabilityMeasure (profilePosteriorMeasure profile epsilon) :=
  ⟨profilePosteriorMeasure_univ profile epsilon⟩

/-- The rescaled selected-sheet limit density after exact evidence normalization. -/
def profileSheetRescaledLimitNormalizedDensity
    (profile : UniformlySeparatedSimpleRootProfile) (p : ℝ × ℝ) : ℝ :=
  profileSheetRescaledLimitDensity profile p /
    (∫ q : ℝ × ℝ, profileSheetRescaledLimitDensity profile q ∂volume)

theorem profileSheetRescaledLimitNormalizedDensity_nonneg
    (profile : UniformlySeparatedSimpleRootProfile) (p : ℝ × ℝ) :
    0 ≤ profileSheetRescaledLimitNormalizedDensity profile p :=
  div_nonneg (profileSheetRescaledLimitDensity_nonneg profile p)
    (profileSheetRescaledLimitDensity_integral_pos profile).le

theorem continuous_profileSheetRescaledLimitNormalizedDensity
    (profile : UniformlySeparatedSimpleRootProfile) :
    Continuous (profileSheetRescaledLimitNormalizedDensity profile) := by
  unfold profileSheetRescaledLimitNormalizedDensity
  exact (continuous_profileSheetRescaledLimitDensity profile).div_const _

theorem integrable_profileSheetRescaledLimitNormalizedDensity
    (profile : UniformlySeparatedSimpleRootProfile) :
    Integrable (profileSheetRescaledLimitNormalizedDensity profile) volume := by
  unfold profileSheetRescaledLimitNormalizedDensity
  exact (integrable_profileSheetRescaledLimitDensity profile).div_const _

theorem integral_profileSheetRescaledLimitNormalizedDensity_eq_one
    (profile : UniformlySeparatedSimpleRootProfile) :
    ∫ p : ℝ × ℝ, profileSheetRescaledLimitNormalizedDensity profile p ∂volume = 1 := by
  unfold profileSheetRescaledLimitNormalizedDensity
  rw [MeasureTheory.integral_div]
  exact div_self (profileSheetRescaledLimitDensity_integral_pos profile).ne'

/-- A genuine probability law on rescaled sheet coordinates. -/
def profileSheetRescaledLimitMeasure (profile : UniformlySeparatedSimpleRootProfile) :
    Measure (ℝ × ℝ) :=
  volume.withDensity (fun p => ENNReal.ofReal (profileSheetRescaledLimitNormalizedDensity profile p))

theorem profileSheetRescaledLimitMeasure_univ
    (profile : UniformlySeparatedSimpleRootProfile) :
    profileSheetRescaledLimitMeasure profile Set.univ = 1 := by
  unfold profileSheetRescaledLimitMeasure
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (integrable_profileSheetRescaledLimitNormalizedDensity profile)
      (Filter.Eventually.of_forall (profileSheetRescaledLimitNormalizedDensity_nonneg profile)),
    integral_profileSheetRescaledLimitNormalizedDensity_eq_one]
  norm_num

theorem profileSheetRescaledLimitMeasure_isProbability
    (profile : UniformlySeparatedSimpleRootProfile) :
    IsProbabilityMeasure (profileSheetRescaledLimitMeasure profile) :=
  ⟨profileSheetRescaledLimitMeasure_univ profile⟩

/-- The limiting probability measure in physical ambient coordinates. -/
def profileAmbientLimitMap (p : ℝ × ℝ) : ℝ × ℝ := (p.1, 0)

theorem continuous_profileAmbientLimitMap : Continuous profileAmbientLimitMap := by
  unfold profileAmbientLimitMap
  fun_prop

def profileAmbientLimitMeasure (profile : UniformlySeparatedSimpleRootProfile) :
    Measure (ℝ × ℝ) :=
  Measure.map profileAmbientLimitMap (profileSheetRescaledLimitMeasure profile)

theorem profileAmbientLimitMeasure_isProbability
    (profile : UniformlySeparatedSimpleRootProfile) :
    IsProbabilityMeasure (profileAmbientLimitMeasure profile) := by
  unfold profileAmbientLimitMeasure
  letI : IsProbabilityMeasure (profileSheetRescaledLimitMeasure profile) :=
    profileSheetRescaledLimitMeasure_isProbability profile
  exact Measure.isProbabilityMeasure_map
    continuous_profileAmbientLimitMap.measurable.aemeasurable

/-- Integration against the finite posterior measure is precisely the true full-space expectation. -/
theorem integral_test_profilePosteriorMeasure
    (profile : UniformlySeparatedSimpleRootProfile) (epsilon : ℝ)
    (test : ℝ × ℝ → ℝ) :
    (∫ z : ℝ × ℝ, test z ∂profilePosteriorMeasure profile epsilon) =
      profilePosteriorExpectation profile epsilon test := by
  have hmeas : Measurable (fun z : ℝ × ℝ =>
      ENNReal.ofReal (profilePosteriorWeight profile epsilon z)) :=
    (ENNReal.continuous_ofReal.comp
      (continuous_profilePosteriorWeight profile epsilon)).measurable
  have hfinite : ∀ᵐ z : ℝ × ℝ ∂volume,
      ENNReal.ofReal (profilePosteriorWeight profile epsilon z) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  unfold profilePosteriorMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hfinite]
  have htoReal : ∀ z : ℝ × ℝ,
      (ENNReal.ofReal (profilePosteriorWeight profile epsilon z)).toReal =
        profilePosteriorWeight profile epsilon z := fun z =>
    ENNReal.toReal_ofReal (profilePosteriorWeight_nonneg profile epsilon z)
  simp_rw [htoReal, smul_eq_mul]
  unfold profilePosteriorWeight profilePosteriorExpectation profileEvidence
  rw [← MeasureTheory.integral_div]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with z
  ring

/-- Integration against the ambient selected-sheet law is the explicit normal-Gram quotient. -/
theorem integral_test_profileAmbientLimitMeasure
    (profile : UniformlySeparatedSimpleRootProfile) (test : ℝ × ℝ → ℝ)
    (hcontinuous : Continuous test) :
    (∫ z : ℝ × ℝ, test z ∂profileAmbientLimitMeasure profile) =
      (∫ p : ℝ × ℝ, profileAmbientObservableLimitDensity profile test p ∂volume) /
        (∫ p : ℝ × ℝ, profileSheetRescaledLimitDensity profile p ∂volume) := by
  rw [show (∫ z : ℝ × ℝ, test z ∂profileAmbientLimitMeasure profile) =
      ∫ p : ℝ × ℝ, test (profileAmbientLimitMap p) ∂profileSheetRescaledLimitMeasure profile by
        unfold profileAmbientLimitMeasure
        exact integral_map continuous_profileAmbientLimitMap.measurable.aemeasurable
          hcontinuous.aestronglyMeasurable]
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (profileSheetRescaledLimitNormalizedDensity profile p)) :=
    (ENNReal.continuous_ofReal.comp
      (continuous_profileSheetRescaledLimitNormalizedDensity profile)).measurable
  have hfinite : ∀ᵐ p : ℝ × ℝ ∂volume,
      ENNReal.ofReal (profileSheetRescaledLimitNormalizedDensity profile p) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  unfold profileSheetRescaledLimitMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hfinite]
  have htoReal : ∀ p : ℝ × ℝ,
      (ENNReal.ofReal (profileSheetRescaledLimitNormalizedDensity profile p)).toReal =
        profileSheetRescaledLimitNormalizedDensity profile p := fun p =>
    ENNReal.toReal_ofReal (profileSheetRescaledLimitNormalizedDensity_nonneg profile p)
  simp_rw [htoReal, smul_eq_mul]
  unfold profileAmbientLimitMap profileSheetRescaledLimitNormalizedDensity
    profileAmbientObservableLimitDensity
  rw [← MeasureTheory.integral_div]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with p
  ring

/-- The named finite posterior laws converge on every bounded continuous test. -/
theorem profilePosteriorMeasure_test_tendsto_profileAmbientLimitMeasure
    (profile : UniformlySeparatedSimpleRootProfile) (test : ℝ × ℝ → ℝ)
    (hcontinuous : Continuous test) (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ => ∫ z : ℝ × ℝ, test z ∂profilePosteriorMeasure profile epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ z : ℝ × ℝ, test z ∂profileAmbientLimitMeasure profile)) := by
  rw [integral_test_profileAmbientLimitMeasure profile test hcontinuous]
  have hquot := profilePosteriorExpectation_tendsto_sheetLimit profile test hcontinuous bound hbound
  apply Tendsto.congr' ?_ hquot
  filter_upwards with epsilon
  exact (integral_test_profilePosteriorMeasure profile epsilon test).symm

/-- Bounded-Lipschitz convergence of actual finite posterior measures to the ambient sheet law. -/
theorem profilePosteriorMeasure_boundedLipschitzConverges
    (profile : UniformlySeparatedSimpleRootProfile) :
    VPSP.P1StratifiedTaggedPosteriorLaw.BoundedLipschitzConverges
      (profilePosteriorMeasure profile) (profileAmbientLimitMeasure profile) := by
  intro test htest
  exact profilePosteriorMeasure_test_tendsto_profileAmbientLimitMeasure profile test
    htest.2.continuous 1 htest.1

end

end VPSP.P2ProfilePosteriorMeasure

#print axioms VPSP.P2ProfilePosteriorMeasure.profilePosteriorMeasure_isProbability
#print axioms VPSP.P2ProfilePosteriorMeasure.profileAmbientLimitMeasure_isProbability
#print axioms VPSP.P2ProfilePosteriorMeasure.profilePosteriorMeasure_test_tendsto_profileAmbientLimitMeasure
#print axioms VPSP.P2ProfilePosteriorMeasure.profilePosteriorMeasure_boundedLipschitzConverges
