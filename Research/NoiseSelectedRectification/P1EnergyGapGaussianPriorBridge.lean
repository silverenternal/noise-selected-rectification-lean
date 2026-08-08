import Research.NoiseSelectedRectification.P1EnergyGapPosteriorTail
import Research.NoiseSelectedRectification.P1MixedCodimensionPolynomialWitness
import Research.NoiseSelectedRectification.PlanarGaussianAffineKernelDisintegration

/-!
# Exact Gaussian-prior bridge for energy-gap posterior tails

`P1EnergyGapPosteriorTail` is deliberately formulated for a genuine
probability prior.  The mixed polynomial witness writes the same prior as an
unnormalized Lebesgue density.  This file proves the missing measure-level
identity: the planar standard Gaussian is exactly the normalized version of
that density, and its likelihood posterior therefore agrees with the
mixed-witness posterior after normalization.

No density equality is postulated.  The prior measure equality comes from
the certified affine-Gaussian pushforward law, and the integral identities
then use Mathlib's `withDensity` change-of-measure theorem.
-/

namespace VPSP.P1EnergyGapGaussianPriorBridge

open Filter Topology MeasureTheory Set ProbabilityTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.P1EnergyGapComplement
open VPSP.P1EnergyGapPosteriorTail
open VPSP.P1MixedCodimensionPolynomialWitness
open VPSP.PlanarGaussianAffineKernelDisintegration
open VPSP.RadialTwistPositiveNoisePosterior

noncomputable section

abbrev Point : Type := ℝ × ℝ

/-- The actual standard-Gaussian prior is the affine pushforward at unit
variance, hence precisely the unit planar additive Gaussian law. -/
theorem standardGaussianMeasure_eq_unitAdditiveGaussian :
    standardGaussianMeasure =
      volume.withDensity (additiveGaussianKernel 1 (0, 0)) := by
  calc
    standardGaussianMeasure =
        Measure.map (fun w : Point => (0, 0) + (1 : ℝ) • w) standardGaussianMeasure := by
      rw [show (fun w : Point => (0, 0) + (1 : ℝ) • w) = id by
        funext w
        simp]
      exact Measure.map_id.symm
    _ = volume.withDensity (additiveGaussianKernel 1 (0, 0)) :=
      by
        simpa only [one_pow] using
          (map_affine_standardGaussianMeasure (s := (1 : ℝ)) (by norm_num) (0, 0))

theorem measurable_unitAdditiveGaussianKernel :
    Measurable (additiveGaussianKernel 1 (0, 0)) := by
  unfold additiveGaussianKernel additiveGaussianKernelReal radiusSquared
  fun_prop

/-- The real density of the probability prior is the normalized version of
the witness's Gaussian prior, pointwise and with the exact factor. -/
theorem unitAdditiveGaussianKernelReal_eq_normalizedGaussianPrior (x : Point) :
    additiveGaussianKernelReal 1 (0, 0) x =
      (2 * Real.pi)⁻¹ * gaussianPrior x := by
  unfold additiveGaussianKernelReal gaussianPrior radiusSquared
  simp

theorem unitAdditiveGaussianKernel_toReal_eq_normalizedGaussianPrior (x : Point) :
    (additiveGaussianKernel 1 (0, 0) x).toReal =
      (2 * Real.pi)⁻¹ * gaussianPrior x := by
  unfold additiveGaussianKernel
  rw [ENNReal.toReal_ofReal]
  · exact unitAdditiveGaussianKernelReal_eq_normalizedGaussianPrior x
  · unfold additiveGaussianKernelReal
    positivity

/-- Exact change of measure from the actual probability prior to the
unnormalized witness density.  This is valid for every integrand and every
measurable region; it is not a posterior-specific rewrite. -/
theorem standardGaussian_setIntegral_eq_normalizedGaussianPrior
    (f : Point → ℝ) (region : Set Point) (hregion : MeasurableSet region) :
    (∫ x in region, f x ∂standardGaussianMeasure) =
      (2 * Real.pi)⁻¹ * ∫ x in region, gaussianPrior x * f x ∂volume := by
  rw [standardGaussianMeasure_eq_unitAdditiveGaussian]
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    measurable_unitAdditiveGaussianKernel
    (by filter_upwards with x; simp [additiveGaussianKernel]) f hregion]
  have hpoint : ∀ x : Point,
      (additiveGaussianKernel 1 (0, 0) x).toReal • f x =
        (2 * Real.pi)⁻¹ * (gaussianPrior x * f x) := by
    intro x
    rw [unitAdditiveGaussianKernel_toReal_eq_normalizedGaussianPrior]
    simp only [smul_eq_mul]
    ring
  simp_rw [hpoint]
  change (∫ x, (2 * Real.pi)⁻¹ * (gaussianPrior x * f x) ∂volume.restrict region) =
    (2 * Real.pi)⁻¹ * ∫ x, gaussianPrior x * f x ∂volume.restrict region
  rw [integral_const_mul]

/-- The generic energy-gap evidence under the actual standard-Gaussian prior
is exactly the normalized version of the witness's literal evidence. -/
theorem standardGaussian_energyGapEvidence_eq_mixedEvidence (epsilon : ℝ) :
    energyGapEvidence standardGaussianMeasure mixedEnergy epsilon =
      (2 * Real.pi)⁻¹ * mixedEvidence epsilon := by
  have h := standardGaussian_setIntegral_eq_normalizedGaussianPrior
    (fun x : Point => energyGapLikelihood mixedEnergy epsilon x) Set.univ
    MeasurableSet.univ
  simpa [energyGapEvidence, mixedEvidence, mixedPosteriorDensity,
    energyGapLikelihood, ambientLikelihood, mul_assoc] using h

/-- The same exact conversion holds for every literal event numerator. -/
theorem standardGaussian_energyGapRegionNumerator_eq_mixedPosteriorDensity
    (epsilon : ℝ) (region : Set Point) (hregion : MeasurableSet region) :
    (∫ x in region, energyGapLikelihood mixedEnergy epsilon x ∂standardGaussianMeasure) =
      (2 * Real.pi)⁻¹ *
        ∫ x in region, mixedPosteriorDensity epsilon x ∂volume := by
  have h := standardGaussian_setIntegral_eq_normalizedGaussianPrior
    (fun x : Point => energyGapLikelihood mixedEnergy epsilon x) region hregion
  simpa [mixedPosteriorDensity, energyGapLikelihood, ambientLikelihood, mul_assoc] using h

/-- Normalization cancels the common, certified Gaussian constant.  Thus the
probability-prior posterior and the mixed witness's normalized density give
the same mass to every literal measurable region. -/
theorem standardGaussian_energyGapPosteriorRegionWeight_eq_mixedPosteriorWeight_mass
    (epsilon : ℝ) (region : Set Point) (hregion : MeasurableSet region) :
    energyGapPosteriorRegionWeight standardGaussianMeasure mixedEnergy epsilon region =
      ∫ x in region, mixedPosteriorWeight epsilon x ∂volume := by
  have hC_pos : 0 < (2 * Real.pi : ℝ)⁻¹ := by positivity
  have hC_ne : (2 * Real.pi : ℝ)⁻¹ ≠ 0 := ne_of_gt hC_pos
  have hEvidence_ne : mixedEvidence epsilon ≠ 0 := (mixedEvidence_pos epsilon).ne'
  unfold energyGapPosteriorRegionWeight
  rw [standardGaussian_energyGapRegionNumerator_eq_mixedPosteriorDensity epsilon region hregion,
    standardGaussian_energyGapEvidence_eq_mixedEvidence]
  calc
    ((2 * Real.pi)⁻¹ * ∫ x in region, mixedPosteriorDensity epsilon x ∂volume) /
        ((2 * Real.pi)⁻¹ * mixedEvidence epsilon) =
        (∫ x in region, mixedPosteriorDensity epsilon x ∂volume) / mixedEvidence epsilon := by
      field_simp [hC_ne, hEvidence_ne]
    _ = ∫ x in region, mixedPosteriorWeight epsilon x ∂volume := by
      unfold mixedPosteriorWeight
      rw [integral_div]

/-- The witness's actual local evidence lower bound becomes an eventual
evidence lower bound for the genuine probability prior. -/
theorem standardGaussian_energyGapEvidence_lower_linear_eventually :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ((2 * Real.pi)⁻¹ * (2 * Real.exp (-(3 / 2 : ℝ)))) * epsilon ^ (1 : ℕ) ≤
        energyGapEvidence standardGaussianMeasure mixedEnergy epsilon := by
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
    with epsilon hepsilon
  rw [standardGaussian_energyGapEvidence_eq_mixedEvidence]
  have hlocal := mixedEvidence_lower_linear hepsilon.1 hepsilon.2
  calc
    ((2 * Real.pi)⁻¹ * (2 * Real.exp (-(3 / 2 : ℝ)))) * epsilon ^ (1 : ℕ) =
        (2 * Real.pi)⁻¹ * (2 * epsilon * Real.exp (-(3 / 2 : ℝ))) := by ring
    _ ≤ (2 * Real.pi)⁻¹ * mixedEvidence epsilon :=
      mul_le_mul_of_nonneg_left hlocal (by positivity)

/-- The global probability-prior energy-gap theorem applies directly to the
literal outside region of the mixed polynomial witness. -/
theorem standardGaussian_outsideNormalWindows_energyGapPosterior_tendsto_zero :
    Tendsto
      (fun epsilon : ℝ =>
        energyGapPosteriorRegionWeight standardGaussianMeasure mixedEnergy epsilon
          outsideNormalWindows)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply energyGapPosteriorRegionWeight_tendsto_zero_of_eventual_evidence
    standardGaussianMeasure (by
      unfold mixedEnergy mixedForward
      fun_prop) mixedEnergy_nonneg
    (by norm_num : (0 : ℝ) < 9 / 16)
    (by positivity : 0 < (2 * Real.pi)⁻¹ * (2 * Real.exp (-(3 / 2 : ℝ))))
    (1 : ℕ) outsideNormalWindows measurableSet_outsideNormalWindows
    (fun x hx => mixedEnergy_ge_nine_sixteenths_on_outsideNormalWindows hx)
    standardGaussian_energyGapEvidence_lower_linear_eventually

/-- Re-expressing the certified probability-prior result gives the original
mixed-witness outside mass; this is an exact posterior identity, not merely
a common upper bound. -/
theorem mixedPosteriorWeight_outsideNormalWindows_mass_tendsto_zero_via_probability_prior :
    Tendsto
      (fun epsilon : ℝ =>
        ∫ x in outsideNormalWindows, mixedPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply standardGaussian_outsideNormalWindows_energyGapPosterior_tendsto_zero.congr'
  filter_upwards with epsilon
  exact standardGaussian_energyGapPosteriorRegionWeight_eq_mixedPosteriorWeight_mass
    epsilon outsideNormalWindows measurableSet_outsideNormalWindows

end

end VPSP.P1EnergyGapGaussianPriorBridge

#print axioms
  VPSP.P1EnergyGapGaussianPriorBridge.standardGaussianMeasure_eq_unitAdditiveGaussian
#print axioms
  VPSP.P1EnergyGapGaussianPriorBridge.standardGaussian_setIntegral_eq_normalizedGaussianPrior
#print axioms
  VPSP.P1EnergyGapGaussianPriorBridge.standardGaussian_energyGapPosteriorRegionWeight_eq_mixedPosteriorWeight_mass
#print axioms
  VPSP.P1EnergyGapGaussianPriorBridge.standardGaussian_outsideNormalWindows_energyGapPosterior_tendsto_zero
#print axioms
  VPSP.P1EnergyGapGaussianPriorBridge.mixedPosteriorWeight_outsideNormalWindows_mass_tendsto_zero_via_probability_prior
