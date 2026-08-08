import Research.NoiseSelectedRectification.P1PlanarPosteriorLaw

/-!
# Explicit ambient limiting circle measure for the radial witness

This module is deliberately narrower than the still-open generic P1 theorem.
It constructs the candidate limiting law of the *specific* radial witness as a
countable mixture of pushforwards of normalized angular Lebesgue measure.
The measure is not inferred from positivity of a test functional.
-/

namespace VPSP.P1RadialLimitingMeasure

open Filter Topology MeasureTheory Set
open VPSP.GaussianRadialTwist
open VPSP.RadialTwistMidpointCausticTubeCoordinates
open VPSP.RadialTwistMidpointOneCircleFullNormal
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistMidpointCircleSeriesTannery
open VPSP.RadialTwistMidpointCausticVelocityAssembly
open VPSP.P1FullRadialTubeLaw
open VPSP.P1RadialCircleBranchLaw
open VPSP.P1PlanarObservableTubeLaw
open VPSP.P1PlanarPosteriorLaw

noncomputable section

/-- Lebesgue measure on one angular period, normalized to mass one. -/
def angularPeriodProbability : Measure ℝ :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹) •
    volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))

theorem angularPeriodProbability_univ : angularPeriodProbability Set.univ = 1 := by
  unfold angularPeriodProbability
  rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc]
  have hperiod : 0 < 2 * Real.pi := by positivity
  rw [sub_zero, ENNReal.ofReal_inv_of_pos hperiod]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hperiod) ENNReal.ofReal_ne_top

/-- The ambient measure carried by one midpoint-caustic circle.  It is a
pushforward, so its support is the actual planar circle rather than an index
label or a coordinate proxy. -/
def radialCircleLimitMeasure (r : ℝ) : Measure (ℝ × ℝ) :=
  angularPeriodProbability.map (fun phi => causticTubeCoordinate r (phi, 0))

private theorem measurable_radialCircleCoordinate (r : ℝ) :
    Measurable (fun phi : ℝ => causticTubeCoordinate r (phi, 0)) := by
  unfold causticTubeCoordinate
  fun_prop

theorem radialCircleLimitMeasure_univ (r : ℝ) :
    radialCircleLimitMeasure r Set.univ = 1 := by
  unfold radialCircleLimitMeasure
  rw [Measure.map_apply (measurable_radialCircleCoordinate r) MeasurableSet.univ]
  simpa using angularPeriodProbability_univ

/-- Integration against one circle pushforward is exactly the angular
average used by the already-proved source-space posterior calculation. -/
theorem integral_radialCircleLimitMeasure
    (test : (ℝ × ℝ) → ℝ) (hcontinuous : Continuous test) (r : ℝ) :
    (∫ x, test x ∂radialCircleLimitMeasure r) =
      (2 * Real.pi)⁻¹ * planarObservableCircleIntegral test r := by
  unfold radialCircleLimitMeasure
  rw [integral_map (measurable_radialCircleCoordinate r).aemeasurable
    hcontinuous.aestronglyMeasurable]
  unfold angularPeriodProbability
  rw [integral_smul_measure]
  have hperiod : 0 < 2 * Real.pi := by positivity
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hperiod.le)]
  simp only [smul_eq_mul]
  rfl

/-- Radius attached to each physical circle branch. -/
def physicalCircleRadius : PhysicalCircleBranch → ℝ
  | .inl z => Real.sqrt (integerCausticRadiusSq Real.pi z.1)
  | .inr n => Real.sqrt (positiveCausticRadiusSq Real.pi n)

/-- Normalized real mass of one physical circle in the limiting mixture. -/
def radialCircleWeight (branch : PhysicalCircleBranch) : ℝ :=
  fullCircleCoefficient branch /
    fullPhysicalIntegerPhaseTubeLimit Real.pi Real.pi_pos

theorem radialCircleWeight_pos (branch : PhysicalCircleBranch) : 0 < radialCircleWeight branch := by
  unfold radialCircleWeight
  exact div_pos (fullCircleCoefficient_pos branch) fullPhysicalIntegerPhaseTubeLimit_pi_pos

theorem radialCircleWeight_summable : Summable radialCircleWeight := by
  exact fullCircleCoefficient_summable.div_const _

theorem tsum_radialCircleWeight : (∑' branch, radialCircleWeight branch) = 1 := by
  rw [show radialCircleWeight = fun branch => fullCircleCoefficient branch /
      fullPhysicalIntegerPhaseTubeLimit Real.pi Real.pi_pos by rfl,
    tsum_div_const,
    tsum_fullCircleCoefficient_eq_fullPhysicalIntegerPhaseTubeLimit]
  exact div_self (ne_of_gt fullPhysicalIntegerPhaseTubeLimit_pi_pos)

theorem tsum_ennreal_radialCircleWeight :
    (∑' branch, ENNReal.ofReal (radialCircleWeight branch)) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun branch => (radialCircleWeight_pos branch).le)
    radialCircleWeight_summable, tsum_radialCircleWeight]
  norm_num

/-- The source-derived branch coefficient is the full-circle mass times the
normalized angular average.  This is the algebraic bridge between the
existing numerator theorem and the explicit ambient measure. -/
theorem fullCircleTestCoefficient_eq_fullCircleCoefficient_mul_angularAverage
    (test : (ℝ × ℝ) → ℝ) (branch : PhysicalCircleBranch) :
    fullCircleTestCoefficient test branch =
      fullCircleCoefficient branch *
        ((2 * Real.pi)⁻¹ * planarObservableCircleIntegral test (physicalCircleRadius branch)) := by
  cases branch with
  | inl z =>
      unfold fullCircleTestCoefficient fullCircleCoefficient physicalCircleRadius
        oneCircleFullTubeCoefficient
      have hperiod : 2 * Real.pi ≠ 0 := by positivity
      field_simp
  | inr n =>
      unfold fullCircleTestCoefficient fullCircleCoefficient physicalCircleRadius
        positiveCircleCoefficient oneCircleFullTubeCoefficient
      have hperiod : 2 * Real.pi ≠ 0 := by positivity
      field_simp

/-- The literal ambient radial limiting law: a countable mixture of actual
circle pushforwards with the coefficients obtained from the source posterior.
This definition does not rely on Riesz representation. -/
def radialLimitingMeasure : Measure (ℝ × ℝ) :=
  Measure.sum fun branch =>
    ENNReal.ofReal (radialCircleWeight branch) •
      radialCircleLimitMeasure (physicalCircleRadius branch)

theorem radialLimitingMeasure_univ : radialLimitingMeasure Set.univ = 1 := by
  unfold radialLimitingMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [Measure.smul_apply, radialCircleLimitMeasure_univ, smul_eq_mul, mul_one]
  exact tsum_ennreal_radialCircleWeight

/-- The explicit mixture is a genuine probability measure. -/
theorem radialLimitingMeasure_isProbability : IsProbabilityMeasure radialLimitingMeasure :=
  ⟨radialLimitingMeasure_univ⟩

/-- The explicit ambient mixture represents exactly the normalized limiting
functional already obtained by the source-space posterior calculation. -/
theorem integral_radialLimitingMeasure_eq_normalizedFullCircleTestCoefficient
    (test : (ℝ × ℝ) → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ x : ℝ × ℝ, ‖test x‖ ≤ bound) :
    (∫ x, test x ∂radialLimitingMeasure) =
      (∑' branch, fullCircleTestCoefficient test branch) /
        fullPhysicalIntegerPhaseTubeLimit Real.pi Real.pi_pos := by
  letI : IsProbabilityMeasure radialLimitingMeasure := radialLimitingMeasure_isProbability
  have hintegrable : Integrable test radialLimitingMeasure :=
    Integrable.of_bound hcontinuous.aestronglyMeasurable bound
      (ae_of_all _ hbound)
  unfold radialLimitingMeasure
  rw [integral_sum_measure hintegrable]
  calc
    (∑' branch, ∫ x, test x ∂ENNReal.ofReal (radialCircleWeight branch) •
        radialCircleLimitMeasure (physicalCircleRadius branch)) =
        ∑' branch, fullCircleTestCoefficient test branch /
          fullPhysicalIntegerPhaseTubeLimit Real.pi Real.pi_pos := by
      apply tsum_congr
      intro branch
      rw [integral_smul_measure,
        integral_radialCircleLimitMeasure test hcontinuous (physicalCircleRadius branch),
        ENNReal.toReal_ofReal (radialCircleWeight_pos branch).le,
        fullCircleTestCoefficient_eq_fullCircleCoefficient_mul_angularAverage]
      unfold radialCircleWeight
      simp only [smul_eq_mul]
      field_simp [ne_of_gt fullPhysicalIntegerPhaseTubeLimit_pi_pos]
    _ = (∑' branch, fullCircleTestCoefficient test branch) /
          fullPhysicalIntegerPhaseTubeLimit Real.pi Real.pi_pos := by
      rw [tsum_div_const]

/-- The actual radial posterior converges, on every bounded continuous
ambient-plane test, to the explicitly constructed probability measure. -/
theorem midpointPosteriorTestExpectation_tendsto_radialLimitingMeasure
    (test : (ℝ × ℝ) → ℝ) (hcontinuous : Continuous test)
    (bound : ℝ) (hbound : ∀ x : ℝ × ℝ, ‖test x‖ ≤ bound) :
    Tendsto (midpointPosteriorTestExpectation test)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x, test x ∂radialLimitingMeasure)) := by
  rw [integral_radialLimitingMeasure_eq_normalizedFullCircleTestCoefficient
    test hcontinuous bound hbound]
  exact midpointPosteriorTestExpectation_tendsto test hcontinuous bound hbound

end
end VPSP.P1RadialLimitingMeasure
