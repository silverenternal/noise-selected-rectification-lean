import Research.NoiseSelectedRectification.GaussianRadialTwistFlow

/-!
# Weak continuity equation for the explicit Gaussian radial flow

This module proves a genuine weak conservation identity for the explicit
radial-twist flow.  Its test class consists of bounded, globally Lipschitz
`C¹` functions.  The proof differentiates each classical trajectory, controls
the difference quotients by the transported `L²` velocity, and applies
dominated convergence.

The conclusion concerns this explicit Gaussian-preserving flow only.  It does
not identify an OU-rectification endpoint, construct a regular Lagrangian
flow for a conditional velocity, or prove uniqueness of any weak equation.
-/

namespace VPSP.GaussianRadialTwistWeakContinuity

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianRadialTwistProbability
open VPSP.GaussianRadialTwistFlow

noncomputable section

/-- A concrete weak test class.  Compactly supported `C¹` tests belong to
this class once their standard finite-dimensional boundedness and global
Lipschitz estimates have been supplied. -/
structure WeakC1Test where
  toFun : ℝ × ℝ → ℝ
  contDiff : ContDiff ℝ 1 toFun
  lipschitzConstant : ℝ≥0
  lipschitz : LipschitzWith lipschitzConstant toFun
  valueBound : ℝ
  norm_le_valueBound : ∀ z, ‖toFun z‖ ≤ valueBound

instance : CoeFun WeakC1Test (fun _ => ℝ × ℝ → ℝ) := ⟨WeakC1Test.toFun⟩

theorem WeakC1Test.continuous (φ : WeakC1Test) : Continuous φ :=
  φ.contDiff.continuous

theorem WeakC1Test.integrable (φ : WeakC1Test) :
    Integrable φ standardGaussianMeasure := by
  apply Integrable.of_bound φ.continuous.aestronglyMeasurable φ.valueBound
  exact Filter.Eventually.of_forall φ.norm_le_valueBound

theorem continuous_flow_timeSlice (κ t : ℝ) : Continuous (flow κ t) := by
  unfold flow affineRadialTwist affineProfile radialTwist rotate radiusSquared
  fun_prop

theorem WeakC1Test.integrable_comp_flow (φ : WeakC1Test) (κ t : ℝ) :
    Integrable (fun z => φ (flow κ t z)) standardGaussianMeasure := by
  apply Integrable.of_bound
    (φ.continuous.comp (continuous_flow_timeSlice κ t)).aestronglyMeasurable φ.valueBound
  exact Filter.Eventually.of_forall fun z => φ.norm_le_valueBound (flow κ t z)

/-- The law curve carried by the explicit flow. -/
def marginalLaw (κ t : ℝ) : Measure (ℝ × ℝ) :=
  Measure.map (flow κ t) standardGaussianMeasure

theorem marginalLaw_eq_standardGaussian (κ t : ℝ) :
    marginalLaw κ t = standardGaussianMeasure :=
  flow_measurePreserving_standardGaussian κ t |>.map_eq

/-- Weak observable evaluated along Lagrangian trajectories. -/
def weakObservable (φ : WeakC1Test) (κ t : ℝ) : ℝ :=
  ∫ z, φ (flow κ t z) ∂standardGaussianMeasure

theorem weakObservable_eq_initial (φ : WeakC1Test) (κ t : ℝ) :
    weakObservable φ κ t = ∫ z, φ z ∂standardGaussianMeasure := by
  unfold weakObservable
  have hmap := integral_map_of_stronglyMeasurable
    (μ := standardGaussianMeasure)
    (flow_measurePreserving_standardGaussian κ t).measurable φ.continuous.stronglyMeasurable
  rw [(flow_measurePreserving_standardGaussian κ t).map_eq] at hmap
  exact hmap.symm

/-- Pointwise chain rule along every classical radial-flow trajectory. -/
theorem hasDerivAt_test_along_flow (φ : WeakC1Test) (κ t : ℝ) (z : ℝ × ℝ) :
    HasDerivAt (fun s => φ (flow κ s z))
      ((fderiv ℝ φ (flow κ t z)) (velocity κ (flow κ t z))) t := by
  have hφ : HasFDerivAt φ (fderiv ℝ φ (flow κ t z)) (flow κ t z) :=
    (φ.contDiff.differentiable (by norm_num)).differentiableAt.hasFDerivAt
  simpa only [Function.comp_def] using
    hφ.comp_hasDerivAt t (hasDerivAt_flow κ t z)

def testSecant (φ : WeakC1Test) (κ t h : ℝ) (z : ℝ × ℝ) : ℝ :=
  h⁻¹ * (φ (flow κ (t + h) z) - φ (flow κ t z))

def advectiveDerivative (φ : WeakC1Test) (κ t : ℝ) (z : ℝ × ℝ) : ℝ :=
  (fderiv ℝ φ (flow κ t z)) (velocity κ (flow κ t z))

theorem testSecant_tendsto_advectiveDerivative
    (φ : WeakC1Test) (κ t : ℝ) (z : ℝ × ℝ) :
    Tendsto (fun h => testSecant φ κ t h z) (𝓝[≠] (0 : ℝ))
      (𝓝 (advectiveDerivative φ κ t z)) := by
  simpa [testSecant, advectiveDerivative, smul_eq_mul, add_comm] using
    (hasDerivAt_test_along_flow φ κ t z).tendsto_slope_zero

/-- A reusable domination gate for differentiating weak observables. -/
theorem norm_testSecant_le (φ : WeakC1Test) (κ t h : ℝ) (z : ℝ × ℝ)
    (hh : h ≠ 0) :
    ‖testSecant φ κ t h z‖ ≤
      2 * φ.lipschitzConstant * ‖velocity κ (flow κ t z)‖ := by
  have hflow : flow κ (t + h) z = flow κ h (flow κ t z) := by
    rw [add_comm]
    exact flow_add κ h t z
  have hlip := φ.lipschitz.norm_sub_le (flow κ (t + h) z) (flow κ t z)
  have hsec := norm_flow_secant_le_two_velocity κ h (flow κ t z) hh
  rw [hflow] at hlip
  simp only [flow_zero_apply] at hsec
  unfold testSecant
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |h⁻¹| * |φ (flow κ (t + h) z) - φ (flow κ t z)| ≤
        |h⁻¹| * (φ.lipschitzConstant *
          ‖flow κ h (flow κ t z) - flow κ t z‖) := by
      gcongr
      simpa [Real.norm_eq_abs, hflow] using hlip
    _ = φ.lipschitzConstant *
        ‖h⁻¹ • (flow κ h (flow κ t z) - flow κ 0 (flow κ t z))‖ := by
      simp only [flow_zero_apply, norm_smul, Real.norm_eq_abs]
      ring
    _ ≤ φ.lipschitzConstant * (2 * ‖velocity κ (flow κ t z)‖) := by
      gcongr
      simpa only [flow_zero_apply] using hsec
    _ = 2 * φ.lipschitzConstant * ‖velocity κ (flow κ t z)‖ := by ring

theorem integrable_advective_bound (φ : WeakC1Test) (κ t : ℝ) :
    Integrable (fun z => 2 * φ.lipschitzConstant * ‖velocity κ (flow κ t z)‖)
      standardGaussianMeasure := by
  have hvLp := (velocity_memLp_two κ).comp_measurePreserving
    (flow_measurePreserving_standardGaussian κ t)
  have hvInt : Integrable (fun z => velocity κ (flow κ t z))
      standardGaussianMeasure := by
    simpa [Function.comp_def] using hvLp.integrable (by norm_num)
  simpa using hvInt.norm.const_mul (2 * (φ.lipschitzConstant : ℝ))

theorem integral_testSecant_eq_zero
    (φ : WeakC1Test) (κ t h : ℝ) (_hh : h ≠ 0) :
    ∫ z, testSecant φ κ t h z ∂standardGaussianMeasure = 0 := by
  unfold testSecant
  rw [integral_const_mul, integral_sub (φ.integrable_comp_flow κ (t + h))
    (φ.integrable_comp_flow κ t)]
  rw [show (∫ z, φ (flow κ (t + h) z) ∂standardGaussianMeasure) =
      weakObservable φ κ (t + h) by rfl,
    show (∫ z, φ (flow κ t z) ∂standardGaussianMeasure) =
      weakObservable φ κ t by rfl]
  rw [weakObservable_eq_initial, weakObservable_eq_initial, sub_self, mul_zero]

/-- The integrated advective derivative vanishes.  This is obtained by
dominated convergence from the real trajectory chain rule and exact measure
preservation, rather than by a formal divergence symbol. -/
theorem integral_advectiveDerivative_eq_zero (φ : WeakC1Test) (κ t : ℝ) :
    ∫ z, advectiveDerivative φ κ t z ∂standardGaussianMeasure = 0 := by
  have hmeas : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ),
      AEStronglyMeasurable (testSecant φ κ t h) standardGaussianMeasure := by
    filter_upwards with h
    unfold testSecant
    exact (((φ.continuous.comp (continuous_flow_timeSlice κ (t + h))).sub
      (φ.continuous.comp (continuous_flow_timeSlice κ t))).const_mul h⁻¹).aestronglyMeasurable
  have hbound : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ), ∀ᵐ z ∂standardGaussianMeasure,
      ‖testSecant φ κ t h z‖ ≤
        2 * φ.lipschitzConstant * ‖velocity κ (flow κ t z)‖ := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : h ≠ 0 := by simpa using hh
    exact Filter.Eventually.of_forall fun z => norm_testSecant_le φ κ t h z hh0
  have hpointwise : ∀ᵐ z ∂standardGaussianMeasure,
      Tendsto (fun h => testSecant φ κ t h z) (𝓝[≠] (0 : ℝ))
        (𝓝 (advectiveDerivative φ κ t z)) :=
    Filter.Eventually.of_forall (testSecant_tendsto_advectiveDerivative φ κ t)
  have hdc : Tendsto
      (fun h => ∫ z, testSecant φ κ t h z ∂standardGaussianMeasure)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (∫ z, advectiveDerivative φ κ t z ∂standardGaussianMeasure)) := by
    exact tendsto_integral_filter_of_dominated_convergence
      (fun z => 2 * φ.lipschitzConstant * ‖velocity κ (flow κ t z)‖)
      hmeas hbound (integrable_advective_bound φ κ t) hpointwise
  have hzero : Tendsto
      (fun h => ∫ z, testSecant φ κ t h z ∂standardGaussianMeasure)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : h ≠ 0 := by simpa using hh
    exact (integral_testSecant_eq_zero φ κ t h hh0).symm
  exact tendsto_nhds_unique hdc hzero

theorem hasDerivAt_weakObservable_zero (φ : WeakC1Test) (κ t : ℝ) :
    HasDerivAt (weakObservable φ κ) 0 t := by
  have heq : weakObservable φ κ =
      fun _ => ∫ z, φ z ∂standardGaussianMeasure := by
    funext s
    exact weakObservable_eq_initial φ κ s
  rw [heq]
  exact hasDerivAt_const t _

/-- Lagrangian form of the weak continuity equation. -/
theorem weakContinuityEquation (φ : WeakC1Test) (κ t : ℝ) :
    HasDerivAt (weakObservable φ κ)
      (∫ z, advectiveDerivative φ κ t z ∂standardGaussianMeasure) t := by
  rw [integral_advectiveDerivative_eq_zero]
  exact hasDerivAt_weakObservable_zero φ κ t

/-- Eulerian advection term under the stationary standard-Gaussian marginal. -/
def eulerianAdvection (φ : WeakC1Test) (κ : ℝ) (z : ℝ × ℝ) : ℝ :=
  (fderiv ℝ φ z) (velocity κ z)

theorem integral_eulerianAdvection_eq_zero (φ : WeakC1Test) (κ : ℝ) :
    ∫ z, eulerianAdvection φ κ z ∂standardGaussianMeasure = 0 := by
  simpa [eulerianAdvection, advectiveDerivative] using
    integral_advectiveDerivative_eq_zero φ κ 0

/-- Stationary Eulerian form: `d/dt ∫φ dμ_t = ∫Dφ·v dμ_t = 0` for the
explicit invariant law curve. -/
theorem weakContinuityEquation_eulerian (φ : WeakC1Test) (κ t : ℝ) :
    HasDerivAt (weakObservable φ κ)
      (∫ z, eulerianAdvection φ κ z ∂standardGaussianMeasure) t := by
  rw [integral_eulerianAdvection_eq_zero]
  exact hasDerivAt_weakObservable_zero φ κ t

end

end VPSP.GaussianRadialTwistWeakContinuity

#print axioms VPSP.GaussianRadialTwistWeakContinuity.marginalLaw_eq_standardGaussian
#print axioms VPSP.GaussianRadialTwistWeakContinuity.hasDerivAt_test_along_flow
#print axioms VPSP.GaussianRadialTwistWeakContinuity.norm_testSecant_le
#print axioms VPSP.GaussianRadialTwistWeakContinuity.integral_advectiveDerivative_eq_zero
#print axioms VPSP.GaussianRadialTwistWeakContinuity.weakContinuityEquation
#print axioms VPSP.GaussianRadialTwistWeakContinuity.weakContinuityEquation_eulerian
