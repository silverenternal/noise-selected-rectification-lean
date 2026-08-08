import Research.NoiseSelectedRectification.ConditionalExpectationTailContraction
import Research.NoiseSelectedRectification.RadialTwistPositiveNoiseNumerator
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Law-level OU action for the radial-twist witness

This is the concrete probability-space layer for the OU-refreshed
rectification construction.  The sample space carries two *independent*
planar standard Gaussians, `X` and `W`; the target is the actual radial twist
`Y = Tκ(X)`.  For `0 ≤ c ≤ 1`, the refreshed source and observation are

`U_c = sqrt (1-c) X + sqrt c W`,
`Z_{c,t} = (1-t) U_c + t Y`.

The law-level velocity below is the literal conditional expectation
`E[Y-U_c | σ(Z_{c,t})]` on this sample space.  It is deliberately *not*
presented as a pointwise vector field on observation space: turning its
`L²` equivalence class into a deterministic ODE requires a separately proved
Doob--Dynkin/RLF bridge.  What is certified here is the non-circular finite
action estimate which that bridge must consume.
-/

namespace VPSP.LawBasedOUEnergy

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianRadialTwistFlow
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoiseNumerator

noncomputable section

abbrev Point : Type := ℝ × ℝ
abbrev Sample : Type := Point × Point

/-- Product probability law for the independent source and OU-noise points. -/
def sampleMeasure : Measure Sample := standardGaussianMeasure.prod standardGaussianMeasure

/-- Original Gaussian source coordinate. -/
def sourceX : Sample → Point := fun ω => ω.1

/-- Independent Gaussian refresh coordinate. -/
def sourceW : Sample → Point := fun ω => ω.2

/-- The actual nonlinear radial-twist target used throughout the witness. -/
def targetY (κ : ℝ) : Sample → Point := fun ω => affineRadialTwist κ (sourceX ω)

/-- OU-refreshed source `U_c`. -/
def refreshedSource (c : ℝ) : Sample → Point :=
  fun ω => ouRefreshedSource c (sourceX ω) (sourceW ω)

/-- Raw rectification displacement `Y-U_c`. -/
def displacement (κ c : ℝ) : Sample → Point :=
  fun ω => targetY κ ω - refreshedSource c ω

/-- Actual OU interpolation observation `Z_{c,t}`. -/
def observation (κ c t : ℝ) : Sample → Point :=
  fun ω => ouInterpolationObservation κ c t (sourceX ω) (sourceW ω)

/-- The observation-generated sigma algebra.  This retains exactly the
information available to the conditional velocity. -/
@[reducible] def observationSigma (κ c t : ℝ) : MeasurableSpace Sample :=
  MeasurableSpace.comap (observation κ c t) inferInstance

/-- Law-level conditional velocity.  Its definition is on the joint sample
space; `conditionalVelocity_factors_through_observation` below then supplies
an observation-space representative at each fixed time. -/
def conditionalVelocity (κ c t : ℝ) : Sample → Point :=
  sampleMeasure[displacement κ c | observationSigma κ c t]

instance : IsProbabilityMeasure sampleMeasure := by
  unfold sampleMeasure
  infer_instance

theorem sourceX_memLp_two :
    MemLp sourceX (2 : ℝ≥0∞) sampleMeasure := by
  unfold sourceX sampleMeasure
  exact position_memLp_two.comp_fst standardGaussianMeasure

theorem sourceW_memLp_two :
    MemLp sourceW (2 : ℝ≥0∞) sampleMeasure := by
  unfold sourceW sampleMeasure
  exact position_memLp_two.comp_snd standardGaussianMeasure

/-- The target has finite quadratic energy on the *actual* product source,
not by an assumed moment bound. -/
theorem targetY_memLp_two (κ : ℝ) :
    MemLp (targetY κ) (2 : ℝ≥0∞) sampleMeasure := by
  apply (sourceX_memLp_two.norm.const_mul (2 : ℝ)).mono
  · exact (((continuous_affineRadialTwist κ).comp continuous_fst).stronglyMeasurable).aestronglyMeasurable
  · filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · simpa [targetY, sourceX] using norm_affineRadialTwist_le_two κ ω.1
    · positivity

theorem refreshedSource_memLp_two (c : ℝ) :
    MemLp (refreshedSource c) (2 : ℝ≥0∞) sampleMeasure := by
  change MemLp
    ((ouRetainedScale c) • sourceX + Real.sqrt c • sourceW)
    (2 : ℝ≥0∞) sampleMeasure
  exact (sourceX_memLp_two.const_smul _).add (sourceW_memLp_two.const_smul _)

theorem displacement_memLp_two (κ c : ℝ) :
    MemLp (displacement κ c) (2 : ℝ≥0∞) sampleMeasure := by
  change MemLp (targetY κ - refreshedSource c) (2 : ℝ≥0∞) sampleMeasure
  exact (targetY_memLp_two κ).sub (refreshedSource_memLp_two c)

/-- The nonlinear radial target is uniformly controlled by twice the source
Gaussian `L²` radius. -/
theorem lpNorm_targetY_le (κ : ℝ) :
    lpNorm (targetY κ) (2 : ℝ≥0∞) sampleMeasure ≤
      2 * lpNorm sourceX (2 : ℝ≥0∞) sampleMeasure := by
  calc
    lpNorm (targetY κ) (2 : ℝ≥0∞) sampleMeasure ≤
        lpNorm (fun ω : Sample => 2 * ‖sourceX ω‖) (2 : ℝ≥0∞) sampleMeasure := by
      apply lpNorm_mono_real (sourceX_memLp_two.norm.const_mul (2 : ℝ))
      intro ω
      simpa [targetY, sourceX] using norm_affineRadialTwist_le_two κ ω.1
    _ = 2 * lpNorm sourceX (2 : ℝ≥0∞) sampleMeasure := by
      rw [show (fun ω : Sample => 2 * ‖sourceX ω‖) =
          (2 : ℝ) • (fun ω : Sample => ‖sourceX ω‖) by rfl]
      rw [lpNorm_const_smul, lpNorm_norm sourceX_memLp_two.aestronglyMeasurable]
      norm_num

theorem abs_sqrt_c_le_one {c : ℝ} (_hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    |Real.sqrt c| ≤ 1 := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_one.mpr hc1

theorem abs_ouRetainedScale_le_one {c : ℝ} (hc0 : 0 ≤ c) :
    |ouRetainedScale c| ≤ 1 := by
  unfold ouRetainedScale
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_one.mpr (by linarith)

/-- The independent OU refresh has a uniform-in-`c` quadratic-action bound.
This uses only `0 ≤ c ≤ 1`, not an assumed OU moment oracle. -/
theorem lpNorm_refreshedSource_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    lpNorm (refreshedSource c) (2 : ℝ≥0∞) sampleMeasure ≤
      lpNorm sourceX (2 : ℝ≥0∞) sampleMeasure +
        lpNorm sourceW (2 : ℝ≥0∞) sampleMeasure := by
  have hretained := abs_ouRetainedScale_le_one hc0
  have hrefresh := abs_sqrt_c_le_one hc0 hc1
  calc
    lpNorm (refreshedSource c) (2 : ℝ≥0∞) sampleMeasure ≤
        lpNorm (fun ω : Sample => ‖sourceX ω‖ + ‖sourceW ω‖)
          (2 : ℝ≥0∞) sampleMeasure := by
      apply lpNorm_mono_real ((sourceX_memLp_two.norm).add sourceW_memLp_two.norm)
      intro ω
      calc
        ‖refreshedSource c ω‖ ≤
            ‖ouRetainedScale c • sourceX ω‖ + ‖Real.sqrt c • sourceW ω‖ := by
          exact norm_add_le _ _
        _ = |ouRetainedScale c| * ‖sourceX ω‖ + |Real.sqrt c| * ‖sourceW ω‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖sourceX ω‖ + ‖sourceW ω‖ := by
          calc
            |ouRetainedScale c| * ‖sourceX ω‖ + |Real.sqrt c| * ‖sourceW ω‖ ≤
                1 * ‖sourceX ω‖ + 1 * ‖sourceW ω‖ := by
              exact add_le_add
                (mul_le_mul_of_nonneg_right hretained (norm_nonneg _))
                (mul_le_mul_of_nonneg_right hrefresh (norm_nonneg _))
            _ = ‖sourceX ω‖ + ‖sourceW ω‖ := by ring
    _ ≤ lpNorm (fun ω : Sample => ‖sourceX ω‖) (2 : ℝ≥0∞) sampleMeasure +
        lpNorm (fun ω : Sample => ‖sourceW ω‖) (2 : ℝ≥0∞) sampleMeasure := by
      exact lpNorm_add_le (sourceX_memLp_two.norm) (by norm_num)
    _ = lpNorm sourceX (2 : ℝ≥0∞) sampleMeasure +
        lpNorm sourceW (2 : ℝ≥0∞) sampleMeasure := by
      rw [lpNorm_norm sourceX_memLp_two.aestronglyMeasurable,
        lpNorm_norm sourceW_memLp_two.aestronglyMeasurable]

/-- A finite, `c`-uniform law-level action cap.  It is intentionally coarse:
the sharper statement that `U_c` has exactly the source Gaussian law remains a
separate distributional theorem. -/
theorem lpNorm_displacement_le_uniform_action_budget
    (κ : ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    lpNorm (displacement κ c) (2 : ℝ≥0∞) sampleMeasure ≤
      3 * lpNorm sourceX (2 : ℝ≥0∞) sampleMeasure +
        lpNorm sourceW (2 : ℝ≥0∞) sampleMeasure := by
  calc
    lpNorm (displacement κ c) (2 : ℝ≥0∞) sampleMeasure ≤
        lpNorm (targetY κ) (2 : ℝ≥0∞) sampleMeasure +
          lpNorm (refreshedSource c) (2 : ℝ≥0∞) sampleMeasure := by
      exact lpNorm_sub_le (targetY_memLp_two κ) (by norm_num)
    _ ≤ 2 * lpNorm sourceX (2 : ℝ≥0∞) sampleMeasure +
        (lpNorm sourceX (2 : ℝ≥0∞) sampleMeasure +
          lpNorm sourceW (2 : ℝ≥0∞) sampleMeasure) := by
      gcongr
      · exact lpNorm_targetY_le κ
      · exact lpNorm_refreshedSource_le hc0 hc1
    _ = 3 * lpNorm sourceX (2 : ℝ≥0∞) sampleMeasure +
        lpNorm sourceW (2 : ℝ≥0∞) sampleMeasure := by ring

theorem continuous_observation (κ c t : ℝ) : Continuous (observation κ c t) := by
  change Continuous (fun ω : Sample =>
    (1 - t) • (ouRetainedScale c • ω.1 + Real.sqrt c • ω.2) +
      t • affineRadialTwist κ ω.1)
  exact (((continuous_fst.const_smul (ouRetainedScale c)).add
      (continuous_snd.const_smul (Real.sqrt c))).const_smul (1 - t)).add
    (((continuous_affineRadialTwist κ).comp continuous_fst).const_smul t)

theorem observationSigma_le (κ c t : ℝ) :
    observationSigma κ c t ≤ (inferInstance : MeasurableSpace Sample) := by
  exact (continuous_observation κ c t).measurable.comap_le

/-- Fixed-time Doob--Dynkin factorization of the literal conditional
expectation.  The field `b` is a genuine strongly measurable function on
observation space, and the equality is exact for the selected `condExp`
representative.  This still says nothing about joint measurability in
`(t,z)`, regularity of `b`, or existence/uniqueness of a deterministic ODE;
those are separate dynamic-plan/RLF obligations. -/
theorem conditionalVelocity_factors_through_observation (κ c t : ℝ) :
    ∃ b : Point → Point, StronglyMeasurable b ∧
      conditionalVelocity κ c t = b ∘ observation κ c t := by
  change ∃ b : Point → Point, StronglyMeasurable b ∧
    sampleMeasure[displacement κ c | MeasurableSpace.comap (observation κ c t) inferInstance] =
      b ∘ observation κ c t
  exact stronglyMeasurable_condExp.exists_eq_measurable_comp

/-- The law-level OU velocity has finite `L²` action. -/
theorem conditionalVelocity_memLp_two (κ c t : ℝ) :
    MemLp (conditionalVelocity κ c t) (2 : ℝ≥0∞) sampleMeasure := by
  exact (displacement_memLp_two κ c).condExp (by norm_num)

/-- Conditional expectation cannot increase the `L²` action.  This is the
non-circular energy estimate needed before any endpoint argument: it follows
from the concrete independent-OU coupling and does not compare terminal
points or assume their equality. -/
theorem conditionalVelocity_action_le_displacement (κ c t : ℝ) :
    lpNorm (conditionalVelocity κ c t) (2 : ℝ≥0∞) sampleMeasure ≤
      lpNorm (displacement κ c) (2 : ℝ≥0∞) sampleMeasure := by
  exact (displacement_memLp_two κ c).lpNorm_condExp_le_lpNorm (by norm_num)

/-- The concrete conditional velocity inherits the refresh-uniform action
cap.  This is still a law-level statement; it supplies no pointwise ODE or
map-valued endpoint by itself. -/
theorem conditionalVelocity_action_le_uniform_budget
    (κ : ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (t : ℝ) :
    lpNorm (conditionalVelocity κ c t) (2 : ℝ≥0∞) sampleMeasure ≤
      3 * lpNorm sourceX (2 : ℝ≥0∞) sampleMeasure +
        lpNorm sourceW (2 : ℝ≥0∞) sampleMeasure := by
  exact (conditionalVelocity_action_le_displacement κ c t).trans
    (lpNorm_displacement_le_uniform_action_budget κ hc0 hc1)

end

end VPSP.LawBasedOUEnergy

#print axioms VPSP.LawBasedOUEnergy.sourceX_memLp_two
#print axioms VPSP.LawBasedOUEnergy.sourceW_memLp_two
#print axioms VPSP.LawBasedOUEnergy.targetY_memLp_two
#print axioms VPSP.LawBasedOUEnergy.refreshedSource_memLp_two
#print axioms VPSP.LawBasedOUEnergy.displacement_memLp_two
#print axioms VPSP.LawBasedOUEnergy.lpNorm_targetY_le
#print axioms VPSP.LawBasedOUEnergy.abs_sqrt_c_le_one
#print axioms VPSP.LawBasedOUEnergy.abs_ouRetainedScale_le_one
#print axioms VPSP.LawBasedOUEnergy.lpNorm_refreshedSource_le
#print axioms VPSP.LawBasedOUEnergy.lpNorm_displacement_le_uniform_action_budget
#print axioms VPSP.LawBasedOUEnergy.observationSigma_le
#print axioms VPSP.LawBasedOUEnergy.conditionalVelocity_factors_through_observation
#print axioms VPSP.LawBasedOUEnergy.conditionalVelocity_memLp_two
#print axioms VPSP.LawBasedOUEnergy.conditionalVelocity_action_le_displacement
#print axioms VPSP.LawBasedOUEnergy.conditionalVelocity_action_le_uniform_budget
