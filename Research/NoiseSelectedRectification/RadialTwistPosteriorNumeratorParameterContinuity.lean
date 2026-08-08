import Research.NoiseSelectedRectification.RadialTwistPosteriorNumeratorCompactCylinder

/-!
# Joint parameter continuity of the full posterior numerator

The posterior numerator is a Bochner integral over an unbounded Gaussian
source.  Joint continuity in `(c,t,z)` is therefore proved by dominated
convergence, not by a formal continuity wrapper around the integral.  A
convergent parameter sequence is eventually trapped away from `c = 0` and
`t = 1`; the resulting variance and terminal-gap floors give one common
Gaussian first-moment majorant.
-/

namespace VPSP.RadialTwistPosteriorNumeratorParameterContinuity

open Set Filter Topology Metric MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianRadialTwistProbability
open VPSP.GaussianRadialTwistFlow
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.PosteriorWeightedSeparationGate
open VPSP.RadialTwistPosteriorNumeratorSpatialModulus
open VPSP.RadialTwistPosteriorNumeratorCompactCylinder

noncomputable section

/-- Joint parameter space `(c,t,z)`. -/
abbrev PosteriorParameter := ℝ × ℝ × (ℝ × ℝ)

/-- The actual integrand is pointwise jointly continuous at every physical
positive-noise preterminal parameter. -/
theorem continuousAt_posteriorNumeratorIntegrand_parameter
    (κ : ℝ) {p : PosteriorParameter} (hc : 0 < p.1)
    (ht : p.2.1 < 1) (x : ℝ × ℝ) :
    ContinuousAt (fun q : PosteriorParameter =>
      posteriorNumeratorIntegrand κ q.1 q.2.1 q.2.2 x) p := by
  have hv : ouPosteriorVariance p.1 p.2.1 ≠ 0 :=
    ne_of_gt (ouPosteriorVariance_pos hc ht)
  have hnormalizer : 2 * Real.pi * ouPosteriorVariance p.1 p.2.1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt Real.pi_pos)) hv
  have hdoubleVariance : 2 * ouPosteriorVariance p.1 p.2.1 ≠ 0 :=
    mul_ne_zero (by norm_num) hv
  have hgap : 1 - p.2.1 ≠ 0 := ne_of_gt (sub_pos.mpr ht)
  unfold posteriorNumeratorIntegrand additiveGaussianKernelReal
  unfold ouPosteriorVariance ouContractedInterpolation ouRetainedScale radiusSquared
  fun_prop (disch := simp_all [ouPosteriorVariance])

/-- A convergent parameter sequence has uniformly bounded observations. -/
theorem eventually_observation_norm_le
    {p : PosteriorParameter} {u : ℕ → PosteriorParameter}
    (hu : Tendsto u atTop (nhds p)) :
    ∀ᶠ n in atTop, ‖(u n).2.2‖ ≤ ‖p.2.2‖ + 1 := by
  have hzTendsto : Tendsto (fun n => (u n).2.2) atTop (nhds p.2.2) :=
    hu.snd_nhds.snd_nhds
  have hz := hzTendsto.eventually (ball_mem_nhds p.2.2 one_pos)
  filter_upwards [hz] with n hn
  have hdist : dist (u n).2.2 p.2.2 < 1 := hn
  calc
    ‖(u n).2.2‖ ≤ ‖(u n).2.2 - p.2.2‖ + ‖p.2.2‖ := by
      simpa using norm_add_le ((u n).2.2 - p.2.2) p.2.2
    _ = dist (u n).2.2 p.2.2 + ‖p.2.2‖ := by rw [dist_eq_norm]
    _ ≤ ‖p.2.2‖ + 1 := by linarith

/-- Along any sequence converging to a physical preterminal parameter, one
common integrable Gaussian source majorant dominates the actual vector
integrands eventually. -/
theorem eventually_posteriorNumeratorIntegrand_norm_le_sequenceMajorant
    (κ : ℝ) {p : PosteriorParameter} (hc : 0 < p.1)
    (ht : p.2.1 < 1) {u : ℕ → PosteriorParameter}
    (hu : Tendsto u atTop (nhds p)) :
    let c0 := p.1 / 2
    let T := (p.2.1 + 1) / 2
    let R := ‖p.2.2‖ + 1
    let C := (2 * Real.pi * compactPosteriorVarianceFloor c0 T)⁻¹ *
      (1 - T)⁻¹
    ∀ᶠ n in atTop, ∀ x : ℝ × ℝ,
      ‖posteriorNumeratorIntegrand κ (u n).1 (u n).2.1 (u n).2.2 x‖ ≤
        C * (2 * ‖x‖ + R) := by
  dsimp only
  let c0 := p.1 / 2
  let T := (p.2.1 + 1) / 2
  let R := ‖p.2.2‖ + 1
  let C := (2 * Real.pi * compactPosteriorVarianceFloor c0 T)⁻¹ *
    (1 - T)⁻¹
  have hc0 : 0 < c0 := by dsimp [c0]; linarith
  have hT : T < 1 := by dsimp [T]; linarith
  have hcTendsto : Tendsto (fun n => (u n).1) atTop (nhds p.1) := hu.fst_nhds
  have htTendsto : Tendsto (fun n => (u n).2.1) atTop (nhds p.2.1) :=
    hu.snd_nhds.fst_nhds
  have hcEventually : ∀ᶠ n in atTop, c0 < (u n).1 :=
    hcTendsto.eventually (Ioi_mem_nhds (by dsimp [c0]; linarith))
  have htEventually : ∀ᶠ n in atTop, (u n).2.1 < T :=
    htTendsto.eventually (Iio_mem_nhds (by dsimp [T]; linarith))
  have hzEventually : ∀ᶠ n in atTop, ‖(u n).2.2‖ ≤ R := by
    simpa only [R] using eventually_observation_norm_le hu
  filter_upwards [hcEventually, htEventually, hzEventually] with n hcn htn hzn
  intro x
  have hcn0 : 0 < (u n).1 := hc0.trans hcn
  have htn1 : (u n).2.1 < 1 := htn.trans hT
  have hraw := posteriorNumeratorIntegrand_norm_le
    (κ := κ) hcn0 htn1 (u n).2.2 x
  have hvfloor := compactPosteriorVarianceFloor_pos hc0 hT
  have hvariance : compactPosteriorVarianceFloor c0 T ≤
      ouPosteriorVariance (u n).1 (u n).2.1 :=
    compactPosteriorVarianceFloor_le hc0.le hcn.le htn.le hT
  have hpre : (2 * Real.pi * ouPosteriorVariance (u n).1 (u n).2.1)⁻¹ ≤
      (2 * Real.pi * compactPosteriorVarianceFloor c0 T)⁻¹ := by
    apply inv_anti₀
    · exact mul_pos (mul_pos (by norm_num) Real.pi_pos) hvfloor
    · exact mul_le_mul_of_nonneg_left hvariance
        (mul_nonneg (by norm_num) Real.pi_pos.le)
  have hgap : |(1 - (u n).2.1)⁻¹| ≤ (1 - T)⁻¹ :=
    abs_inv_one_sub_le_compact htn.le hT
  have hcoefficient : numeratorMajorantConstant (u n).1 (u n).2.1 ≤ C := by
    unfold numeratorMajorantConstant C
    exact mul_le_mul hpre hgap (abs_nonneg _)
      (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hvfloor)).le
  have hsource : 2 * ‖x‖ + ‖(u n).2.2‖ ≤ 2 * ‖x‖ + R :=
    add_le_add le_rfl hzn
  have hsource0 : 0 ≤ 2 * ‖x‖ + ‖(u n).2.2‖ := by positivity
  have hC0 : 0 ≤ C := by
    unfold C
    exact mul_nonneg
      (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hvfloor)).le
      (inv_pos.mpr (sub_pos.mpr hT)).le
  exact hraw.trans <| mul_le_mul hcoefficient hsource hsource0 hC0

/-- The common sequence majorant is integrable. -/
theorem sequenceMajorant_integrable
    {c0 T R : ℝ} :
    Integrable (fun x : ℝ × ℝ =>
      ((2 * Real.pi * compactPosteriorVarianceFloor c0 T)⁻¹ * (1 - T)⁻¹) *
        (2 * ‖x‖ + R)) standardGaussianMeasure := by
  exact ((standardGaussianProductNormFirstMoment_integrable.const_mul 2).add
    (integrable_const R)).const_mul _

/-- Dominated-convergence form of joint parameter continuity.  This is the
minimal sequential statement directly consumed by later compact-cylinder and
characteristic arguments. -/
theorem posteriorNumerator_tendsto_of_parameter_tendsto
    (κ : ℝ) {p : PosteriorParameter} (hc : 0 < p.1)
    (ht : p.2.1 < 1) {u : ℕ → PosteriorParameter}
    (hu : Tendsto u atTop (nhds p)) :
    Tendsto (fun n => posteriorNumerator κ (u n).1 (u n).2.1 (u n).2.2)
      atTop (nhds (posteriorNumerator κ p.1 p.2.1 p.2.2)) := by
  let c0 := p.1 / 2
  let T := (p.2.1 + 1) / 2
  let R := ‖p.2.2‖ + 1
  let C := (2 * Real.pi * compactPosteriorVarianceFloor c0 T)⁻¹ *
    (1 - T)⁻¹
  let bound : (ℝ × ℝ) → ℝ := fun x => C * (2 * ‖x‖ + R)
  have hmeasurable : ∀ᶠ n in atTop,
      AEStronglyMeasurable
        (posteriorNumeratorIntegrand κ (u n).1 (u n).2.1 (u n).2.2)
        standardGaussianMeasure :=
    Eventually.of_forall fun n =>
      (posteriorNumeratorIntegrand_stronglyMeasurable
        κ (u n).1 (u n).2.1 (u n).2.2).aestronglyMeasurable
  have hbound : ∀ᶠ n in atTop, ∀ᵐ x ∂standardGaussianMeasure,
      ‖posteriorNumeratorIntegrand κ (u n).1 (u n).2.1 (u n).2.2 x‖ ≤
        bound x := by
    have h := eventually_posteriorNumeratorIntegrand_norm_le_sequenceMajorant
      κ hc ht hu
    simpa only [c0, T, R, C, bound] using
      h.mono fun n hn => Filter.Eventually.of_forall (hn ·)
  have hboundIntegrable : Integrable bound standardGaussianMeasure := by
    exact sequenceMajorant_integrable
  have hpointwise : ∀ᵐ x ∂standardGaussianMeasure,
      Tendsto (fun n =>
        posteriorNumeratorIntegrand κ (u n).1 (u n).2.1 (u n).2.2 x)
        atTop (nhds (posteriorNumeratorIntegrand κ p.1 p.2.1 p.2.2 x)) :=
    Filter.Eventually.of_forall fun x =>
      (continuousAt_posteriorNumeratorIntegrand_parameter κ hc ht x).tendsto.comp hu
  exact tendsto_integral_filter_of_dominated_convergence
    bound hmeasurable hbound hboundIntegrable hpointwise

/-- The actual full Bochner numerator is jointly continuous at every
`c > 0`, `t < 1` parameter. -/
theorem continuousAt_posteriorNumerator_parameter
    (κ : ℝ) {p : PosteriorParameter} (hc : 0 < p.1)
    (ht : p.2.1 < 1) :
    ContinuousAt (fun q : PosteriorParameter =>
      posteriorNumerator κ q.1 q.2.1 q.2.2) p := by
  change Tendsto (fun q : PosteriorParameter =>
    posteriorNumerator κ q.1 q.2.1 q.2.2) (nhds p)
      (nhds (posteriorNumerator κ p.1 p.2.1 p.2.2))
  rw [tendsto_nhds_iff_seq_tendsto]
  intro u hu
  change Tendsto (fun n => posteriorNumerator κ (u n).1 (u n).2.1 (u n).2.2)
    atTop (nhds (posteriorNumerator κ p.1 p.2.1 p.2.2))
  exact posteriorNumerator_tendsto_of_parameter_tendsto κ hc ht hu

/-- Joint continuity on the complete physical positive-noise preterminal
parameter region. -/
theorem continuousOn_posteriorNumerator_parameter (κ : ℝ) :
    ContinuousOn (fun q : PosteriorParameter =>
      posteriorNumerator κ q.1 q.2.1 q.2.2)
      {q | 0 < q.1 ∧ q.2.1 < 1} := by
  intro p hp
  exact (continuousAt_posteriorNumerator_parameter κ hp.1 hp.2).continuousWithinAt

end

end VPSP.RadialTwistPosteriorNumeratorParameterContinuity

#print axioms VPSP.RadialTwistPosteriorNumeratorParameterContinuity.continuousAt_posteriorNumeratorIntegrand_parameter
#print axioms VPSP.RadialTwistPosteriorNumeratorParameterContinuity.posteriorNumerator_tendsto_of_parameter_tendsto
#print axioms VPSP.RadialTwistPosteriorNumeratorParameterContinuity.continuousAt_posteriorNumerator_parameter
#print axioms VPSP.RadialTwistPosteriorNumeratorParameterContinuity.continuousOn_posteriorNumerator_parameter
