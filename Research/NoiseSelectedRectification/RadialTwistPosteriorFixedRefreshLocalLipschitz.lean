import Mathlib.Analysis.Calculus.Rademacher
import Research.NoiseSelectedRectification.RadialTwistCausticLaw
import Research.NoiseSelectedRectification.RadialTwistPosteriorVelocityCompactCylinder

/-!
# Fixed-refresh local spatial regularity of the actual posterior quotient

At a fixed positive OU refresh and a preterminal physical time, the actual
posterior quotient is locally Lipschitz in the observation variable.  This is
not a surrogate field: the proof instantiates the compact-cylinder quotient
bound with the physical `(c,t)` itself and then restricts it to a neighbourhood
of an arbitrary observation.

The statement is intentionally local.  It does not assert a globally
integrable weak derivative, a Gaussian-divergence estimate, compression, or a
regular Lagrangian flow.
-/

namespace VPSP.RadialTwistPosteriorFixedRefreshLocalLipschitz

open Metric
open scoped NNReal
open MeasureTheory
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCausticLaw
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorVelocityCompactCylinder

noncomputable section

/-- The compact-cylinder certificate gives a concrete Lipschitz constant on
the unit observation ball around any selected centre. -/
theorem exists_posteriorVelocity_lipschitzOnWith_unitBall
    {κ c t : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (z : ℝ × ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (posteriorVelocity κ c t) (Metric.ball z 1) := by
  let R : ℝ := ‖z‖ + 1
  have hR : 0 ≤ R := by
    dsimp [R]
    positivity
  obtain ⟨m, hm, _hnorm, hlip⟩ :=
    exists_floor_actual_posteriorVelocity_bounds
      (κ := κ) (c₀ := c) (c₁ := c) (T := t) (R := R)
      hc le_rfl hc1 ht0 ht1 hR
  let K : ℝ≥0 :=
    compactNumeratorLipschitzNNReal c t R / m +
      compactNumeratorNormNNReal c t R *
        compactDenominatorLipschitzNNReal c t R / (m * m)
  refine ⟨K, ?_⟩
  refine (hlip c ⟨le_rfl, le_rfl⟩ t ⟨ht0, le_rfl⟩).mono ?_
  intro w hw
  have hdist : dist w z < 1 := Metric.mem_ball.mp hw
  have hnorm : ‖w‖ ≤ R := by
    calc
      ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ = dist w z + ‖z‖ := by rw [dist_eq_norm]
      _ ≤ ‖z‖ + 1 := by linarith
      _ = R := rfl
  simpa [Metric.mem_closedBall, dist_zero_right] using hnorm

/-- For a fixed physical refresh `0 < c ≤ 1` and `0 ≤ t < 1`, the complete
posterior quotient is locally Lipschitz in its observation.  The neighbourhood
constant is produced from the already-certified compact-cylinder denominator
floor, not from a formal quotient differentiability assertion. -/
theorem posteriorVelocity_locallyLipschitz_fixed_refresh
    {κ c t : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    LocallyLipschitz (posteriorVelocity κ c t) := by
  intro z
  obtain ⟨K, hK⟩ :=
    exists_posteriorVelocity_lipschitzOnWith_unitBall (κ := κ) hc hc1 ht0 ht1 z
  exact ⟨K, Metric.ball z 1, Metric.ball_mem_nhds z (by norm_num), hK⟩

/-- Rademacher's theorem applies to the genuine posterior quotient locally.
The result is a true Fréchet derivative almost everywhere in every unit ball,
with respect to Lebesgue measure.  It does not package these local derivatives
as a global Gaussian Sobolev field. -/
theorem posteriorVelocity_ae_differentiableAt_unitBall
    {κ c t : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (z : ℝ × ℝ) :
    ∀ᵐ w ∂(volume.restrict (Metric.ball z 1)),
      DifferentiableAt ℝ (posteriorVelocity κ c t) w := by
  obtain ⟨K, hK⟩ :=
    exists_posteriorVelocity_lipschitzOnWith_unitBall (κ := κ) hc hc1 ht0 ht1 z
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [hK.ae_differentiableWithinAt_of_mem] with w hw hmem
  exact hw hmem |>.differentiableAt (isOpen_ball.mem_nhds hmem)

/-- The same local Rademacher conclusion holds for the project's actual
standard-Gaussian reference measure, because that measure is absolutely
continuous with respect to planar Lebesgue measure. -/
theorem posteriorVelocity_ae_differentiableAt_unitBall_standardGaussian
    {κ c t : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (z : ℝ × ℝ) :
    ∀ᵐ w ∂(standardGaussianMeasure.restrict (Metric.ball z 1)),
      DifferentiableAt ℝ (posteriorVelocity κ c t) w := by
  have hvolume :=
    posteriorVelocity_ae_differentiableAt_unitBall (κ := κ) hc hc1 ht0 ht1 z
  exact (standardGaussianMeasure_absolutelyContinuous_volume.restrict _).ae_le hvolume

/-- The usual M5 range `0 < c < 1` is a direct specialization of the exact
fixed-refresh local-Lipschitz theorem. -/
theorem posteriorVelocity_locallyLipschitz_fixed_refresh_of_lt_one
    {κ c t : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    LocallyLipschitz (posteriorVelocity κ c t) :=
  posteriorVelocity_locallyLipschitz_fixed_refresh hc hc1.le ht0 ht1

end

end VPSP.RadialTwistPosteriorFixedRefreshLocalLipschitz

#print axioms
  VPSP.RadialTwistPosteriorFixedRefreshLocalLipschitz.exists_posteriorVelocity_lipschitzOnWith_unitBall
#print axioms
  VPSP.RadialTwistPosteriorFixedRefreshLocalLipschitz.posteriorVelocity_locallyLipschitz_fixed_refresh
#print axioms
  VPSP.RadialTwistPosteriorFixedRefreshLocalLipschitz.posteriorVelocity_locallyLipschitz_fixed_refresh_of_lt_one
#print axioms
  VPSP.RadialTwistPosteriorFixedRefreshLocalLipschitz.posteriorVelocity_ae_differentiableAt_unitBall
#print axioms
  VPSP.RadialTwistPosteriorFixedRefreshLocalLipschitz.posteriorVelocity_ae_differentiableAt_unitBall_standardGaussian
