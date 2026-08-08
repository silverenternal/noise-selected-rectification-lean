import Research.NoiseSelectedRectification.RadialTwistPosteriorFixedRefreshDerivativeLocality
import Research.NoiseSelectedRectification.RadialTwistRLFFixedNoiseVelocity

/-!
# Coordinate-divergence locality for the fixed-refresh posterior quotient

This module makes one additional M5 fact explicit for the *actual* posterior
quotient.  In the canonical coordinates on `ℝ × ℝ`, the trace candidate of the
selected Fréchet derivative is Borel measurable and has certified local
Gaussian `L^∞` (hence `L²`) control on every fixed observation ball.

This is deliberately not a regular-Lagrangian-flow theorem.  The constants
below may grow with the ball radius, so these results neither provide a global
Gaussian Sobolev/divergence estimate nor the exponential negative-divergence
or compression condition required by an RLF theorem.
-/

namespace VPSP.RadialTwistPosteriorFixedRefreshDerivativeTail

open Set Metric MeasureTheory
open scoped NNReal ENNReal
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianRadialTwistFlow
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorFixedRefreshDerivativeLocality
open VPSP.RadialTwistRLFFixedNoiseVelocity

noncomputable section

/-- The coordinate trace of the Borel `fderiv` selection for the genuine
posterior quotient.  At differentiability points this is exactly the usual
two-dimensional divergence in the standard product coordinates. -/
def posteriorVelocityCoordinateDivergence (κ c t : ℝ) (z : ℝ × ℝ) : ℝ :=
  (fderiv ℝ (posteriorVelocity κ c t) z (1, 0)).1 +
    (fderiv ℝ (posteriorVelocity κ c t) z (0, 1)).2

/-- The selected coordinate divergence is Borel measurable.  This is a
statement about the exact posterior quotient, not an abstract locally
Lipschitz surrogate. -/
theorem posteriorVelocityCoordinateDivergence_measurable
    (κ c t : ℝ) :
    Measurable (posteriorVelocityCoordinateDivergence κ c t) := by
  unfold posteriorVelocityCoordinateDivergence
  have hderiv := posteriorVelocity_fderiv_measurable κ c t
  have hfirst : Measurable (fun z : ℝ × ℝ =>
      fderiv ℝ (posteriorVelocity κ c t) z (1, 0)) := by
    exact (((ContinuousLinearMap.apply ℝ (ℝ × ℝ)) (1, 0)).measurable.comp hderiv)
  have hsecond : Measurable (fun z : ℝ × ℝ =>
      fderiv ℝ (posteriorVelocity κ c t) z (0, 1)) := by
    exact (((ContinuousLinearMap.apply ℝ (ℝ × ℝ)) (0, 1)).measurable.comp hderiv)
  exact hfirst.fst.add hsecond.snd

/-- The coordinate trace is controlled pointwise by twice the operator norm
of the selected derivative.  This is the exact finite-dimensional bridge from
a global derivative estimate (if one is later proved) to a global coordinate
divergence estimate. -/
theorem norm_posteriorVelocityCoordinateDivergence_le_two_mul_fderiv_norm
    (κ c t : ℝ) (w : ℝ × ℝ) :
    ‖posteriorVelocityCoordinateDivergence κ c t w‖ ≤
      2 * ‖fderiv ℝ (posteriorVelocity κ c t) w‖ := by
  rw [Real.norm_eq_abs]
  calc
    |posteriorVelocityCoordinateDivergence κ c t w| ≤
        |(fderiv ℝ (posteriorVelocity κ c t) w (1, 0)).1| +
          |(fderiv ℝ (posteriorVelocity κ c t) w (0, 1)).2| := abs_add_le _ _
    _ ≤ ‖fderiv ℝ (posteriorVelocity κ c t) w (1, 0)‖ +
          ‖fderiv ℝ (posteriorVelocity κ c t) w (0, 1)‖ := by
        rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
        exact add_le_add (norm_fst_le _) (norm_snd_le _)
    _ ≤ ‖fderiv ℝ (posteriorVelocity κ c t) w‖ * ‖((1, 0) : ℝ × ℝ)‖ +
          ‖fderiv ℝ (posteriorVelocity κ c t) w‖ * ‖((0, 1) : ℝ × ℝ)‖ := by
        exact add_le_add
          (ContinuousLinearMap.le_opNorm _ _)
          (ContinuousLinearMap.le_opNorm _ _)
    _ = 2 * ‖fderiv ℝ (posteriorVelocity κ c t) w‖ := by
        norm_num [Prod.norm_def]
        ring

/-- A global Gaussian `L²` bound for the actual selected derivative would
immediately yield global Gaussian `L²` control of the coordinate divergence.
This is an exact reduction, not a claim that the premise has already been
proved for the posterior quotient. -/
theorem posteriorVelocityCoordinateDivergence_memLp_two_of_fderiv_memLp_two
    {κ c t : ℝ}
    (hderiv : MemLp (fderiv ℝ (posteriorVelocity κ c t)) (2 : ℝ≥0∞)
      standardGaussianMeasure) :
    MemLp (posteriorVelocityCoordinateDivergence κ c t) (2 : ℝ≥0∞)
      standardGaussianMeasure := by
  have hmajorant : MemLp (fun w : ℝ × ℝ =>
      2 * ‖fderiv ℝ (posteriorVelocity κ c t) w‖) (2 : ℝ≥0∞)
      standardGaussianMeasure := by
    convert hderiv.norm.const_smul (2 : ℝ) using 1
    ext w
    simp [smul_eq_mul]
  refine hmajorant.mono'
    (posteriorVelocityCoordinateDivergence_measurable κ c t).aestronglyMeasurable ?_
  filter_upwards with w
  exact norm_posteriorVelocityCoordinateDivergence_le_two_mul_fderiv_norm κ c t w

/-- The coordinate form of Gaussian divergence for the standard planar
Gaussian reference.  It is the ordinary coordinate trace minus the radial
log-density drift `z · v(z)`.  The definition is deliberately restricted to
the canonical reference used by the posterior construction. -/
def posteriorVelocityCoordinateGaussianDivergence (κ c t : ℝ) (z : ℝ × ℝ) : ℝ :=
  posteriorVelocityCoordinateDivergence κ c t z -
    (z.1 * (posteriorVelocity κ c t z).1 + z.2 * (posteriorVelocity κ c t z).2)

/-- This is the exact remaining analytic reduction for the fixed-refresh
Gaussian-divergence row.  CM4 already proves the velocity factor is globally
Gaussian `L²`; therefore a global Gaussian `L²` estimate for the *actual*
selected derivative would give integrability of the Gaussian divergence.

The premise is intentionally explicit.  The local derivative certificates in
`RadialTwistPosteriorFixedRefreshDerivativeLocality` do not establish it, and
this theorem does not assert the exponential negative-divergence/compression
condition needed by Ambrosio--Figalli. -/
theorem posteriorVelocityCoordinateGaussianDivergence_integrable_of_fderiv_memLp_two
    {κ c T t : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hc1 : c < 1)
    (hT0 : 0 ≤ T) (hT : T < 1) (ht : t ∈ Icc (0 : ℝ) T)
    (hderiv : MemLp (fderiv ℝ (posteriorVelocity κ c t)) (2 : ℝ≥0∞)
      standardGaussianMeasure) :
    Integrable (posteriorVelocityCoordinateGaussianDivergence κ c t)
      standardGaussianMeasure := by
  letI : IsFiniteMeasure standardGaussianMeasure := by infer_instance
  have hdivtwo :=
    posteriorVelocityCoordinateDivergence_memLp_two_of_fderiv_memLp_two hderiv
  have hdivone : MemLp (posteriorVelocityCoordinateDivergence κ c t) (1 : ℝ≥0∞)
      standardGaussianMeasure := hdivtwo.mono_exponent (by norm_num)
  have hvelocity :=
    posteriorVelocity_memLp_two_fixed_refresh_preterminal hκ hc hc1 hT0 hT ht
  have hrawfirst := hvelocity.fst.mul
    (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) (r := (1 : ℝ≥0∞))
    position_memLp_two.fst
  have hfirst : MemLp (fun z : ℝ × ℝ => z.1 * (posteriorVelocity κ c t z).1)
      (1 : ℝ≥0∞) standardGaussianMeasure := by
    convert hrawfirst using 1
    ext z
    rfl
  have hrawsecond := hvelocity.snd.mul
    (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) (r := (1 : ℝ≥0∞))
    position_memLp_two.snd
  have hsecond : MemLp (fun z : ℝ × ℝ => z.2 * (posteriorVelocity κ c t z).2)
      (1 : ℝ≥0∞) standardGaussianMeasure := by
    convert hrawsecond using 1
    ext z
    rfl
  apply memLp_one_iff_integrable.mp
  exact hdivone.sub (hfirst.add hsecond)

/-- On each fixed closed observation ball, the true posterior's coordinate
divergence admits an explicit local Gaussian essential bound.  The factor two
only converts operator norm to the trace in product coordinates. -/
theorem exists_posteriorVelocityCoordinateDivergence_memLp_top_closedBall
    {κ c t R : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (z : ℝ × ℝ) :
    ∃ K : ℝ≥0,
      (∀ᵐ w ∂standardGaussianMeasure.restrict (closedBall z R),
        ‖posteriorVelocityCoordinateDivergence κ c t w‖ ≤ K) ∧
      MemLp (posteriorVelocityCoordinateDivergence κ c t) ∞
        (standardGaussianMeasure.restrict (closedBall z R)) := by
  letI : IsFiniteMeasure (standardGaussianMeasure.restrict (closedBall z R)) := by
    infer_instance
  obtain ⟨K, hbound, _⟩ :=
    exists_posteriorVelocity_fderiv_memLp_top_closedBall
      (κ := κ) hc hc1 ht0 ht1 z
  refine ⟨2 * K, ?_, ?_⟩
  · filter_upwards [hbound] with w hw
    rw [Real.norm_eq_abs]
    calc
      |posteriorVelocityCoordinateDivergence κ c t w| ≤
          |(fderiv ℝ (posteriorVelocity κ c t) w (1, 0)).1| +
            |(fderiv ℝ (posteriorVelocity κ c t) w (0, 1)).2| := abs_add_le _ _
      _ ≤ ‖fderiv ℝ (posteriorVelocity κ c t) w (1, 0)‖ +
            ‖fderiv ℝ (posteriorVelocity κ c t) w (0, 1)‖ := by
          rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
          exact add_le_add (norm_fst_le _) (norm_snd_le _)
      _ ≤ ‖fderiv ℝ (posteriorVelocity κ c t) w‖ * ‖((1, 0) : ℝ × ℝ)‖ +
            ‖fderiv ℝ (posteriorVelocity κ c t) w‖ * ‖((0, 1) : ℝ × ℝ)‖ := by
          exact add_le_add
            (ContinuousLinearMap.le_opNorm _ _)
            (ContinuousLinearMap.le_opNorm _ _)
      _ = 2 * ‖fderiv ℝ (posteriorVelocity κ c t) w‖ := by
          norm_num [Prod.norm_def]
          ring
      _ ≤ (2 * K : ℝ) := by
          nlinarith
      _ = ((2 * K : ℝ≥0) : ℝ) := by norm_num
  · exact memLp_top_of_bound
      (posteriorVelocityCoordinateDivergence_measurable κ c t).aestronglyMeasurable
      (2 * K) (by
        filter_upwards [hbound] with w hw
        rw [Real.norm_eq_abs]
        calc
          |posteriorVelocityCoordinateDivergence κ c t w| ≤
              |(fderiv ℝ (posteriorVelocity κ c t) w (1, 0)).1| +
                |(fderiv ℝ (posteriorVelocity κ c t) w (0, 1)).2| := abs_add_le _ _
          _ ≤ ‖fderiv ℝ (posteriorVelocity κ c t) w (1, 0)‖ +
                ‖fderiv ℝ (posteriorVelocity κ c t) w (0, 1)‖ := by
              rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
              exact add_le_add (norm_fst_le _) (norm_snd_le _)
          _ ≤ ‖fderiv ℝ (posteriorVelocity κ c t) w‖ * ‖((1, 0) : ℝ × ℝ)‖ +
                ‖fderiv ℝ (posteriorVelocity κ c t) w‖ * ‖((0, 1) : ℝ × ℝ)‖ := by
              exact add_le_add
                (ContinuousLinearMap.le_opNorm _ _)
                (ContinuousLinearMap.le_opNorm _ _)
          _ = 2 * ‖fderiv ℝ (posteriorVelocity κ c t) w‖ := by
              norm_num [Prod.norm_def]
              ring
          _ ≤ (2 * K : ℝ) := by
              nlinarith
          _ = ((2 * K : ℝ≥0) : ℝ) := by norm_num)

/-- The same exact quotient therefore has locally finite Gaussian `L²`
coordinate-divergence energy.  No radius-uniform constant is asserted. -/
theorem exists_posteriorVelocityCoordinateDivergence_memLp_two_closedBall
    {κ c t R : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (z : ℝ × ℝ) :
    ∃ K : ℝ≥0,
      (∀ᵐ w ∂standardGaussianMeasure.restrict (closedBall z R),
        ‖posteriorVelocityCoordinateDivergence κ c t w‖ ≤ K) ∧
      MemLp (posteriorVelocityCoordinateDivergence κ c t) (2 : ℝ≥0∞)
        (standardGaussianMeasure.restrict (closedBall z R)) := by
  letI : IsFiniteMeasure (standardGaussianMeasure.restrict (closedBall z R)) := by
    infer_instance
  obtain ⟨K, hbound, htop⟩ :=
    exists_posteriorVelocityCoordinateDivergence_memLp_top_closedBall
      (κ := κ) hc hc1 ht0 ht1 z
  exact ⟨K, hbound, htop.mono_exponent (by norm_num)⟩

end

end VPSP.RadialTwistPosteriorFixedRefreshDerivativeTail

#print axioms
  VPSP.RadialTwistPosteriorFixedRefreshDerivativeTail.posteriorVelocityCoordinateDivergence_measurable
#print axioms
  VPSP.RadialTwistPosteriorFixedRefreshDerivativeTail.norm_posteriorVelocityCoordinateDivergence_le_two_mul_fderiv_norm
#print axioms
  VPSP.RadialTwistPosteriorFixedRefreshDerivativeTail.posteriorVelocityCoordinateDivergence_memLp_two_of_fderiv_memLp_two
#print axioms
  VPSP.RadialTwistPosteriorFixedRefreshDerivativeTail.posteriorVelocityCoordinateGaussianDivergence_integrable_of_fderiv_memLp_two
#print axioms
  VPSP.RadialTwistPosteriorFixedRefreshDerivativeTail.exists_posteriorVelocityCoordinateDivergence_memLp_top_closedBall
#print axioms
  VPSP.RadialTwistPosteriorFixedRefreshDerivativeTail.exists_posteriorVelocityCoordinateDivergence_memLp_two_closedBall
