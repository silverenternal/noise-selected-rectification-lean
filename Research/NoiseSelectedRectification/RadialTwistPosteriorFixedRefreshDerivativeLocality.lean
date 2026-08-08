import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Research.NoiseSelectedRectification.RadialTwistPosteriorFixedRefreshLocalLipschitz

/-!
# Fixed-refresh derivative locality for the calibrated posterior field

For a physical positive refresh and a preterminal time, this file turns the
already established compact Lipschitz estimates for the *actual posterior
quotient* into derivative information that is useful, but deliberately local:

* `fderiv` is an everywhere Borel measurable selected derivative field;
* it is `L^∞` on every fixed Gaussian observation ball, with a certified
  radius-dependent constant;
* the posterior quotient is Fréchet differentiable at
  `standardGaussianMeasure`-almost every point globally.

The result is not a global Gaussian Sobolev estimate.  The constants produced
on growing balls are not controlled as the radius tends to infinity, and no
Gaussian divergence, exponential negative-divergence, compression, or RLF is
claimed here.
-/

namespace VPSP.RadialTwistPosteriorFixedRefreshDerivativeLocality

open Set Metric MeasureTheory
open scoped NNReal ENNReal
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCausticLaw
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorFixedRefreshLocalLipschitz

noncomputable section

/-- `fderiv` supplies an everywhere Borel derivative selection for the exact
posterior quotient.  At its nondifferentiability null set it uses Mathlib's
standard zero convention; the theorem below separately proves that this set
is Gaussian-null. -/
theorem posteriorVelocity_fderiv_measurable
    (κ c t : ℝ) :
    Measurable (fderiv ℝ (posteriorVelocity κ c t)) :=
  measurable_fderiv ℝ _

/-- On every fixed closed ball, the Borel `fderiv` selection for the genuine
posterior quotient has an actual Gaussian `L^∞` certificate.  The outer ball
has radius `R + 1`, so that its Lipschitz estimate remains valid in a
neighbourhood of every point of the requested closed ball, including its
boundary. -/
theorem exists_posteriorVelocity_fderiv_memLp_top_closedBall
    {κ c t R : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (z : ℝ × ℝ) :
    ∃ K : ℝ≥0,
      (∀ᵐ w ∂standardGaussianMeasure.restrict (closedBall z R),
        ‖fderiv ℝ (posteriorVelocity κ c t) w‖ ≤ K) ∧
      MemLp (fderiv ℝ (posteriorVelocity κ c t)) ∞
        (standardGaussianMeasure.restrict (closedBall z R)) := by
  let f : (ℝ × ℝ) → (ℝ × ℝ) := posteriorVelocity κ c t
  have hlocal : LocallyLipschitz f :=
    posteriorVelocity_locallyLipschitz_fixed_refresh hc hc1 ht0 ht1
  obtain ⟨K, hK⟩ :=
    hlocal.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall z (R + 1))
  letI : IsFiniteMeasure (standardGaussianMeasure.restrict (closedBall z R)) := by
    infer_instance
  have hbound : ∀ᵐ w ∂standardGaussianMeasure.restrict (closedBall z R),
      ‖fderiv ℝ (posteriorVelocity κ c t) w‖ ≤ K := by
    rw [ae_restrict_iff' measurableSet_closedBall]
    filter_upwards with w hw
    have hinside : w ∈ ball z (R + 1) := by
      rw [mem_ball]
      have hdist : dist w z ≤ R := by
        simpa [mem_closedBall] using hw
      linarith
    have hderiv_bound := norm_fderiv_le_of_lipschitzOn ℝ
      (closedBall_mem_nhds_of_mem hinside) hK
    simpa [f] using hderiv_bound
  refine ⟨K, hbound, memLp_top_of_bound
    (posteriorVelocity_fderiv_measurable κ c t).aestronglyMeasurable K hbound⟩

/-- The local `L^∞` certificate in particular gives a local Gaussian `L²`
derivative bound.  This is the strongest currently certified Sobolev-style
row: its constant is allowed to depend on the observation radius. -/
theorem exists_posteriorVelocity_fderiv_memLp_two_closedBall
    {κ c t R : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (z : ℝ × ℝ) :
    ∃ K : ℝ≥0,
      (∀ᵐ w ∂standardGaussianMeasure.restrict (closedBall z R),
        ‖fderiv ℝ (posteriorVelocity κ c t) w‖ ≤ K) ∧
      MemLp (fderiv ℝ (posteriorVelocity κ c t)) (2 : ℝ≥0∞)
        (standardGaussianMeasure.restrict (closedBall z R)) := by
  letI : IsFiniteMeasure (standardGaussianMeasure.restrict (closedBall z R)) := by
    infer_instance
  obtain ⟨K, hbound, hK⟩ :=
    exists_posteriorVelocity_fderiv_memLp_top_closedBall
      (κ := κ) hc hc1 ht0 ht1 z
  exact ⟨K, hbound, hK.mono_exponent (by norm_num)⟩

/-- Exhausting the plane by countably many compact balls upgrades the local
Rademacher certificates to a global almost-everywhere differentiability
statement for the exact posterior quotient under Lebesgue measure.  This is
only an a.e. differentiability theorem; it supplies no integrable global
majorant for the derivatives. -/
theorem posteriorVelocity_ae_differentiableAt_volume
    {κ c t : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∀ᵐ w ∂volume, DifferentiableAt ℝ (posteriorVelocity κ c t) w := by
  rw [MeasureTheory.ae_iff]
  let bad : Set (ℝ × ℝ) := {w | ¬ DifferentiableAt ℝ (posteriorVelocity κ c t) w}
  have hcover : bad ⊆ ⋃ n : ℕ, bad ∩ ball (0 : ℝ × ℝ) (n : ℝ) := by
    intro w hw
    obtain ⟨n, hn⟩ := exists_nat_gt ‖w‖
    refine mem_iUnion.mpr ⟨n, ?_⟩
    refine ⟨hw, ?_⟩
    rw [mem_ball, dist_zero_right]
    exact hn
  apply measure_mono_null hcover
  apply measure_iUnion_null
  intro n
  have hlocal : LocallyLipschitz (posteriorVelocity κ c t) :=
    posteriorVelocity_locallyLipschitz_fixed_refresh hc hc1 ht0 ht1
  obtain ⟨K, hK⟩ :=
    hlocal.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : ℝ × ℝ) (n : ℝ))
  have hball : ∀ᵐ w ∂volume,
      w ∈ ball (0 : ℝ × ℝ) (n : ℝ) →
        DifferentiableAt ℝ (posteriorVelocity κ c t) w := by
    filter_upwards [hK.ae_differentiableWithinAt_of_mem] with w hw hmem
    exact (hw (ball_subset_closedBall hmem)).differentiableAt
      (closedBall_mem_nhds_of_mem hmem)
  have hzero := (MeasureTheory.ae_iff.mp hball)
  have hset :
      {w | ¬ (w ∈ ball (0 : ℝ × ℝ) (n : ℝ) →
        DifferentiableAt ℝ (posteriorVelocity κ c t) w)} =
        bad ∩ ball (0 : ℝ × ℝ) (n : ℝ) := by
    ext w
    simp only [mem_setOf_eq, mem_inter_iff, bad, mem_setOf_eq]
    tauto
  rw [hset] at hzero
  exact hzero

/-- The global a.e. differentiability conclusion transfers to the actual
standard-Gaussian reference measure by absolute continuity. -/
theorem posteriorVelocity_ae_differentiableAt_standardGaussian
    {κ c t : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∀ᵐ w ∂standardGaussianMeasure,
      DifferentiableAt ℝ (posteriorVelocity κ c t) w := by
  exact standardGaussianMeasure_absolutelyContinuous_volume.ae_le
    (posteriorVelocity_ae_differentiableAt_volume hc hc1 ht0 ht1)

end

end VPSP.RadialTwistPosteriorFixedRefreshDerivativeLocality

#print axioms
  VPSP.RadialTwistPosteriorFixedRefreshDerivativeLocality.posteriorVelocity_fderiv_measurable
#print axioms
  VPSP.RadialTwistPosteriorFixedRefreshDerivativeLocality.exists_posteriorVelocity_fderiv_memLp_top_closedBall
#print axioms
  VPSP.RadialTwistPosteriorFixedRefreshDerivativeLocality.exists_posteriorVelocity_fderiv_memLp_two_closedBall
#print axioms
  VPSP.RadialTwistPosteriorFixedRefreshDerivativeLocality.posteriorVelocity_ae_differentiableAt_volume
#print axioms
  VPSP.RadialTwistPosteriorFixedRefreshDerivativeLocality.posteriorVelocity_ae_differentiableAt_standardGaussian
