import Research.NoiseSelectedRectification.RadialTwistRLFFixedNoiseVelocity

/-!
# Fixed-refresh space--time Gaussian integrability of the posterior field

For one physical refresh `0 < c < 1` and one compact preterminal interval
`[0,T]`, CM4 gives a single affine bound for the actual posterior quotient.
This file turns that *uniform-in-time* bound into a genuine `L²` statement on
Lebesgue time times the reference Gaussian observation space.

The only extension used below clamps time to `[0,T]`; it is a technical
measurability device.  On the restricted product measure it agrees exactly
with the physical posterior quotient.  Nothing here supplies a spatial weak
derivative, a Gaussian divergence bound, a compression estimate, or a regular
Lagrangian flow.
-/

namespace VPSP.RadialTwistRLFTimeIntegrability

open Set MeasureTheory Topology
open scoped ENNReal
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianRadialTwistFlow
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistRLFFixedNoiseVelocity
open VPSP.RadialTwistPosteriorVelocityParameterContinuity

noncomputable section

abbrev TimeGaussianMeasure (T : ℝ) : Measure (ℝ × (ℝ × ℝ)) :=
  (volume.restrict (Icc (0 : ℝ) T)).prod standardGaussianMeasure

/-- The compact-time clamp used only to obtain an everywhere continuous
extension of the physical field. -/
def preterminalTimeClamp (T t : ℝ) : ℝ :=
  max 0 (min T t)

/-- The clamped extension is pointwise continuous in time and observation
whenever the physical refresh is positive and `T < 1`. -/
theorem continuous_clampedPosteriorVelocity
    {κ c T : ℝ} (hc : 0 < c) (hT0 : 0 ≤ T) (hT : T < 1) :
    Continuous (fun p : ℝ × (ℝ × ℝ) =>
      posteriorVelocity κ c (preterminalTimeClamp T p.1) p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hclamp_le : preterminalTimeClamp T p.1 ≤ T := by
    unfold preterminalTimeClamp
    exact max_le hT0 (min_le_left _ _)
  have hclamp_lt : preterminalTimeClamp T p.1 < 1 := hclamp_le.trans_lt hT
  have hparameter := parameterizedPosteriorVelocity_continuousAt
    (κ := κ) (p := (c, (preterminalTimeClamp T p.1, p.2))) hc hclamp_lt
  have hinsertion : ContinuousAt (fun q : ℝ × (ℝ × ℝ) => (c, q))
      (preterminalTimeClamp T p.1, p.2) := by
    exact continuous_const.continuousAt.prodMk continuousAt_id
  have hfixed_refresh : ContinuousAt
      (fun q : ℝ × (ℝ × ℝ) => posteriorVelocity κ c q.1 q.2)
      (preterminalTimeClamp T p.1, p.2) := by
    simpa [Function.comp_def, parameterizedPosteriorVelocity] using
      hparameter.comp hinsertion
  have htime_observation : ContinuousAt
      (fun q : ℝ × (ℝ × ℝ) => (preterminalTimeClamp T q.1, q.2)) p := by
    apply Continuous.continuousAt
    exact (continuous_max.comp (continuous_const.prodMk
      (continuous_min.comp (continuous_const.prodMk continuous_fst)))).prodMk continuous_snd
  have hcomp : ContinuousAt
      ((fun q : ℝ × (ℝ × ℝ) => posteriorVelocity κ c q.1 q.2) ∘
        fun r : ℝ × (ℝ × ℝ) => (preterminalTimeClamp T r.1, r.2)) p := by
    exact ContinuousAt.comp
      (g := fun q : ℝ × (ℝ × ℝ) => posteriorVelocity κ c q.1 q.2)
      (f := fun r : ℝ × (ℝ × ℝ) => (preterminalTimeClamp T r.1, r.2))
      hfixed_refresh htime_observation
  simpa [Function.comp_def, parameterizedPosteriorVelocity] using hcomp

/-- On the actual compact time strip, the clamped extension is literally the
same posterior quotient. -/
theorem clampedPosteriorVelocity_eq_physical_on_strip
    {κ c T t : ℝ} (_hT0 : 0 ≤ T) (ht : t ∈ Icc (0 : ℝ) T) (z : ℝ × ℝ) :
    posteriorVelocity κ c (preterminalTimeClamp T t) z = posteriorVelocity κ c t z := by
  have hclamp : preterminalTimeClamp T t = t := by
    unfold preterminalTimeClamp
    rw [min_eq_right ht.2, max_eq_right ht.1]
  rw [hclamp]

/-- CM4's affine majorant, lifted unchanged over the finite time factor, is
Gaussian space--time `L²`. -/
theorem affine_majorant_memLp_two_timeGaussian
    {A B T : ℝ} :
    MemLp (fun p : ℝ × (ℝ × ℝ) => A + B * ‖p.2‖)
      (2 : ℝ≥0∞) (TimeGaussianMeasure T) := by
  letI : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T)) := by infer_instance
  have hspace : MemLp (fun z : ℝ × ℝ => A + B * ‖z‖)
      (2 : ℝ≥0∞) standardGaussianMeasure := by
    exact (memLp_const A).add (position_memLp_two.norm.const_mul B)
  simpa [TimeGaussianMeasure] using hspace.comp_snd (volume.restrict (Icc (0 : ℝ) T))

/-- The clamped continuous extension is space--time Gaussian `L²`.  This is
the exact Fubini/Bochner entry supplied by CM4; no statement about derivatives
or transport compression is hidden in the proof. -/
theorem clampedPosteriorVelocity_memLp_two_timeGaussian
    {κ c T : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hc1 : c < 1)
    (hT0 : 0 ≤ T) (hT : T < 1) :
    MemLp (fun p : ℝ × (ℝ × ℝ) =>
      posteriorVelocity κ c (preterminalTimeClamp T p.1) p.2)
      (2 : ℝ≥0∞) (TimeGaussianMeasure T) := by
  letI : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T)) := by infer_instance
  obtain ⟨A, B, hA, hB, hbound⟩ :=
    exists_fixed_refresh_preterminal_linear_velocity_bound hκ hc hc1 hT0 hT
  refine (affine_majorant_memLp_two_timeGaussian (A := A) (B := B) (T := T)).mono
    (continuous_clampedPosteriorVelocity hc hT0 hT).stronglyMeasurable.aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · exact hbound (preterminalTimeClamp T p.1) (by
      constructor
      · unfold preterminalTimeClamp
        exact le_max_left _ _
      · unfold preterminalTimeClamp
        exact max_le hT0 (min_le_left _ _)) p.2
  · exact add_nonneg hA (mul_nonneg hB (norm_nonneg p.2))

/-- The unmodified physical posterior quotient has genuine `L²` integrability
on compact preterminal time times the reference Gaussian space.  The equality
with the clamped extension is established on the *actual product measure*, so
this does not integrate a family of unrelated slice-wise representatives. -/
theorem posteriorVelocity_memLp_two_timeGaussian
    {κ c T : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hc1 : c < 1)
    (hT0 : 0 ≤ T) (hT : T < 1) :
    MemLp (fun p : ℝ × (ℝ × ℝ) => posteriorVelocity κ c p.1 p.2)
      (2 : ℝ≥0∞) (TimeGaussianMeasure T) := by
  letI : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T)) := by infer_instance
  have heq :
      (fun p : ℝ × (ℝ × ℝ) => posteriorVelocity κ c p.1 p.2) =ᵐ[TimeGaussianMeasure T]
        (fun p : ℝ × (ℝ × ℝ) =>
          posteriorVelocity κ c (preterminalTimeClamp T p.1) p.2) := by
    rw [TimeGaussianMeasure, Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hp
    exact (clampedPosteriorVelocity_eq_physical_on_strip hT0 hp.1 p.2).symm
  exact (memLp_congr_ae heq).mpr
    (clampedPosteriorVelocity_memLp_two_timeGaussian hκ hc hc1 hT0 hT)

/-- Finite reference space--time measure turns the proved `L²` theorem into
the `L¹`/Bochner integrability needed for time-product Fubini manipulations. -/
theorem posteriorVelocity_integrable_timeGaussian
    {κ c T : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hc1 : c < 1)
    (hT0 : 0 ≤ T) (hT : T < 1) :
    Integrable (fun p : ℝ × (ℝ × ℝ) => posteriorVelocity κ c p.1 p.2)
      (TimeGaussianMeasure T) := by
  letI : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T)) := by infer_instance
  letI : IsFiniteMeasure (TimeGaussianMeasure T) := by infer_instance
  exact (posteriorVelocity_memLp_two_timeGaussian hκ hc hc1 hT0 hT).integrable (by norm_num)

end

end VPSP.RadialTwistRLFTimeIntegrability

#print axioms VPSP.RadialTwistRLFTimeIntegrability.continuous_clampedPosteriorVelocity
#print axioms VPSP.RadialTwistRLFTimeIntegrability.clampedPosteriorVelocity_memLp_two_timeGaussian
#print axioms VPSP.RadialTwistRLFTimeIntegrability.posteriorVelocity_memLp_two_timeGaussian
#print axioms VPSP.RadialTwistRLFTimeIntegrability.posteriorVelocity_integrable_timeGaussian
