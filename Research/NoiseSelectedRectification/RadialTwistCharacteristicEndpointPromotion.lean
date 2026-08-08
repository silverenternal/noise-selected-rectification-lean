import Research.NoiseSelectedRectification.EndpointODEStability
import Research.NoiseSelectedRectification.RadialTwistPositiveNoiseVelocity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Promotion from fixed-centre velocity limits to characteristic endpoints

Fixed-centre convergence of a posterior velocity is not an ODE endpoint
theorem.  This module isolates the two additional deterministic gates:

1. a tracking estimate promoting velocity convergence at the limiting centre
   to convergence along the moving approximate characteristic;
2. one common `L¹`-in-time envelope allowing passage through the Bochner time
   integral.

The final radial specialization uses the actual `posteriorVelocity`, but all
spatial tracking, measurability, domination, and integral-equation hypotheses
remain explicit.  No global characteristic, uniqueness, or selection theorem
is asserted.
-/

namespace VPSP.RadialTwistCharacteristicEndpointPromotion

open Filter MeasureTheory Set
open VPSP.RadialTwistPositiveNoiseVelocity

noncomputable section

variable {B : Type*} [NormedAddCommGroup B]

/-- A fixed-centre limit promotes to the moving centre once their velocity
gap tends to zero.  This is the exact logical bridge missing from purely
Eulerian pointwise convergence. -/
theorem advected_tendsto_of_fixed_center_and_tracking_error
    {I : Type*} {l : Filter I}
    (velocity : I → B → B) (movingCenter : I → B) (fixedCenter limit : B)
    (hfixed : Tendsto (fun i => velocity i fixedCenter) l (nhds limit))
    (htracking : Tendsto
      (fun i => ‖velocity i (movingCenter i) - velocity i fixedCenter‖)
      l (nhds 0)) :
    Tendsto (fun i => velocity i (movingCenter i)) l (nhds limit) := by
  have hdiff : Tendsto
      (fun i => velocity i (movingCenter i) - velocity i fixedCenter)
      l (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa using htracking
  have hadd := hdiff.add hfixed
  simpa using hadd

/-- A quantitative spatial tracking estimate with vanishing scalar amplitude
implies the preceding tracking-error hypothesis. -/
theorem advected_tendsto_of_scaled_tracking_envelope
    {I : Type*} {l : Filter I}
    (velocity : I → B → B) (movingCenter : I → B) (fixedCenter limit : B)
    (delta : I → ℝ) (trackingScale : ℝ)
    (hfixed : Tendsto (fun i => velocity i fixedCenter) l (nhds limit))
    (htracking : ∀ i,
      ‖velocity i (movingCenter i) - velocity i fixedCenter‖ ≤
        delta i * trackingScale)
    (hdelta : Tendsto delta l (nhds 0)) :
    Tendsto (fun i => velocity i (movingCenter i)) l (nhds limit) := by
  apply advected_tendsto_of_fixed_center_and_tracking_error
    velocity movingCenter fixedCenter limit hfixed
  exact squeeze_zero
    (fun i => norm_nonneg _)
    htracking
    (by simpa using hdelta.mul_const trackingScale)

/-- Dominated convergence for advected velocities on the actual time window,
followed by the characteristic integral equation, yields endpoint
convergence.  Unlike the scaled-envelope theorem in `EndpointODEStability`,
this version only needs pointwise a.e. convergence plus a common integrable
majorant. -/
theorem endpoint_tendsto_of_dominated_advected_velocity
    [NormedSpace ℝ B] {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
    (trajectory : I → ℝ → B) (initial : B)
    (advected : I → ℝ → B) (limitAdvected : ℝ → B)
    (bound : ℝ → ℝ)
    (htrajectory : ∀ i,
      trajectory i 1 = trajectory i 0 +
        ∫ t in (0 : ℝ)..1, advected i t)
    (hinitial : Tendsto (fun i => trajectory i 0) l (nhds initial))
    (hmeasurable : ∀ᶠ i in l,
      AEStronglyMeasurable (advected i) (volume.restrict (Ioc 0 1)))
    (hbound : ∀ᶠ i in l, ∀ᵐ t ∂volume.restrict (Ioc 0 1),
      ‖advected i t‖ ≤ bound t)
    (hboundIntegrable : Integrable bound (volume.restrict (Ioc 0 1)))
    (hpointwise : ∀ᵐ t ∂volume.restrict (Ioc 0 1),
      Tendsto (fun i => advected i t) l (nhds (limitAdvected t))) :
    Tendsto (fun i => trajectory i 1) l
      (nhds (initial + ∫ t in (0 : ℝ)..1, limitAdvected t)) := by
  have hintegralRestricted :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      bound hmeasurable hbound hboundIntegrable hpointwise
  have hintegral : Tendsto
      (fun i => ∫ t in (0 : ℝ)..1, advected i t) l
      (nhds (∫ t in (0 : ℝ)..1, limitAdvected t)) := by
    simpa only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      using hintegralRestricted
  have hadd := hinitial.add hintegral
  apply hadd.congr'
  exact Eventually.of_forall fun i => (htrajectory i).symm

/-- Combination of the two promotion gates.  Fixed-centre convergence is
assumed only almost everywhere in time; the actual advected velocities must
still admit one common `L¹` majorant. -/
theorem endpoint_tendsto_of_fixed_center_tracking_and_common_envelope
    [NormedSpace ℝ B] {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
    (trajectory : I → ℝ → B) (initial : B)
    (velocity : I → ℝ → B → B) (limitVelocity : ℝ → B → B)
    (limitCenter : ℝ → B) (bound : ℝ → ℝ)
    (htrajectory : ∀ i,
      trajectory i 1 = trajectory i 0 +
        ∫ t in (0 : ℝ)..1, velocity i t (trajectory i t))
    (hinitial : Tendsto (fun i => trajectory i 0) l (nhds initial))
    (hmeasurable : ∀ᶠ i in l,
      AEStronglyMeasurable (fun t => velocity i t (trajectory i t))
        (volume.restrict (Ioc 0 1)))
    (hbound : ∀ᶠ i in l, ∀ᵐ t ∂volume.restrict (Ioc 0 1),
      ‖velocity i t (trajectory i t)‖ ≤ bound t)
    (hboundIntegrable : Integrable bound (volume.restrict (Ioc 0 1)))
    (hfixed : ∀ᵐ t ∂volume.restrict (Ioc 0 1),
      Tendsto (fun i => velocity i t (limitCenter t)) l
        (nhds (limitVelocity t (limitCenter t))))
    (htracking : ∀ᵐ t ∂volume.restrict (Ioc 0 1),
      Tendsto
        (fun i => ‖velocity i t (trajectory i t) -
          velocity i t (limitCenter t)‖) l (nhds 0)) :
    Tendsto (fun i => trajectory i 1) l
      (nhds (initial + ∫ t in (0 : ℝ)..1,
        limitVelocity t (limitCenter t))) := by
  apply endpoint_tendsto_of_dominated_advected_velocity
    trajectory initial
    (fun i t => velocity i t (trajectory i t))
    (fun t => limitVelocity t (limitCenter t))
    bound htrajectory hinitial hmeasurable hbound hboundIntegrable
  filter_upwards [hfixed, htracking] with t hfixed_t htracking_t
  exact advected_tendsto_of_fixed_center_and_tracking_error
    (fun i z => velocity i t z) (fun i => trajectory i t)
    (limitCenter t) (limitVelocity t (limitCenter t))
    hfixed_t htracking_t

/-- Actual radial-posterior specialization.  The theorem deliberately keeps
the fixed-centre posterior limit, trajectory tracking error, common envelope,
and integral equation as hypotheses; current local posterior results do not
yet discharge them globally. -/
theorem radialPosterior_characteristic_endpoint_tendsto
    {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
    (κ : ℝ) (noise : I → ℝ)
    (trajectory : I → ℝ → (ℝ × ℝ)) (initial : ℝ × ℝ)
    (limitVelocity : ℝ → (ℝ × ℝ) → (ℝ × ℝ))
    (limitCenter : ℝ → (ℝ × ℝ)) (bound : ℝ → ℝ)
    (htrajectory : ∀ i,
      trajectory i 1 = trajectory i 0 +
        ∫ t in (0 : ℝ)..1,
          posteriorVelocity κ (noise i) t (trajectory i t))
    (hinitial : Tendsto (fun i => trajectory i 0) l (nhds initial))
    (hmeasurable : ∀ᶠ i in l,
      AEStronglyMeasurable
        (fun t => posteriorVelocity κ (noise i) t (trajectory i t))
        (volume.restrict (Ioc 0 1)))
    (hbound : ∀ᶠ i in l, ∀ᵐ t ∂volume.restrict (Ioc 0 1),
      ‖posteriorVelocity κ (noise i) t (trajectory i t)‖ ≤ bound t)
    (hboundIntegrable : Integrable bound (volume.restrict (Ioc 0 1)))
    (hfixed : ∀ᵐ t ∂volume.restrict (Ioc 0 1),
      Tendsto
        (fun i => posteriorVelocity κ (noise i) t (limitCenter t)) l
        (nhds (limitVelocity t (limitCenter t))))
    (htracking : ∀ᵐ t ∂volume.restrict (Ioc 0 1),
      Tendsto
        (fun i => ‖posteriorVelocity κ (noise i) t (trajectory i t) -
          posteriorVelocity κ (noise i) t (limitCenter t)‖) l (nhds 0)) :
    Tendsto (fun i => trajectory i 1) l
      (nhds (initial + ∫ t in (0 : ℝ)..1,
        limitVelocity t (limitCenter t))) := by
  exact endpoint_tendsto_of_fixed_center_tracking_and_common_envelope
    trajectory initial
    (fun i t z => posteriorVelocity κ (noise i) t z)
    limitVelocity limitCenter bound htrajectory hinitial hmeasurable hbound
    hboundIntegrable hfixed htracking

end

end VPSP.RadialTwistCharacteristicEndpointPromotion

#print axioms VPSP.RadialTwistCharacteristicEndpointPromotion.advected_tendsto_of_fixed_center_and_tracking_error
#print axioms VPSP.RadialTwistCharacteristicEndpointPromotion.endpoint_tendsto_of_dominated_advected_velocity
#print axioms VPSP.RadialTwistCharacteristicEndpointPromotion.endpoint_tendsto_of_fixed_center_tracking_and_common_envelope
#print axioms VPSP.RadialTwistCharacteristicEndpointPromotion.radialPosterior_characteristic_endpoint_tendsto
