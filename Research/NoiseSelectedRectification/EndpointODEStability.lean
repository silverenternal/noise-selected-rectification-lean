import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Endpoint stability from an integrated velocity envelope

This module isolates the minimal deterministic bridge needed after a
positive-noise posterior velocity has been constructed.  It does not assume
an endpoint map or a rectification limit.  Instead it proves that an explicit
`L¹`-in-time error bound for the *advected* velocities controls the endpoint
of any trajectory satisfying the corresponding integral equation.

The distinction between Eulerian and advected velocity is deliberate.  An
estimate for `vₙ(t, z)` at fixed `z` cannot be inserted below until stability
of the characteristics has justified the estimate for
`vₙ(t, Xₙ(t))`.
-/

namespace VPSP.EndpointODEStability

open Filter MeasureTheory Set

noncomputable section

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A quantitative `L¹` envelope for velocity differences controls the
difference of their time integrals.  The conclusion is an endpoint estimate,
not an assumption about endpoint convergence. -/
theorem norm_integral_sub_integral_le_envelope
    (f g : ℝ → B) (h : ℝ → ℝ) (delta : ℝ)
    (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1)
    (hh : IntervalIntegrable h volume 0 1)
    (hpoint : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t - g t‖ ≤ delta * h t) :
    ‖(∫ t in (0 : ℝ)..1, f t) - ∫ t in (0 : ℝ)..1, g t‖ ≤
      delta * ∫ t in (0 : ℝ)..1, h t := by
  rw [← intervalIntegral.integral_sub hf hg]
  calc
    ‖∫ t in (0 : ℝ)..1, f t - g t‖ ≤
        ∫ t in (0 : ℝ)..1, ‖f t - g t‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ t in (0 : ℝ)..1, delta * h t := by
      exact intervalIntegral.integral_mono_on (by norm_num)
        (hf.sub hg).norm (hh.const_mul delta) hpoint
    _ = delta * ∫ t in (0 : ℝ)..1, h t := by
      rw [intervalIntegral.integral_const_mul]

/-- Filter-level form of the preceding quantitative estimate.  A vanishing
scalar error multiplying one fixed integrable envelope forces convergence of
the time-integrated velocities. -/
theorem integral_tendsto_of_scaled_envelope
    {I : Type*} {l : Filter I}
    (f : I → ℝ → B) (g : ℝ → B) (h : ℝ → ℝ)
    (delta : I → ℝ)
    (hf : ∀ i, IntervalIntegrable (f i) volume 0 1)
    (hg : IntervalIntegrable g volume 0 1)
    (hh : IntervalIntegrable h volume 0 1)
    (hpoint : ∀ i t, t ∈ Icc (0 : ℝ) 1 →
      ‖f i t - g t‖ ≤ delta i * h t)
    (hdelta : Tendsto delta l (nhds 0)) :
    Tendsto (fun i ↦ ∫ t in (0 : ℝ)..1, f i t) l
      (nhds (∫ t in (0 : ℝ)..1, g t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero
    (fun i ↦ norm_nonneg _)
    (fun i ↦ norm_integral_sub_integral_le_envelope
      (f i) g h (delta i) (hf i) hg hh (hpoint i))
    (by simpa using hdelta.mul_const (∫ t in (0 : ℝ)..1, h t))

/-- Minimal endpoint-ODE closure.  If each approximate trajectory satisfies
its Bochner integral equation, the initial states converge, and the advected
velocities satisfy a vanishing common-envelope estimate, then the endpoints
converge to the endpoint determined by the limiting integral equation.

No uniqueness theorem, conditional-density formula, or endpoint regularity is
hidden in the statement; those are separate obligations in an application. -/
theorem endpoint_tendsto_of_scaled_advected_velocity_envelope
    {I : Type*} {l : Filter I}
    (trajectory : I → ℝ → B) (initial : B)
    (advected : I → ℝ → B) (limitAdvected : ℝ → B)
    (h : ℝ → ℝ) (delta : I → ℝ)
    (htrajectory : ∀ i,
      trajectory i 1 = trajectory i 0 +
        ∫ t in (0 : ℝ)..1, advected i t)
    (hinitial : Tendsto (fun i ↦ trajectory i 0) l (nhds initial))
    (hadvected : ∀ i, IntervalIntegrable (advected i) volume 0 1)
    (hlimit : IntervalIntegrable limitAdvected volume 0 1)
    (henvelope : IntervalIntegrable h volume 0 1)
    (hpoint : ∀ i t, t ∈ Icc (0 : ℝ) 1 →
      ‖advected i t - limitAdvected t‖ ≤ delta i * h t)
    (hdelta : Tendsto delta l (nhds 0)) :
    Tendsto (fun i ↦ trajectory i 1) l
      (nhds (initial + ∫ t in (0 : ℝ)..1, limitAdvected t)) := by
  have hintegral := integral_tendsto_of_scaled_envelope
    advected limitAdvected h delta hadvected hlimit henvelope hpoint hdelta
  have hadd := hinitial.add hintegral
  exact hadd.congr' <| Eventually.of_forall fun i ↦ by
    exact (htrajectory i).symm

end

end VPSP.EndpointODEStability

#print axioms VPSP.EndpointODEStability.norm_integral_sub_integral_le_envelope
#print axioms VPSP.EndpointODEStability.integral_tendsto_of_scaled_envelope
#print axioms VPSP.EndpointODEStability.endpoint_tendsto_of_scaled_advected_velocity_envelope
