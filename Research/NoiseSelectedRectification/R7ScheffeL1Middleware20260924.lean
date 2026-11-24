import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Scheffe middleware for equal-mass nonnegative densities

This module isolates the measure-theoretic step used by the R7 uniform-target
limit.  It keeps one fixed reference measure and the literal real-valued
density difference throughout.
-/

namespace VPSP.R7ScheffeL1Middleware20260924

open Filter MeasureTheory
open scoped Topology

/-- Scheffe's lemma for a sequence of nonnegative real densities over one
fixed measure: a.e. pointwise convergence and exact equality of all masses
imply convergence of the literal `L¹` density error. -/
theorem tendsto_integral_abs_sub_zero_of_ae_tendsto_of_nonneg_of_integral_eq
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℕ → X → ℝ) (q : X → ℝ)
    (hp : ∀ n, Integrable (p n) μ) (hq : Integrable q μ)
    (hp_nonneg : ∀ n, ∀ᵐ x ∂μ, 0 ≤ p n x)
    (hq_nonneg : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hpointwise : ∀ᵐ x ∂μ, Tendsto (fun n => p n x) atTop (𝓝 (q x)))
    (hmass : ∀ n, ∫ x, p n x ∂μ = ∫ x, q x ∂μ) :
    Tendsto (fun n => ∫ x, |p n x - q x| ∂μ) atTop (𝓝 0) := by
  let deficit : ℕ → X → ℝ := fun n x => (q x - p n x)⁺
  have hdeficit_meas : ∀ n, AEStronglyMeasurable (deficit n) μ := by
    intro n
    exact ((hq.sub (hp n)).aestronglyMeasurable).posPart
  have hdeficit_bound : ∀ n, ∀ᵐ x ∂μ, ‖deficit n x‖ ≤ q x := by
    intro n
    filter_upwards [hp_nonneg n, hq_nonneg] with x hpn hqn
    dsimp [deficit]
    rw [abs_of_nonneg (by positivity)]
    exact max_le (sub_le_self _ hpn) hqn
  have hdeficit_lim : ∀ᵐ x ∂μ,
      Tendsto (fun n => deficit n x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hpointwise] with x hx
    have hsub : Tendsto (fun n => q x - p n x) atTop (𝓝 (q x - q x)) :=
      tendsto_const_nhds.sub hx
    have hpos := continuous_posPart.continuousAt.tendsto.comp hsub
    simpa [deficit, Function.comp_def] using hpos
  have hdeficit_integral :
      Tendsto (fun n => ∫ x, deficit n x ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence q hdeficit_meas hq
      hdeficit_bound hdeficit_lim
  have habs (n : ℕ) :
      ∫ x, |p n x - q x| ∂μ = 2 * ∫ x, deficit n x ∂μ := by
    have hint : Integrable (fun x => q x - p n x) μ := hq.sub (hp n)
    have hid := integral_abs_eq_two_mul_integral_posPart_sub_integral hint
    have hzero : ∫ x, q x - p n x ∂μ = 0 := by
      rw [integral_sub hq (hp n), hmass n]
      exact sub_self _
    rw [hzero, sub_zero] at hid
    simpa only [abs_sub_comm, deficit] using hid
  have hmul := hdeficit_integral.const_mul 2
  simp only [mul_zero] at hmul
  exact hmul.congr' (Eventually.of_forall fun n => (habs n).symm)

end VPSP.R7ScheffeL1Middleware20260924

#print axioms VPSP.R7ScheffeL1Middleware20260924.tendsto_integral_abs_sub_zero_of_ae_tendsto_of_nonneg_of_integral_eq
