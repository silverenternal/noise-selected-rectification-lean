import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Beyond-all-orders decay of the caustic Gaussian tail

This module certifies the scalar asymptotic used in the radial-twist caustic
discussion.  It contains no geometric or probability assertion: the only
input is a positive exponential rate `a`.

For every natural order `N`,

`exp (-a / kappa) / kappa^N -> 0` as `kappa -> 0+`.

The proof first uses Mathlib's exponential domination theorem at `+∞` and
then composes it with `kappa ↦ kappa⁻¹`.  The specialization `a = pi / 2`
matches the Gaussian scale of the first radial-twist caustic.
-/

namespace VPSP.CausticGaussianTail

open Filter Topology
open Asymptotics

noncomputable section

/-- Exponential tail normalized by the `N`th algebraic order. -/
def normalizedTail (a : ℝ) (N : ℕ) (kappa : ℝ) : ℝ :=
  Real.exp (-a / kappa) / kappa ^ N

/-- Exponential decay dominates every natural polynomial order at `+∞`, with
an arbitrary positive exponential rate. -/
theorem tendsto_pow_mul_exp_neg_mul_atTop
    {a : ℝ} (ha : 0 < a) (N : ℕ) :
    Tendsto (fun x : ℝ => x ^ N * Real.exp (-a * x)) atTop (𝓝 0) := by
  have hrpow :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (N : ℝ) a ha
  apply hrpow.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.rpow_natCast]

/-- The caustic exponential is beyond every algebraic order as the positive
parameter tends to zero. -/
theorem tendsto_normalizedTail_nhdsGT_zero
    {a : ℝ} (ha : 0 < a) (N : ℕ) :
    Tendsto (normalizedTail a N) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have htop := tendsto_pow_mul_exp_neg_mul_atTop ha N
  have hcomp := htop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  apply hcomp.congr'
  filter_upwards [self_mem_nhdsWithin] with kappa hkappa
  simp only [Function.comp_apply, normalizedTail, div_eq_mul_inv, inv_pow]
  ring

/-- Little-oh formulation of the same beyond-all-orders statement. -/
theorem tail_isLittleO_power_nhdsGT_zero
    {a : ℝ} (ha : 0 < a) (N : ℕ) :
    (fun kappa : ℝ => Real.exp (-a / kappa)) =o[𝓝[>] (0 : ℝ)]
      (fun kappa : ℝ => kappa ^ N) := by
  rw [isLittleO_iff_tendsto']
  · change Tendsto (normalizedTail a N) (𝓝[>] (0 : ℝ)) (𝓝 0)
    exact tendsto_normalizedTail_nhdsGT_zero ha N
  · filter_upwards [self_mem_nhdsWithin] with kappa hkappa
    intro hzero
    exact (pow_ne_zero N (ne_of_gt hkappa) hzero).elim

/-- The scale appearing at the first positive radial-twist caustic. -/
def radialTwistNormalizedTail (N : ℕ) (kappa : ℝ) : ℝ :=
  normalizedTail (Real.pi / 2) N kappa

/-- The radial-twist Gaussian caustic scale `exp (-pi/(2*kappa))` is smaller
than every positive-side algebraic order. -/
theorem tendsto_radialTwistNormalizedTail_nhdsGT_zero (N : ℕ) :
    Tendsto (radialTwistNormalizedTail N) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  unfold radialTwistNormalizedTail
  exact tendsto_normalizedTail_nhdsGT_zero (by positivity) N

/-- Little-oh version specialized to the radial-twist caustic scale. -/
theorem radialTwistTail_isLittleO_power_nhdsGT_zero (N : ℕ) :
    (fun kappa : ℝ => Real.exp (-(Real.pi / 2) / kappa)) =o[𝓝[>] (0 : ℝ)]
      (fun kappa : ℝ => kappa ^ N) := by
  exact tail_isLittleO_power_nhdsGT_zero (by positivity) N

end

end VPSP.CausticGaussianTail

#print axioms VPSP.CausticGaussianTail.tendsto_pow_mul_exp_neg_mul_atTop
#print axioms VPSP.CausticGaussianTail.tendsto_normalizedTail_nhdsGT_zero
#print axioms VPSP.CausticGaussianTail.tail_isLittleO_power_nhdsGT_zero
#print axioms VPSP.CausticGaussianTail.tendsto_radialTwistNormalizedTail_nhdsGT_zero
#print axioms VPSP.CausticGaussianTail.radialTwistTail_isLittleO_power_nhdsGT_zero
