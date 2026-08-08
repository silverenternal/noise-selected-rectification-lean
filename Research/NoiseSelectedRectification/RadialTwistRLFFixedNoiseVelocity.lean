import Research.NoiseSelectedRectification.PosteriorVelocityBayesCalibration
import Research.NoiseSelectedRectification.RadialTwistCM4UniformConditionalMoment

/-!
# Fixed-refresh Gaussian `L²` gate for the posterior field

This module closes only the velocity-integrability row needed before an RLF
theorem can even be considered.  It combines the CM4 conditional-moment
estimate with the exact posterior-velocity reduction; it does not differentiate
the quotient and therefore makes no Sobolev, divergence, compression, or RLF
claim.

The refresh is fixed strictly inside `(0,1)` and time stays on a compact
preterminal interval.  Those restrictions are essential: this is not a
terminal or zero-refresh estimate.
-/

namespace VPSP.RadialTwistRLFFixedNoiseVelocity

open Set MeasureTheory
open scoped ENNReal
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianRadialTwistFlow
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorVelocityGrowth
open VPSP.RadialTwistCM4UniformConditionalMoment
open VPSP.PosteriorVelocityBayesCalibration

noncomputable section

/-- For one fixed physical refresh, CM4 yields a genuine global affine growth
bound for the *same* posterior quotient on every compact preterminal time
interval.  The constants may depend on `κ`, `c`, and `T`. -/
theorem exists_fixed_refresh_preterminal_linear_velocity_bound
    {κ c T : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hc1 : c < 1)
    (hT0 : 0 ≤ T) (hT : T < 1) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (t : ℝ) (_ : t ∈ Icc (0 : ℝ) T) (z : ℝ × ℝ),
        ‖posteriorVelocity κ c t z‖ ≤ A + B * ‖z‖ := by
  obtain ⟨A0, B0, hA0, hB0, hmoment⟩ :=
    exists_compact_preterminal_linear_posteriorConditionalFirstMoment_bound
      (kappa := κ) (cMin := c) (cMax := c) (T := T)
      hκ hc le_rfl hc1 hT0 hT
  let A := 2 * (1 - T)⁻¹ * A0
  let B := (1 - T)⁻¹ * (2 * B0 + 1)
  have hinv : 0 ≤ (1 - T)⁻¹ :=
    (inv_pos.mpr (sub_pos.mpr hT)).le
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (mul_nonneg (by norm_num) hinv) hA0
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg hinv (by nlinarith)
  refine ⟨A, B, hA, hB, ?_⟩
  intro t ht z
  have hfixedMoment : ∀ s ∈ Icc (0 : ℝ) T, ∀ y : ℝ × ℝ,
      posteriorConditionalFirstMoment κ c s y ≤ A0 + B0 * ‖y‖ := by
    intro s hs y
    exact hmoment c s y le_rfl le_rfl hs.1 hs.2
  simpa [A, B] using
    norm_posteriorVelocity_le_preterminal_linear_of_conditionalFirstMoment
      (κ := κ) (c := c) (T := T) hc hT hA0 hB0 hfixedMoment ht z

/-- The exact fixed-refresh posterior quotient belongs to Gaussian `L²` at
each preterminal time.  This proves the spatial `L²` portion of an
Ambrosio--Figalli-style hypothesis package, but deliberately not its time
integral, weak derivative, Gaussian divergence, or compression conditions. -/
theorem posteriorVelocity_memLp_two_fixed_refresh_preterminal
    {κ c T t : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hc1 : c < 1)
    (hT0 : 0 ≤ T) (hT : T < 1) (ht : t ∈ Icc (0 : ℝ) T) :
    MemLp (posteriorVelocity κ c t) (2 : ℝ≥0∞) standardGaussianMeasure := by
  obtain ⟨A, B, hA, hB, hbound⟩ :=
    exists_fixed_refresh_preterminal_linear_velocity_bound hκ hc hc1 hT0 hT
  have ht1 : t < 1 := ht.2.trans_lt hT
  have hmajorant : MemLp (fun z : ℝ × ℝ => A + B * ‖z‖)
      (2 : ℝ≥0∞) standardGaussianMeasure := by
    exact (memLp_const A).add (position_memLp_two.norm.const_mul B)
  apply hmajorant.mono
  · exact (continuous_posteriorVelocity κ hc ht1).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact hbound t ht z
      · exact add_nonneg hA (mul_nonneg hB (norm_nonneg z))

end

end VPSP.RadialTwistRLFFixedNoiseVelocity

#print axioms
  VPSP.RadialTwistRLFFixedNoiseVelocity.exists_fixed_refresh_preterminal_linear_velocity_bound
#print axioms
  VPSP.RadialTwistRLFFixedNoiseVelocity.posteriorVelocity_memLp_two_fixed_refresh_preterminal
