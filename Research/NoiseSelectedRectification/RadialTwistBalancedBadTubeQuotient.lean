import Research.NoiseSelectedRectification.RadialTwistBalancedBadTubeMass
import Research.NoiseSelectedRectification.RadialTwistBalancedLocalDenominator

/-!
# Actual normalized bad-tube contribution at contracted balance

This module is the first numerator/denominator quotient in CM3.  Its numerator
is the genuine likelihood-weighted planar source first moment restricted to
the complete disjoint positive-caustic tube family.  Its denominator is the
full actual posterior denominator.  The comparison uses the independently
constructed balance-surface lower bound, never the off-balance inverse.

The theorem controls the bad-phase part of the quotient.  A global linear
conditional-moment bound still needs the complementary good-phase estimate
and a target-adaptive remote-tube cutoff.
-/

namespace VPSP.RadialTwistBalancedBadTubeQuotient

open Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedBalanceTime
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistBalancedBadTubeMass
open VPSP.RadialTwistBalancedLocalDenominator

noncomputable section

def balancedBadTubeSourceFirstMoment
    (kappa c w : ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ x in ⋃ n : ℕ, positiveCausticSourceTube kappa w n,
    ‖x‖ * additiveGaussianKernelReal
      (ouPosteriorVariance c (contractedBalanceTime c))
      (ouContractedInterpolation kappa c (contractedBalanceTime c) x) z
      ∂standardGaussianMeasure

def balancedBadTubeConditionalContribution
    (kappa c w : ℝ) (z : ℝ × ℝ) : ℝ :=
  balancedBadTubeSourceFirstMoment kappa c w z /
    posteriorDenominatorReal kappa c (contractedBalanceTime c) z

theorem balancedBadTubeSourceFirstMoment_nonneg
    {kappa c w : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (z : ℝ × ℝ) :
    0 ≤ balancedBadTubeSourceFirstMoment kappa c w z := by
  unfold balancedBadTubeSourceFirstMoment
  exact integral_nonneg fun x => mul_nonneg (norm_nonneg x)
    (additiveGaussianKernelReal_nonneg
      (ouPosteriorVariance_pos hc
        (contractedBalanceTime_lt_one hc.le hc1)) _ _)

/-- Explicit genuine quotient bound for the full positive bad-tube family at
exact balance.  Every quantity on the right is finite and the denominator is
strictly positive under the displayed physical assumptions. -/
theorem balancedBadTubeConditionalContribution_le_explicit
    {kappa c eta w : ℝ}
    (hkappa : 0 < kappa) (hc : 0 < c) (hc1 : c < 1)
    (heta : 0 < eta) (hw : 0 ≤ w) (hphysical : w ≤ 4)
    (hwidth : 2 * w < 2 * Real.pi / kappa) (z : ℝ × ℝ) :
    balancedBadTubeConditionalContribution kappa c w z ≤
      ((2 * Real.pi *
          ouPosteriorVariance c (contractedBalanceTime c))⁻¹ *
        ∑' n : ℕ, actualBadTubeFirstMomentUpper kappa w n) /
        (balancedTargetDenominatorLower kappa c eta z).toReal := by
  let tstar := contractedBalanceTime c
  let N := balancedBadTubeSourceFirstMoment kappa c w z
  let U := (2 * Real.pi * ouPosteriorVariance c tstar)⁻¹ *
    ∑' n : ℕ, actualBadTubeFirstMomentUpper kappa w n
  let D := posteriorDenominatorReal kappa c tstar z
  let L := (balancedTargetDenominatorLower kappa c eta z).toReal
  have htstar : tstar < 1 := contractedBalanceTime_lt_one hc.le hc1
  have hNle : N ≤ U := by
    dsimp [N, U, tstar, balancedBadTubeSourceFirstMoment]
    exact setIntegral_weighted_norm_iUnion_positiveCausticSourceTube_le
      hc htstar hkappa hw hphysical hwidth z
  have hD : 0 < D := posteriorDenominatorReal_pos hc htstar z
  have hL : 0 < L := by
    dsimp [L]
    exact balancedTargetDenominatorLower_toReal_pos
      hkappa hc hc1 heta z
  have hLD : L ≤ D := by
    dsimp [L, D, tstar]
    exact balancedTargetDenominatorLower_toReal_le
      hkappa hc hc1 heta z
  have hU : 0 ≤ U := by
    dsimp [U]
    apply mul_nonneg
    · exact (inv_pos.mpr (by
        have hv := ouPosteriorVariance_pos hc htstar
        positivity)).le
    · exact tsum_nonneg fun n => by
        unfold actualBadTubeFirstMomentUpper
        positivity
  unfold balancedBadTubeConditionalContribution
  change N / D ≤ U / L
  exact (div_le_div_of_nonneg_right hNle hD.le).trans
    (div_le_div_of_nonneg_left hU hL hLD)

end

end VPSP.RadialTwistBalancedBadTubeQuotient

#print axioms VPSP.RadialTwistBalancedBadTubeQuotient.balancedBadTubeSourceFirstMoment_nonneg
#print axioms VPSP.RadialTwistBalancedBadTubeQuotient.balancedBadTubeConditionalContribution_le_explicit
