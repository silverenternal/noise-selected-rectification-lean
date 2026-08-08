import Research.NoiseSelectedRectification.RadialTwistBalancedStripQuotient
import Research.NoiseSelectedRectification.RadialTwistNearBalanceRadialDenominator

/-!
# Genuine posterior quotient in the actual-time transition regime

The core/good/all-integer-bad decomposition is time-local.  This file couples
it to the fresh actual-time denominator, replacing the shrinking transported
balance strip by a dimensionless relative-gap condition.
-/

namespace VPSP.RadialTwistNearBalanceQuotient

open Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedCoercivity
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistPosteriorVelocityGrowth
open VPSP.RadialTwistBalancedGoodPhaseNumerator
open VPSP.RadialTwistBalancedRemoteTubeCutoff
open VPSP.RadialTwistBalancedAllIntegerBadTail
open VPSP.RadialTwistBalancedStripQuotient
open VPSP.RadialTwistNearBalanceDenominator
open VPSP.OUPosteriorBoundaryLayer

noncomputable section

/-- Full genuine quotient under the target-independent actual-time
relative-gap condition.  The numerator decomposition never transports a root;
the denominator is the fresh local box built at the same `t`. -/
theorem nearBalancePosteriorConditionalFirstMoment_le_remoteFactored
    {kappa c t eta theta S w : ℝ}
    (hkappa : 0 < kappa) (hc : 0 < c) (hc1 : c ≤ 1)
    (heta : 0 < eta) (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hphase : 0 < contractedIdentityCoefficient c t + t)
    (htheta0 : 0 ≤ theta)
    (htheta : theta ^ 2 *
      (1 + (4 + 3 * Real.pi / kappa) / 4) ≤ 1)
    (hrelative : |contractedIdentityCoefficient c t - t| ≤
      theta * (contractedIdentityCoefficient c t + t))
    (z : ℝ × ℝ)
    (hS : 0 < S) (hw0 : 0 ≤ w) (hw4 : w ≤ 4)
    (hcover : kappa * w ≤ Real.pi)
    (hdisjoint : 2 * w < 2 * Real.pi / kappa)
    (hstrength : 2 ≤
      Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
        Real.sin (kappa * w / 2) * S) :
    posteriorConditionalFirstMoment kappa c t z ≤
      balancedBadCoreRadius kappa S ‖z‖ w +
      (posteriorKernelReal c t
          ((Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
            Real.sin (kappa * w / 2) *
            balancedBadCoreRadius kappa S ‖z‖ w / 2) ^ 2) *
          standardGaussianProductNormFirstMoment +
        (2 * Real.pi * ouPosteriorVariance c t)⁻¹ *
          (Real.exp (-(positiveCausticRadiusSq kappa
            (balancedRemoteCausticIndex kappa S ‖z‖) - w) / 2) *
            ∑' n : ℕ, remoteTubeFirstMomentProfile kappa
              (positiveCausticRadiusSq kappa
                (balancedRemoteCausticIndex kappa S ‖z‖)) w n)) /
      (nearBalanceDenominatorLower kappa c t eta z).toReal := by
  let R := balancedBadCoreRadius kappa S ‖z‖ w
  let L := (nearBalanceDenominatorLower kappa c t eta z).toReal
  let G := posteriorKernelReal c t
      ((Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
        Real.sin (kappa * w / 2) * R / 2) ^ 2) *
      standardGaussianProductNormFirstMoment
  let B := stripAllIntegerBadSourceFirstMoment kappa c t w R z
  let U := (2 * Real.pi * ouPosteriorVariance c t)⁻¹ *
      (Real.exp (-(positiveCausticRadiusSq kappa
        (balancedRemoteCausticIndex kappa S ‖z‖) - w) / 2) *
        ∑' n : ℕ, remoteTubeFirstMomentProfile kappa
          (positiveCausticRadiusSq kappa
            (balancedRemoteCausticIndex kappa S ‖z‖)) w n)
  have hsigma : 0 ≤ Real.sin (kappa * w / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos])
  have hlambda : 0 ≤ Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
      Real.sin (kappa * w / 2) :=
    mul_nonneg (Real.sqrt_nonneg _) hsigma
  have hcore := scale_le_balancedBadCoreRadius
    hkappa hS.le (norm_nonneg z) hw0
  have htarget : 2 * ‖z‖ ≤
      Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
        Real.sin (kappa * w / 2) *
          balancedBadCoreRadius kappa S ‖z‖ w := by
    let lambda := Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
      Real.sin (kappa * w / 2)
    have hstrength' : 2 ≤ lambda * S := by simpa [lambda] using hstrength
    have hlambda' : 0 ≤ lambda := by simpa [lambda] using hlambda
    calc
      2 * ‖z‖ ≤ 2 * (1 + ‖z‖) := by linarith
      _ ≤ (lambda * S) * (1 + ‖z‖) := by gcongr
      _ = lambda * (S * (1 + ‖z‖)) := by ring
      _ ≤ lambda * balancedBadCoreRadius kappa S ‖z‖ w :=
        mul_le_mul_of_nonneg_left hcore hlambda'
      _ = _ := by rfl
  have hM := stripPosteriorSourceFirstMoment_le_core_good_bad
    hkappa hc ht.2 hw0 hcover
      (balancedBadCoreRadius_nonneg kappa S ‖z‖ w) z
  have hGood :
      (∫ x in goodPhaseOuterSourceSet kappa
          (Real.sin (kappa * w / 2)) R,
        ‖x‖ * additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation kappa c t x) z
          ∂standardGaussianMeasure) ≤ G := by
    dsimp [G, R]
    exact setIntegral_goodPhaseOuter_weighted_norm_le
      hc hc1 ht.1 ht.2 hsigma
        (balancedBadCoreRadius_nonneg kappa S ‖z‖ w) z htarget
  have hBad : B ≤ U := by
    dsimp [B, U, R]
    exact stripAllIntegerBadSourceFirstMoment_le_factored
      hkappa hc ht.2 hS (norm_nonneg z) hw0 hw4 hdisjoint z
  have hD := posteriorDenominatorReal_pos (κ := kappa) hc ht.2 z
  have hL : 0 < L := by
    dsimp [L]
    exact ENNReal.toReal_pos
      (ne_of_gt (nearBalanceDenominatorLower_pos hkappa hc ht.2 hphase heta z))
      (nearBalanceDenominatorLower_ne_top kappa c t eta z)
  have hLD : L ≤ posteriorDenominatorReal kappa c t z := by
    dsimp [L]
    exact nearBalanceDenominatorLower_toReal_le hkappa ⟨hc, hc1⟩ ht
      hphase htheta0 htheta hrelative heta z
  have hG : 0 ≤ G := by
    dsimp [G]
    exact mul_nonneg (posteriorKernelReal_pos hc ht.2).le
      standardGaussianProductNormFirstMoment_nonneg
  have hU : 0 ≤ U := by
    dsimp [U]
    apply mul_nonneg
    · exact (inv_pos.mpr (by
        have hv := ouPosteriorVariance_pos hc ht.2
        positivity)).le
    · apply mul_nonneg (Real.exp_pos _).le
      exact tsum_nonneg fun n => by
        unfold remoteTubeFirstMomentProfile
        positivity
  have hM' : posteriorSourceFirstMoment kappa c t z ≤
      R * posteriorDenominatorReal kappa c t z + (G + U) := by
    dsimp [R, G, B, U] at *
    linarith
  unfold posteriorConditionalFirstMoment
  change posteriorSourceFirstMoment kappa c t z /
      posteriorDenominatorReal kappa c t z ≤ R + (G + U) / L
  calc
    _ ≤ (R * posteriorDenominatorReal kappa c t z + (G + U)) /
        posteriorDenominatorReal kappa c t z :=
      div_le_div_of_nonneg_right hM' hD.le
    _ = R + (G + U) / posteriorDenominatorReal kappa c t z := by
      rw [add_div, mul_div_cancel_right₀ R (ne_of_gt hD)]
    _ ≤ R + (G + U) / L := by
      exact add_le_add_right
        (div_le_div_of_nonneg_left (add_nonneg hG hU) hL hLD) R
    _ = _ := by rfl

end

end VPSP.RadialTwistNearBalanceQuotient

#print axioms VPSP.RadialTwistNearBalanceQuotient.nearBalancePosteriorConditionalFirstMoment_le_remoteFactored
