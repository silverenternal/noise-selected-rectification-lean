import Research.NoiseSelectedRectification.RadialTwistBalancedStripLinearMoment

/-!
# CM4 fixed-gap cover obstruction

CM2 uses a target-independent positive coercivity gap.  The present CM3
denominator uses an exact-balance source box whose admissible time radius
shrinks with the observation.  This file proves that these two regions do not
by themselves cover any fixed neighbourhood of the balance time uniformly in
the observation.  A transition regime or a stronger strip denominator is
therefore mathematically necessary before global restart patching.
-/

namespace VPSP.RadialTwistCM4CoverObstruction

open Set
open VPSP.GaussianRadialTwist
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedCoercivity
open VPSP.RadialTwistOUContractedBalanceTime
open VPSP.RadialTwistBalancedLocalDenominator
open VPSP.RadialTwistBalancedStripDenominator

noncomputable section

/-- The target-dependent CM3 time radius has zero infimum over observations.
The witness is explicit and uses growth of the genuine phase-selected
preimage budget, not an abstract unboundedness assumption. -/
theorem exists_target_with_balancedStripTimeRadius_lt
    {kappa c eta epsilon : ℝ} (hkappa : 0 < kappa) (hc0 : 0 < c)
    (hc1 : c < 1) (heta : 0 < eta) (hepsilon : 0 < epsilon) :
    ∃ z : ℝ × ℝ,
      balancedStripTimeRadius kappa c eta z < epsilon := by
  let tstar := contractedBalanceTime c
  let M := eta * tstar / epsilon
  let z : ℝ × ℝ := (M, 0)
  let B := balancedPreimageRadiusBudget kappa c z
  have htstar : 0 < tstar := by
    simpa [tstar] using contractedBalanceTime_pos hc0.le hc1
  have hM : 0 < M := by dsimp [M]; positivity
  have hB : 0 < B := by
    dsimp [B]
    exact balancedPreimageRadiusBudget_pos hkappa hc0.le hc1 z
  have hterm : (M / (2 * tstar)) ^ 2 ≤ B := by
    dsimp only [B]
    unfold balancedPreimageRadiusBudget
    rw [show radiusSquared z = M ^ 2 by
      dsimp only [z]
      simp [radiusSquared]]
    change (M / (2 * tstar)) ^ 2 ≤
      4 + M ^ 2 / (4 * tstar ^ 2) + 3 * Real.pi / kappa
    have hpi : 0 ≤ 3 * Real.pi / kappa := by positivity
    have heq : (M / (2 * tstar)) ^ 2 = M ^ 2 / (4 * tstar ^ 2) := by
      field_simp [ne_of_gt htstar]
      ring
    rw [heq]
    nlinarith
  have hsqrt : M / (2 * tstar) ≤ Real.sqrt B := by
    have hleft : 0 ≤ M / (2 * tstar) := by positivity
    have hright : 0 ≤ Real.sqrt B := Real.sqrt_nonneg _
    apply (sq_le_sq₀ hleft hright).mp
    rwa [Real.sq_sqrt hB.le]
  have hsqrtExplicit : eta / (2 * epsilon) ≤ Real.sqrt B := by
    calc
      eta / (2 * epsilon) = M / (2 * tstar) := by
        dsimp [M]
        field_simp [ne_of_gt htstar, ne_of_gt hepsilon]
      _ ≤ Real.sqrt B := hsqrt
  refine ⟨z, ?_⟩
  have hmin : balancedStripTimeRadius kappa c eta z ≤
      eta / (6 * (1 + Real.sqrt B)) := by
    unfold balancedStripTimeRadius
    exact min_le_right _ _
  have hden : 0 < 6 * (1 + Real.sqrt B) := by positivity
  have hquot : eta / (6 * (1 + Real.sqrt B)) < epsilon := by
    rw [div_lt_iff₀ hden]
    have heps0 := hepsilon.le
    have hmul := mul_le_mul_of_nonneg_left hsqrtExplicit (by positivity : 0 ≤ 6 * epsilon)
    field_simp [ne_of_gt hepsilon] at hmul
    nlinarith
  exact hmin.trans_lt (by simpa [B] using hquot)

/-- **Precise CM4 obstruction.**  For every fixed positive CM2 gap `delta`
there is a physical time and observation that lie strictly inside that gap
but strictly outside the current CM3 strip.  Hence the direct union of the two
proved theorem domains is not a uniform cover of `[0,T]`. -/
theorem exists_uncovered_transition_point
    {kappa c eta delta : ℝ} (hkappa : 0 < kappa) (hc0 : 0 < c)
    (hc1 : c < 1) (heta : 0 < eta) (hdelta : 0 < delta) :
    ∃ (t : ℝ) (z : ℝ × ℝ),
      t ∈ Set.Ico (0 : ℝ) 1 ∧
      0 < |contractedIdentityCoefficient c t - t| ∧
      |contractedIdentityCoefficient c t - t| < delta ∧
      balancedStripTimeRadius kappa c eta z <
        |t - contractedBalanceTime c| := by
  let tstar := contractedBalanceTime c
  let slope := 1 + ouRetainedScale c
  let d := min (tstar / 4)
    (min ((1 - tstar) / 4) (delta / (2 * slope)))
  have htstar : 0 < tstar := by
    simpa [tstar] using contractedBalanceTime_pos hc0.le hc1
  have htstar1 : tstar < 1 := by
    simpa [tstar] using contractedBalanceTime_lt_one hc0.le hc1
  have hslope : 0 < slope := by
    dsimp [slope]
    unfold ouRetainedScale
    positivity
  have hd : 0 < d := by
    dsimp [d]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hdLeft : d ≤ tstar / 4 := min_le_left _ _
  have hdRight : d ≤ (1 - tstar) / 4 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hdGap : d ≤ delta / (2 * slope) :=
    (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨z, hz⟩ := exists_target_with_balancedStripTimeRadius_lt
    hkappa hc0 hc1 heta hd
  let t := tstar + d
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t < 1 := by dsimp [t]; linarith
  have htime : |t - tstar| = d := by
    dsimp [t]
    rw [show tstar + d - tstar = d by ring, abs_of_pos hd]
  have hgapEq : |contractedIdentityCoefficient c t - t| = slope * d := by
    rw [abs_coefficient_sub_time_eq_balanceSlope_mul hc0.le hc1]
    rw [htime]
  have hgapPos : 0 < |contractedIdentityCoefficient c t - t| := by
    rw [hgapEq]
    positivity
  have hgapLt : |contractedIdentityCoefficient c t - t| < delta := by
    rw [hgapEq]
    have hhalf : slope * d ≤ delta / 2 := by
      calc
        slope * d ≤ slope * (delta / (2 * slope)) :=
          mul_le_mul_of_nonneg_left hdGap hslope.le
        _ = delta / 2 := by field_simp [ne_of_gt hslope]
    linarith
  refine ⟨t, z, ⟨ht0, ht1⟩, hgapPos, hgapLt, ?_⟩
  rw [htime]
  exact hz

end

end VPSP.RadialTwistCM4CoverObstruction

#print axioms VPSP.RadialTwistCM4CoverObstruction.exists_uncovered_transition_point
