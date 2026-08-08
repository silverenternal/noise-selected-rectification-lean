import Research.NoiseSelectedRectification.RadialTwistNearBalanceRadialNumerator

/-!
# Uniform parameter selection for the actual-time transition regime

A relative phase gap bounded by one half of the phase sum forces a fixed
positive amount of mixed phase energy.  This supplies the target-independent
good-phase coefficient needed to choose the remote source scale before time
and observation.
-/

namespace VPSP.RadialTwistNearBalanceParameterSelection

open Set
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedCoercivity
open VPSP.RadialTwistBalancedStripParameterSelection

noncomputable section

def transitionPhaseCoefficientLower (kappa phaseLower : ℝ) : ℝ :=
  (phaseLower / 2) *
    Real.sin (kappa * balancedCanonicalTubeWidth kappa / 2)

theorem transitionPhaseCoefficientLower_pos
    {kappa phaseLower : ℝ} (hkappa : 0 < kappa)
    (hphaseLower : 0 < phaseLower) :
    0 < transitionPhaseCoefficientLower kappa phaseLower := by
  unfold transitionPhaseCoefficientLower
  exact mul_pos (by positivity) (sin_canonicalTubeWidth_pos hkappa)

/-- Relative gap at most one half of the phase sum gives a uniform lower
bound for the mixed good-phase coefficient. -/
theorem transitionPhaseCoefficientLower_le
    {kappa c t phaseLower theta : ℝ}
    (hkappa : 0 < kappa) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hphaseLower : 0 < phaseLower)
    (hphase : phaseLower ≤ contractedIdentityCoefficient c t + t)
    (_htheta0 : 0 ≤ theta) (hthetaHalf : theta ≤ 1 / 2)
    (hrelative : |contractedIdentityCoefficient c t - t| ≤
      theta * (contractedIdentityCoefficient c t + t)) :
    transitionPhaseCoefficientLower kappa phaseLower ≤
      Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
        Real.sin (kappa * balancedCanonicalTubeWidth kappa / 2) := by
  let a := contractedIdentityCoefficient c t
  let p := a + t
  let g := |a - t|
  have ha : 0 ≤ a := by
    dsimp [a]
    exact contractedIdentityCoefficient_nonneg hc1 ht0 ht1
  have hp : 0 < p := by dsimp [p, a]; exact hphaseLower.trans_le hphase
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have hrelHalf : g ≤ p / 2 := by
    calc
      g ≤ theta * p := by simpa [g, p, a] using hrelative
      _ ≤ (1 / 2) * p := mul_le_mul_of_nonneg_right hthetaHalf hp.le
      _ = p / 2 := by ring
  have hgSq : g ^ 2 ≤ p ^ 2 / 4 := by
    have hsquare := (sq_le_sq₀ hg (by positivity : 0 ≤ p / 2)).2 hrelHalf
    nlinarith
  have hpSq : phaseLower ^ 2 ≤ p ^ 2 :=
    (sq_le_sq₀ hphaseLower.le hp.le).2 (by simpa [p, a] using hphase)
  have hgapSq : g ^ 2 = (a - t) ^ 2 := by
    dsimp [g]
    rw [sq_abs]
  have hmixed : (phaseLower / 2) ^ 2 ≤ 2 * a * t := by
    rw [hgapSq] at hgSq
    dsimp [p] at hpSq hgSq
    nlinarith
  have hroot : phaseLower / 2 ≤ Real.sqrt (2 * a * t) := by
    apply Real.le_sqrt_of_sq_le
    linarith
  have hsin : 0 ≤
      Real.sin (kappa * balancedCanonicalTubeWidth kappa / 2) :=
    (sin_canonicalTubeWidth_pos hkappa).le
  unfold transitionPhaseCoefficientLower
  dsimp [a] at hroot
  exact mul_le_mul_of_nonneg_right hroot hsin

/-- Select one source scale before time and observation.  It simultaneously
provides any requested good-phase strength and strict remote-tail exponent
slack over the transition denominator. -/
theorem exists_transitionSourceScale_uniform
    {kappa phaseLower b q : ℝ} (hkappa : 0 < kappa)
    (hphaseLower : 0 < phaseLower) (hb : 0 ≤ b) :
    ∃ S : ℝ, 0 < S ∧ b < S ^ 2 / 2 ∧
      ∀ {c t theta : ℝ}, c ≤ 1 → 0 ≤ t → t ≤ 1 →
        0 ≤ theta → theta ≤ 1 / 2 →
        phaseLower ≤ contractedIdentityCoefficient c t + t →
        |contractedIdentityCoefficient c t - t| ≤
          theta * (contractedIdentityCoefficient c t + t) →
        q ≤ Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
          Real.sin (kappa * balancedCanonicalTubeWidth kappa / 2) * S := by
  let lambda0 := transitionPhaseCoefficientLower kappa phaseLower
  let S := max (q / lambda0) (2 * b + 2)
  have hlambda0 : 0 < lambda0 := by
    dsimp [lambda0]
    exact transitionPhaseCoefficientLower_pos hkappa hphaseLower
  have hSfirst : q / lambda0 ≤ S := le_max_left _ _
  have hSsecond : 2 * b + 2 ≤ S := le_max_right _ _
  have hS : 0 < S := by nlinarith
  refine ⟨S, hS, ?_, ?_⟩
  · nlinarith [sq_nonneg S]
  · intro c t theta hc1 ht0 ht1 htheta0 hthetaHalf hphase hrelative
    have hlambda := transitionPhaseCoefficientLower_le hkappa hc1 ht0 ht1
      hphaseLower hphase htheta0 hthetaHalf hrelative
    calc
      q = lambda0 * (q / lambda0) := by field_simp [ne_of_gt hlambda0]
      _ ≤ lambda0 * S := mul_le_mul_of_nonneg_left hSfirst hlambda0.le
      _ ≤ (Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
          Real.sin (kappa * balancedCanonicalTubeWidth kappa / 2)) * S :=
        mul_le_mul_of_nonneg_right hlambda hS.le

end

end VPSP.RadialTwistNearBalanceParameterSelection

#print axioms VPSP.RadialTwistNearBalanceParameterSelection.transitionPhaseCoefficientLower_le
#print axioms VPSP.RadialTwistNearBalanceParameterSelection.exists_transitionSourceScale_uniform
