import Research.NoiseSelectedRectification.RadialTwistBalancedStripLinearMoment
import Research.NoiseSelectedRectification.RadialTwistNearBalanceParameterSelection

/-!
# CM4 transition component: compact-uniform linear conditional moment

This closes the actual-time near-balance component on a compact preterminal
parameter box.  The source scale is selected before `c,t,z`; both numerator
exponents strictly beat the fresh denominator exponent.
-/

namespace VPSP.RadialTwistNearBalanceLinearMoment

open Set
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedCoercivity
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistPosteriorVelocityGrowth
open VPSP.RadialTwistBalancedRemoteTubeCutoff
open VPSP.RadialTwistBalancedAllIntegerBadTail
open VPSP.RadialTwistBalancedStripParameterSelection
open VPSP.RadialTwistBalancedStripRadialNumerator
open VPSP.RadialTwistBalancedStripLinearMoment
open VPSP.RadialTwistOUOffBalanceConditionalMoment
open VPSP.RadialTwistNearBalanceDenominator
open VPSP.RadialTwistNearBalanceRadialDenominator
open VPSP.RadialTwistNearBalanceQuotient
open VPSP.RadialTwistNearBalanceRadialNumerator
open VPSP.RadialTwistNearBalanceParameterSelection
open VPSP.OUPosteriorBoundaryLayer

noncomputable section

/-- Uniform linear conditional source moment on the compact actual-time
relative-gap regime.  This is a preterminal result (`T < 1`), not an endpoint
claim. -/
theorem exists_nearBalance_linear_posteriorConditionalFirstMoment_bound
    {kappa phaseLower cMin cMax T theta : ℝ}
    (hkappa : 0 < kappa) (hphaseLower : 0 < phaseLower)
    (hcMin : 0 < cMin) (hcMinMax : cMin ≤ cMax)
    (hcMaxOne : cMax ≤ 1) (_hT0 : 0 ≤ T) (hT : T < 1)
    (htheta0 : 0 ≤ theta) (hthetaHalf : theta ≤ 1 / 2)
    (htheta : theta ^ 2 *
      (1 + (4 + 3 * Real.pi / kappa) / 4) ≤ 1) :
    ∃ S A B : ℝ, 0 < S ∧ 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (c t : ℝ) (z : ℝ × ℝ), cMin ≤ c → c ≤ cMax →
        0 ≤ t → t ≤ T →
        phaseLower ≤ contractedIdentityCoefficient c t + t →
        |contractedIdentityCoefficient c t - t| ≤
          theta * (contractedIdentityCoefficient c t + t) →
        posteriorConditionalFirstMoment kappa c t z ≤ A + B * ‖z‖ := by
  let bd := nearBalanceRadialDenominatorExponent phaseLower
  let q := 2 + Real.sqrt (8 * cMax * (bd + 1))
  have hcMax : 0 < cMax := hcMin.trans_le hcMinMax
  have hbd : 0 ≤ bd :=
    (nearBalanceRadialDenominatorExponent_pos hphaseLower).le
  have hq2 : 2 ≤ q := by
    dsimp [q]
    linarith [Real.sqrt_nonneg (8 * cMax * (bd + 1))]
  have hq0 : 0 ≤ q := (by norm_num : (0 : ℝ) ≤ 2).trans hq2
  have hqexp : bd < q ^ 2 / (8 * cMax) := by
    have hsarg : 0 ≤ 8 * cMax * (bd + 1) := by positivity
    have hsquare := Real.sq_sqrt hsarg
    dsimp [q]
    have hsqrt0 := Real.sqrt_nonneg (8 * cMax * (bd + 1))
    apply (lt_div_iff₀ (by positivity : 0 < 8 * cMax)).2
    nlinarith
  obtain ⟨S, hS, hSexp, hSuniform⟩ :=
    exists_transitionSourceScale_uniform hkappa hphaseLower hbd (q := q)
  let bg := q ^ 2 / (8 * cMax)
  let bb := S ^ 2 / 2
  let ag := bg - bd
  let ab := bb - bd
  have hag : 0 < ag := by dsimp [ag, bg]; linarith
  have hab : 0 < ab := by dsimp [ab, bb]; linarith
  obtain ⟨Cg, hCg0, hCg⟩ := exists_polynomialGaussianSlack_upper hag
  obtain ⟨Cb, hCb0, hCb⟩ := exists_balancedQuinticGaussianSlack_upper hab
  let D := nearBalanceRadialDenominatorBase
    kappa phaseLower cMin cMax T
  let Hg := (2 * Real.pi * transitionVarianceFloor cMin T)⁻¹ *
    standardGaussianProductNormFirstMoment
  let Hb := transitionBadRadialCoefficient kappa cMin T S
    (balancedCanonicalTubeWidth kappa)
  let Q := Hg * Cg / D + Hb * Cb / D
  let K := Real.sqrt (4 + Real.pi / kappa + balancedCanonicalTubeWidth kappa)
  let A := K + S + Q
  let B := S
  have hD : 0 < D := by
    simpa [D] using nearBalanceRadialDenominatorBase_pos hkappa hphaseLower
      hcMin hcMax hT
  have hHg : 0 ≤ Hg := by
    dsimp [Hg]
    exact mul_nonneg (inv_nonneg.mpr (by
      positivity [transitionVarianceFloor_pos hcMin hT]))
      standardGaussianProductNormFirstMoment_nonneg
  have hHb : 0 ≤ Hb := by
    dsimp [Hb]
    exact transitionBadRadialCoefficient_nonneg hkappa hcMin hT hS.le
      (balancedCanonicalTubeWidth_pos hkappa).le
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨S, A, B, hS, ?_, hS.le, ?_⟩
  · dsimp [A]
    positivity
  · intro c t z hcMinC hcCMax ht0 htT hphase hrelative
    have hc : 0 < c := hcMin.trans_le hcMinC
    have hc1 : c ≤ 1 := hcCMax.trans hcMaxOne
    have ht1 : t < 1 := htT.trans_lt hT
    have hphasePos : 0 < contractedIdentityCoefficient c t + t :=
      hphaseLower.trans_le hphase
    let r := ‖z‖
    let w := balancedCanonicalTubeWidth kappa
    let R := balancedBadCoreRadius kappa S r w
    let L := (nearBalanceDenominatorLower kappa c t 1 z).toReal
    let Lrad := D * Real.exp (-bd * r ^ 2) * (1 + r ^ 2)⁻¹ ^ 2
    let G := posteriorKernelReal c t
      ((Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
        Real.sin (kappa * w / 2) * R / 2) ^ 2) *
      standardGaussianProductNormFirstMoment
    let U := (2 * Real.pi * ouPosteriorVariance c t)⁻¹ *
      (Real.exp (-(positiveCausticRadiusSq kappa
        (balancedRemoteCausticIndex kappa S r) - w) / 2) *
        ∑' n : ℕ, remoteTubeFirstMomentProfile kappa
          (positiveCausticRadiusSq kappa
            (balancedRemoteCausticIndex kappa S r)) w n)
    have hstrengthQ := hSuniform hc1 ht0 (htT.trans hT.le)
      htheta0 hthetaHalf hphase hrelative
    have hstrength2 : 2 ≤
        Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
          Real.sin (kappa * w / 2) * S := hq2.trans hstrengthQ
    have hquot := nearBalancePosteriorConditionalFirstMoment_le_remoteFactored
      (eta := 1) (theta := theta) (S := S) (w := w)
      hkappa hc hc1 (by norm_num) ⟨ht0, ht1⟩ hphasePos htheta0 htheta
      hrelative z hS (balancedCanonicalTubeWidth_pos hkappa).le
      (balancedCanonicalTubeWidth_le_four kappa)
      (balancedCanonicalTubeWidth_cover hkappa)
      (balancedCanonicalTubeWidth_disjoint hkappa) hstrength2
    have hLrad := nearBalanceRadialDenominatorLower_le hkappa hphaseLower
      hcMin hcMinC hcCMax ht0 htT hT hphase z
    have hL : 0 < L := by
      dsimp [L]
      exact ENNReal.toReal_pos
        (ne_of_gt (nearBalanceDenominatorLower_pos hkappa hc ht1
          hphasePos (by norm_num) z))
        (nearBalanceDenominatorLower_ne_top kappa c t 1 z)
    have hLradPos : 0 < Lrad := by
      dsimp [Lrad, D, bd, r]
      positivity [nearBalanceRadialDenominatorBase_pos hkappa hphaseLower
        hcMin hcMax hT]
    have hGood := transitionGoodNumerator_le_radial hkappa hcMin hcMinC
      hcCMax ht0 htT hT z w (balancedCanonicalTubeWidth_pos hkappa).le
      (balancedCanonicalTubeWidth_cover hkappa) hS.le hq0 hstrengthQ
    have hBad := transitionBadFactoredNumerator_le_radial hkappa hcMin
      hcMinC htT hT z hS.le (balancedCanonicalTubeWidth_pos hkappa).le
      (balancedCanonicalTubeWidth_le_four kappa)
    have hU0 : 0 ≤ U := by
      dsimp [U]
      apply mul_nonneg
      · exact inv_nonneg.mpr (by positivity [ouPosteriorVariance_pos hc ht1])
      · apply mul_nonneg (Real.exp_pos _).le
        exact tsum_nonneg fun n => by
          unfold remoteTubeFirstMomentProfile
          positivity
    have hGU : G + U ≤
        Hg * Real.exp (-bg * r ^ 2) +
          Hb * (1 + r) * Real.exp (-bb * r ^ 2) := by
      exact add_le_add
        (by simpa [G, Hg, bg, r, R, w] using hGood)
        (by simpa [U, Hb, bb, r, w] using hBad)
    have hratioRadial := balancedRadialGaussianRatio_le
      hD hHg hHb (norm_nonneg z) (by rfl : ag = bg - bd)
      (by rfl : ab = bb - bd) (hCg r (norm_nonneg z))
      (hCb r (norm_nonneg z))
    have hratio : (G + U) / L ≤ Q := by
      calc
        (G + U) / L ≤ (G + U) / Lrad :=
          div_le_div_of_nonneg_left
            (add_nonneg
              (mul_nonneg (posteriorKernelReal_pos hc ht1).le
                standardGaussianProductNormFirstMoment_nonneg) hU0)
            hLradPos (by simpa [L, Lrad, D, bd, r] using hLrad)
        _ ≤ (Hg * Real.exp (-bg * r ^ 2) +
              Hb * (1 + r) * Real.exp (-bb * r ^ 2)) / Lrad :=
          div_le_div_of_nonneg_right hGU hLradPos.le
        _ ≤ Q := by simpa [Lrad, Q, r] using hratioRadial
    have hcore : R ≤ K + S * (1 + r) := by
      have hbase : 0 ≤ 4 + Real.pi / kappa + w := by
        dsimp [w]
        positivity [balancedCanonicalTubeWidth_pos hkappa]
      have hsqR : R ^ 2 = 4 + S ^ 2 * (1 + r) ^ 2 +
          Real.pi / kappa + w := by
        dsimp [R, balancedBadCoreRadius]
        rw [Real.sq_sqrt]
        · rfl
        · exact (balancedBadCoreRadiusSq_pos hkappa
            (by dsimp [w]; exact (balancedCanonicalTubeWidth_pos hkappa).le)).le
      have hR0 : 0 ≤ R := balancedBadCoreRadius_nonneg _ _ _ _
      have hKS0 : 0 ≤ K + S * (1 + r) := by positivity
      apply (sq_le_sq₀ hR0 hKS0).mp
      dsimp [K]
      rw [hsqR]
      change 4 + S ^ 2 * (1 + r) ^ 2 + Real.pi / kappa + w ≤
        (Real.sqrt (4 + Real.pi / kappa + w) + S * (1 + r)) ^ 2
      have hsqbase := Real.sq_sqrt hbase
      have hcross : 0 ≤
          Real.sqrt (4 + Real.pi / kappa + w) * (S * (1 + r)) :=
        mul_nonneg (Real.sqrt_nonneg _)
          (mul_nonneg hS.le (by positivity : 0 ≤ 1 + r))
      calc
        4 + S ^ 2 * (1 + r) ^ 2 + Real.pi / kappa + w =
            (4 + Real.pi / kappa + w) + (S * (1 + r)) ^ 2 := by ring
        _ = Real.sqrt (4 + Real.pi / kappa + w) ^ 2 +
            (S * (1 + r)) ^ 2 := by rw [hsqbase]
        _ ≤ (Real.sqrt (4 + Real.pi / kappa + w) +
            S * (1 + r)) ^ 2 := by nlinarith only [hcross]
    calc
      posteriorConditionalFirstMoment kappa c t z ≤ R + (G + U) / L := by
        simpa [R, G, U, L, r, w] using hquot
      _ ≤ R + Q := by simpa [add_comm] using add_le_add_left hratio R
      _ ≤ (K + S) + Q + S * r := by
        calc
          R + Q ≤ (K + S * (1 + r)) + Q := by
            simpa [add_comm] using add_le_add_right hcore Q
          _ = (K + S) + Q + S * r := by ring
      _ = A + B * ‖z‖ := by rfl

end

end VPSP.RadialTwistNearBalanceLinearMoment

#print axioms VPSP.RadialTwistNearBalanceLinearMoment.exists_nearBalance_linear_posteriorConditionalFirstMoment_bound
