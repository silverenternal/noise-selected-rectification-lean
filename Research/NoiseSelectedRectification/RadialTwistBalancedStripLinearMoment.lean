import Research.NoiseSelectedRectification.RadialTwistBalancedStripRadialNumerator

/-!
# CM3: uniform linear conditional moment on the balance strip

The genuine posterior quotient is closed here.  A single source scale is
chosen before time and observation; both good-phase and remote-caustic
Gaussian exponents strictly beat the fresh-preimage denominator exponent.
The remaining quartic/quintic factors are bounded by elementary
polynomial-times-Gaussian compactness.
-/

namespace VPSP.RadialTwistBalancedStripLinearMoment

open Set Filter Topology Asymptotics Real
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedCoercivity
open VPSP.RadialTwistOUContractedBalanceTime
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistPosteriorVelocityGrowth
open VPSP.RadialTwistBalancedRemoteTubeCutoff
open VPSP.RadialTwistBalancedAllIntegerBadTail
open VPSP.RadialTwistBalancedStripDenominator
open VPSP.RadialTwistBalancedStripQuotient
open VPSP.RadialTwistBalancedStripParameterSelection
open VPSP.RadialTwistBalancedStripRadialDenominator
open VPSP.RadialTwistBalancedStripRadialNumerator
open VPSP.RadialTwistOUOffBalanceConditionalMoment
open VPSP.OUPosteriorBoundaryLayer

noncomputable section

def balancedQuinticGaussianSlack (a r : ℝ) : ℝ :=
  (1 + r) * (1 + r ^ 2) ^ 2 * Real.exp (-a * r ^ 2)

private theorem tendsto_pow_mul_exp_neg_sq_atTop_zero
    {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Tendsto (fun r : ℝ => r ^ n * Real.exp (-a * r ^ 2)) atTop (𝓝 0) := by
  have href : Tendsto (fun r : ℝ => Real.exp (-(1 / 2) * r)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-(1 / 2) : ℝ) < 0))
  have hrpow :=
    (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg ha (n : ℝ)).tendsto_zero_of_tendsto href
  apply hrpow.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  exact congrArg (fun q : ℝ => q * Real.exp (-a * r ^ 2))
    (Real.rpow_natCast r n)

theorem balancedQuinticGaussianSlack_tendsto_zero
    {a : ℝ} (ha : 0 < a) :
    Tendsto (balancedQuinticGaussianSlack a) atTop (𝓝 0) := by
  have h0 := tendsto_pow_mul_exp_neg_sq_atTop_zero ha 0
  have h1 := tendsto_pow_mul_exp_neg_sq_atTop_zero ha 1
  have h2 := tendsto_pow_mul_exp_neg_sq_atTop_zero ha 2
  have h3 := tendsto_pow_mul_exp_neg_sq_atTop_zero ha 3
  have h4 := tendsto_pow_mul_exp_neg_sq_atTop_zero ha 4
  have h5 := tendsto_pow_mul_exp_neg_sq_atTop_zero ha 5
  have hsum := ((((h0.add h1).add (h2.const_mul 2)).add
    (h3.const_mul 2)).add h4).add h5
  have hsum0 : Tendsto
      (fun r : ℝ =>
        r ^ 0 * Real.exp (-a * r ^ 2) +
        r ^ 1 * Real.exp (-a * r ^ 2) +
        2 * (r ^ 2 * Real.exp (-a * r ^ 2)) +
        2 * (r ^ 3 * Real.exp (-a * r ^ 2)) +
        r ^ 4 * Real.exp (-a * r ^ 2) +
        r ^ 5 * Real.exp (-a * r ^ 2)) atTop (𝓝 0) := by
    simpa using hsum
  apply hsum0.congr'
  filter_upwards with r
  unfold balancedQuinticGaussianSlack
  ring

theorem exists_balancedQuinticGaussianSlack_upper
    {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
      balancedQuinticGaussianSlack a r ≤ C := by
  have htailEventually : ∀ᶠ r in atTop, balancedQuinticGaussianSlack a r < 1 :=
    (balancedQuinticGaussianSlack_tendsto_zero ha).eventually
      (Iio_mem_nhds (by norm_num))
  obtain ⟨R, hR⟩ := eventually_atTop.1 htailEventually
  let R0 := max 0 R
  have hcompact : IsCompact (Set.Icc (0 : ℝ) R0) := isCompact_Icc
  have hcontinuous : Continuous (balancedQuinticGaussianSlack a) := by
    unfold balancedQuinticGaussianSlack
    fun_prop
  obtain ⟨C0, hC0⟩ := bddAbove_def.mp
    (hcompact.bddAbove_image hcontinuous.continuousOn)
  refine ⟨max 1 C0, by positivity, ?_⟩
  intro r hr
  by_cases hrR : r ≤ R0
  · have himage : balancedQuinticGaussianSlack a r ∈
        balancedQuinticGaussianSlack a '' Set.Icc (0 : ℝ) R0 :=
      ⟨r, ⟨hr, hrR⟩, rfl⟩
    exact (hC0 _ himage).trans (le_max_right _ _)
  · have hRR0 : R ≤ R0 := le_max_right _ _
    have htail : balancedQuinticGaussianSlack a r < 1 :=
      hR r (hRR0.trans (le_of_not_ge hrR))
    exact htail.le.trans (le_max_left _ _)

/-- Scalar comparison for the sum of the good and bad radial numerator
profiles against the balance-strip denominator profile. -/
theorem balancedRadialGaussianRatio_le
    {D Hg Hb bg bb bd ag ab Cg Cb r : ℝ}
    (hD : 0 < D) (hHg : 0 ≤ Hg) (hHb : 0 ≤ Hb) (hr : 0 ≤ r)
    (hag : ag = bg - bd) (hab : ab = bb - bd)
    (hCg : polynomialGaussianSlack ag r ≤ Cg)
    (hCb : balancedQuinticGaussianSlack ab r ≤ Cb) :
    (Hg * Real.exp (-bg * r ^ 2) +
        Hb * (1 + r) * Real.exp (-bb * r ^ 2)) /
      (D * Real.exp (-bd * r ^ 2) * (1 + r ^ 2)⁻¹ ^ 2) ≤
      Hg * Cg / D + Hb * Cb / D := by
  have hone : 0 < 1 + r ^ 2 := by positivity
  have hdenexp : 0 < Real.exp (-bd * r ^ 2) := Real.exp_pos _
  have hden : 0 < D * Real.exp (-bd * r ^ 2) * (1 + r ^ 2)⁻¹ ^ 2 := by
    positivity
  have hgoodExp : Real.exp (-bg * r ^ 2) =
      Real.exp (-ag * r ^ 2) * Real.exp (-bd * r ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    rw [hag]
    ring
  have hbadExp : Real.exp (-bb * r ^ 2) =
      Real.exp (-ab * r ^ 2) * Real.exp (-bd * r ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    rw [hab]
    ring
  have hgoodEq :
      Hg * Real.exp (-bg * r ^ 2) /
          (D * Real.exp (-bd * r ^ 2) * (1 + r ^ 2)⁻¹ ^ 2) =
        (Hg / D) * polynomialGaussianSlack ag r := by
    rw [hgoodExp]
    unfold polynomialGaussianSlack
    have hpoly : (1 + r ^ 2) ^ 2 = 1 + 2 * r ^ 2 + r ^ 4 := by ring
    rw [← hpoly]
    field_simp
  have hbadEq :
      Hb * (1 + r) * Real.exp (-bb * r ^ 2) /
          (D * Real.exp (-bd * r ^ 2) * (1 + r ^ 2)⁻¹ ^ 2) =
        (Hb / D) * balancedQuinticGaussianSlack ab r := by
    rw [hbadExp]
    unfold balancedQuinticGaussianSlack
    field_simp
  have hgood : Hg * Real.exp (-bg * r ^ 2) /
        (D * Real.exp (-bd * r ^ 2) * (1 + r ^ 2)⁻¹ ^ 2) ≤
      Hg * Cg / D := by
    rw [hgoodEq]
    have hfac : 0 ≤ Hg / D := by positivity
    calc
      _ ≤ (Hg / D) * Cg := mul_le_mul_of_nonneg_left hCg hfac
      _ = _ := by ring
  have hbad : Hb * (1 + r) * Real.exp (-bb * r ^ 2) /
        (D * Real.exp (-bd * r ^ 2) * (1 + r ^ 2)⁻¹ ^ 2) ≤
      Hb * Cb / D := by
    rw [hbadEq]
    have hfac : 0 ≤ Hb / D := by positivity
    calc
      _ ≤ (Hb / D) * Cb := mul_le_mul_of_nonneg_left hCb hfac
      _ = _ := by ring
  rw [add_div]
  exact add_le_add hgood hbad

/-- **CM3 (balance-strip form).**  For fixed physical `kappa,c,eta`, one
source scale and two finite constants control the genuine posterior
conditional source moment linearly throughout the target-dependent balance
strip.  `S` is chosen before `t,z`; no conclusion-shaped quotient bound is
assumed. -/
theorem exists_balancedStrip_linear_posteriorConditionalFirstMoment_bound
    {kappa c eta : ℝ} (hkappa : 0 < kappa) (hc0 : 0 < c)
    (hc1 : c < 1) (heta : 0 < eta) :
    ∃ S A B : ℝ, 0 < S ∧ 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (t : ℝ) (z : ℝ × ℝ), t ∈ Set.Ico (0 : ℝ) 1 →
        |t - contractedBalanceTime c| ≤
          balancedStripTimeRadius kappa c eta z →
        posteriorConditionalFirstMoment kappa c t z ≤ A + B * ‖z‖ := by
  let bd := balancedStripDenominatorExponent c
  let q := 2 + Real.sqrt (8 * c * (bd + 1))
  have hbd : 0 ≤ bd := (balancedStripDenominatorExponent_pos hc0.le hc1).le
  have hq2 : 2 ≤ q := by
    dsimp [q]
    linarith [Real.sqrt_nonneg (8 * c * (bd + 1))]
  have hq0 : 0 ≤ q := (by norm_num : (0 : ℝ) ≤ 2).trans hq2
  have hqexp : bd < q ^ 2 / (8 * c) := by
    have hsarg : 0 ≤ 8 * c * (bd + 1) := by positivity
    have hsquare := Real.sq_sqrt hsarg
    dsimp [q]
    have hsqrt0 := Real.sqrt_nonneg (8 * c * (bd + 1))
    have hcden : 0 < 8 * c := by positivity
    apply (lt_div_iff₀ hcden).2
    nlinarith
  obtain ⟨S, hS, hSexp, hSuniform⟩ :=
    exists_balancedStripSourceScale_uniform hkappa hc0 hc1 hbd (q := q)
  let bg := q ^ 2 / (8 * c)
  let bb := S ^ 2 / 2
  let ag := bg - bd
  let ab := bb - bd
  have hag : 0 < ag := by dsimp [ag, bg]; linarith
  have hab : 0 < ab := by dsimp [ab, bb]; linarith
  obtain ⟨Cg, hCg0, hCg⟩ := exists_polynomialGaussianSlack_upper hag
  obtain ⟨Cb, hCb0, hCb⟩ := exists_balancedQuinticGaussianSlack_upper hab
  let D := balancedStripRadialDenominatorBase kappa c eta
  let Hg := (2 * Real.pi * balancedStripVarianceFloor c)⁻¹ *
    standardGaussianProductNormFirstMoment
  let Hb := balancedStripBadRadialCoefficient kappa c S
    (balancedCanonicalTubeWidth kappa)
  let Q := Hg * Cg / D + Hb * Cb / D
  let K := Real.sqrt (4 + Real.pi / kappa + balancedCanonicalTubeWidth kappa)
  let A := K + S + Q
  let B := S
  have hD : 0 < D := by
    simpa [D] using balancedStripRadialDenominatorBase_pos hkappa hc0 hc1 heta
  have hHg : 0 ≤ Hg := by
    dsimp [Hg]
    exact mul_nonneg
      (inv_nonneg.mpr (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
        (balancedStripVarianceFloor_pos hc0 hc1).le))
      standardGaussianProductNormFirstMoment_nonneg
  have hHb : 0 ≤ Hb := by
    dsimp [Hb]
    exact balancedStripBadRadialCoefficient_nonneg hkappa hc0 hc1 hS.le
      (balancedCanonicalTubeWidth_pos hkappa).le
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨S, A, B, hS, ?_, hS.le, ?_⟩
  · dsimp [A]
    positivity
  · intro t z ht htime
    let r := ‖z‖
    let w := balancedCanonicalTubeWidth kappa
    let R := balancedBadCoreRadius kappa S r w
    let L := (balancedStripUniformDenominatorLower kappa c eta z).toReal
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
    have hstrengthQ := hSuniform eta t z heta ht htime
    have hstrength2 : 2 ≤
        Real.sqrt (2 * contractedIdentityCoefficient c t * t) *
          Real.sin (kappa * w / 2) * S := by
      exact hq2.trans hstrengthQ
    have hquot := stripPosteriorConditionalFirstMoment_le_remoteFactored
      hkappa hc0 hc1 heta ht z htime hS
      (balancedCanonicalTubeWidth_pos hkappa).le
      (balancedCanonicalTubeWidth_le_four kappa)
      (balancedCanonicalTubeWidth_cover hkappa)
      (balancedCanonicalTubeWidth_disjoint hkappa) hstrength2
    have hLrad := balancedStripRadialDenominatorLower_le
      hkappa hc0 hc1 heta z
    have hL : 0 < L := by
      dsimp [L]
      exact balancedStripUniformDenominatorLower_toReal_pos
        hkappa hc0 hc1 heta z
    have hLradPos : 0 < Lrad := by
      dsimp [Lrad, D, bd, r]
      positivity [balancedStripRadialDenominatorBase_pos hkappa hc0 hc1 heta]
    have hGood := stripGoodNumerator_le_radial
      hkappa hc0 hc1 heta ht z htime hS.le hq0 hstrengthQ
    have hBad := stripBadFactoredNumerator_le_radial
      hkappa hc0 hc1 heta ht z htime hS.le
      (balancedCanonicalTubeWidth_pos hkappa).le
      (balancedCanonicalTubeWidth_le_four kappa)
    have hU0 : 0 ≤ U := by
      dsimp [U]
      apply mul_nonneg
      · exact inv_nonneg.mpr (mul_nonneg
          (mul_nonneg (by norm_num) Real.pi_pos.le)
          (ouPosteriorVariance_pos hc0 ht.2).le)
      apply mul_nonneg (Real.exp_pos _).le
      exact tsum_nonneg fun n => by
        unfold remoteTubeFirstMomentProfile
        positivity
    have hGU : G + U ≤
        Hg * Real.exp (-bg * r ^ 2) +
          Hb * (1 + r) * Real.exp (-bb * r ^ 2) := by
      exact add_le_add (by simpa [G, Hg, bg, r, R, w] using hGood)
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
              (mul_nonneg (posteriorKernelReal_pos hc0 ht.2).le
                standardGaussianProductNormFirstMoment_nonneg)
              hU0)
            hLradPos (by simpa [L, Lrad, D, bd, r] using hLrad)
        _ ≤ (Hg * Real.exp (-bg * r ^ 2) +
              Hb * (1 + r) * Real.exp (-bb * r ^ 2)) / Lrad :=
          div_le_div_of_nonneg_right hGU hLradPos.le
        _ ≤ Q := by
          simpa [Lrad, Q, r] using hratioRadial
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
      nlinarith [mul_nonneg (Real.sqrt_nonneg (4 + Real.pi / kappa + w))
        (mul_nonneg hS.le (by positivity : 0 ≤ 1 + r))]
    calc
      posteriorConditionalFirstMoment kappa c t z ≤ R + (G + U) / L := by
        simpa [R, G, U, L, r, w] using hquot
      _ ≤ R + Q := by simpa [add_comm] using add_le_add_left hratio R
      _ ≤ (K + S) + Q + S * r := by nlinarith
      _ = A + B * ‖z‖ := by rfl

end

end VPSP.RadialTwistBalancedStripLinearMoment

#print axioms VPSP.RadialTwistBalancedStripLinearMoment.exists_balancedStrip_linear_posteriorConditionalFirstMoment_bound
