import Research.NoiseSelectedRectification.RadialTwistOUContractedLocalDenominator
import Research.NoiseSelectedRectification.RadialTwistPosteriorVelocityGrowth
import Research.NoiseSelectedRectification.PosteriorWeightedSeparationGate

/-!
# Off-balance inner/tail quotient for the actual conditional source moment

This file uses the genuine source first-moment integral and the genuine
posterior denominator.  If the contracted coercivity gap is at least `delta`,
then sources outside a radius `R >= 4‖z‖/delta` have a uniform likelihood
penalty.  Inside that radius, the first-moment integrand is at most `R` times
the denominator integrand.  The resulting quotient estimate is therefore an
actual inner/tail decomposition, not a proxy metric.

The final scalar tail-to-local-mass comparison on a compact parameter box is
kept visible.  In particular, this file does not turn the target-dependent
denominator lower bound into a fictitious global floor.
-/

namespace VPSP.RadialTwistOUOffBalanceConditionalMoment

open Set MeasureTheory Filter Topology Asymptotics Real
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.PlanarEnergyNormBridge
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedCoercivity
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistPosteriorVelocityGrowth
open VPSP.PosteriorWeightedSeparationGate
open VPSP.PosteriorSeparationGate
open VPSP.TranslatedDilatedGaussianMass
open VPSP.OUPosteriorBoundaryLayer
open VPSP.RadialTwistOUContractedLocalDenominator

noncomputable section

/-- Polynomial-times-Gaussian profile left after comparing the explicit
target-dependent denominator with the separated likelihood tail. -/
def polynomialGaussianSlack (a r : ℝ) : ℝ :=
  (1 + 2 * r ^ 2 + r ^ 4) * Real.exp (-a * r ^ 2)

private theorem tendsto_pow_mul_exp_neg_sq_atTop_zero
    {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Tendsto (fun r : ℝ => r ^ n * Real.exp (-a * r ^ 2)) atTop (𝓝 0) := by
  have href : Tendsto (fun r : ℝ => Real.exp (-(1 / 2) * r)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-(1 / 2) : ℝ) < 0))
  have hrpow := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg ha (n : ℝ)).tendsto_zero_of_tendsto href
  apply hrpow.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  exact congrArg (fun q : ℝ => q * Real.exp (-a * r ^ 2))
    (Real.rpow_natCast r n)

theorem polynomialGaussianSlack_tendsto_zero
    {a : ℝ} (ha : 0 < a) :
    Tendsto (polynomialGaussianSlack a) atTop (𝓝 0) := by
  have h0 := tendsto_pow_mul_exp_neg_sq_atTop_zero ha 0
  have h2 := tendsto_pow_mul_exp_neg_sq_atTop_zero ha 2
  have h4 := tendsto_pow_mul_exp_neg_sq_atTop_zero ha 4
  have hsum := (h0.add (h2.const_mul 2)).add h4
  have hsum0 : Tendsto
      (fun r : ℝ => r ^ 0 * Real.exp (-a * r ^ 2) +
        2 * (r ^ 2 * Real.exp (-a * r ^ 2)) +
        r ^ 4 * Real.exp (-a * r ^ 2)) atTop (𝓝 0) := by
    simpa using hsum
  apply hsum0.congr'
  filter_upwards with r
  unfold polynomialGaussianSlack
  ring

/-- The scalar slack profile has a finite global upper bound on the physical
half-line.  The bound is constructed from tail convergence and compact
continuity; it is not assumed as a conclusion-shaped constant. -/
theorem exists_polynomialGaussianSlack_upper
    {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → polynomialGaussianSlack a r ≤ C := by
  have htailEventually : ∀ᶠ r in atTop, polynomialGaussianSlack a r < 1 :=
    (polynomialGaussianSlack_tendsto_zero ha).eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨R, hR⟩ := eventually_atTop.1 htailEventually
  let R0 := max 0 R
  have hcompact : IsCompact (Set.Icc (0 : ℝ) R0) := isCompact_Icc
  have hcontinuous : Continuous (polynomialGaussianSlack a) := by
    unfold polynomialGaussianSlack
    fun_prop
  obtain ⟨C0, hC0⟩ := bddAbove_def.mp
    (hcompact.bddAbove_image hcontinuous.continuousOn)
  refine ⟨max 1 C0, by positivity, ?_⟩
  intro r hr
  by_cases hrR : r ≤ R0
  · have himage : polynomialGaussianSlack a r ∈
        polynomialGaussianSlack a '' Set.Icc (0 : ℝ) R0 :=
      ⟨r, ⟨hr, hrR⟩, rfl⟩
    exact (hC0 _ himage).trans (le_max_right _ _)
  · have hRR0 : R ≤ R0 := le_max_right _ _
    have htail : polynomialGaussianSlack a r < 1 := hR r
      (hRR0.trans (le_of_not_ge hrR))
    exact htail.le.trans (le_max_left _ _)

/-- The target-only preimage budget is quadratic in the observation norm,
uniformly under the off-balance gap. -/
theorem targetPreimageRadiusBudget_le_norm
    {c t delta : ℝ} (hdelta : 0 < delta)
    (hgap : delta ≤ |contractedIdentityCoefficient c t - t|)
    (z : ℝ × ℝ) :
    targetPreimageRadiusBudget c t z ≤ 2 * ‖z‖ ^ 2 / delta ^ 2 := by
  let g := |contractedIdentityCoefficient c t - t|
  let B := targetPreimageRadiusBudget c t z
  have hg : 0 < g := hdelta.trans_le hgap
  have hB : 0 ≤ B := targetPreimageRadiusBudget_nonneg c t z
  have hz : 0 ≤ radiusSquared z := by
    unfold radiusSquared
    positivity
  have hBg : B * g ^ 2 = radiusSquared z := by
    unfold B targetPreimageRadiusBudget g
    rw [div_pow, Real.sq_sqrt hz]
    field_simp [ne_of_gt hg]
    rw [mul_div_cancel_right₀ _ (ne_of_gt hg)]
  have hdeltaSq : delta ^ 2 ≤ g ^ 2 :=
    (sq_le_sq₀ hdelta.le hg.le).2 hgap
  have henergy := radiusSquared_le_two_productNormSq z
  have hmul : B * delta ^ 2 ≤ 2 * ‖z‖ ^ 2 := by
    calc
      B * delta ^ 2 ≤ B * g ^ 2 := mul_le_mul_of_nonneg_left hdeltaSq hB
      _ = radiusSquared z := hBg
      _ ≤ 2 * ‖z‖ ^ 2 := henergy
  exact (le_div_iff₀ (sq_pos_of_pos hdelta)).2 hmul

def compactLocalScaleCoefficient (kappaMax delta : ℝ) : ℝ :=
  4 + 12 * kappaMax * (1 + 2 / delta ^ 2)

theorem compactLocalScaleCoefficient_pos
    {kappaMax delta : ℝ} (hkappaMax : 0 ≤ kappaMax)
    (hdelta : 0 < delta) :
    0 < compactLocalScaleCoefficient kappaMax delta := by
  unfold compactLocalScaleCoefficient
  positivity

/-- Uniform quadratic target-local-scale estimate on the declared compact
parameter box. -/
theorem targetLocalScale_le_compact_quadratic
    {κ c t kappaMax delta : ℝ}
    (hkappaMax : 0 ≤ kappaMax) (hκ : |κ| ≤ kappaMax)
    (hc0 : 0 ≤ c) (_hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hdelta : 0 < delta)
    (hgap : delta ≤ |contractedIdentityCoefficient c t - t|)
    (z : ℝ × ℝ) :
    targetLocalScale κ c t z ≤
      compactLocalScaleCoefficient kappaMax delta * (1 + ‖z‖ ^ 2) := by
  let B := targetPreimageRadiusBudget c t z
  let s2 := ‖z‖ ^ 2
  have hB := targetPreimageRadiusBudget_le_norm hdelta hgap z
  have hB0 : 0 ≤ B := by
    exact targetPreimageRadiusBudget_nonneg c t z
  have hs2 : 0 ≤ s2 := sq_nonneg _
  have hscale : 0 ≤ ouRetainedScale c ∧ ouRetainedScale c ≤ 1 := by
    unfold ouRetainedScale
    constructor
    · exact Real.sqrt_nonneg _
    · exact Real.sqrt_le_one.mpr (by linarith)
  have ha : |(1 - t) * ouRetainedScale c| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hscale.1)]
    exact (mul_le_mul (sub_le_self 1 ht0) hscale.2 hscale.1 (by norm_num)).trans_eq
      (mul_one 1)
  have htAbs : |t| ≤ 1 := by rw [abs_of_nonneg ht0]; exact ht1
  have hinner :
      2 + 12 * |κ| * (1 + B) ≤
        2 + 12 * kappaMax * (1 + 2 * s2 / delta ^ 2) := by
    gcongr
  have hbase : targetLocalScale κ c t z ≤
      4 + 12 * kappaMax * (1 + 2 * s2 / delta ^ 2) := by
    unfold targetLocalScale
    calc
      1 + |(1 - t) * ouRetainedScale c| +
          |t| * (2 + 12 * |κ| * (1 + B)) ≤
        1 + 1 + 1 * (2 + 12 * kappaMax * (1 + 2 * s2 / delta ^ 2)) := by
          gcongr
      _ = 4 + 12 * kappaMax * (1 + 2 * s2 / delta ^ 2) := by ring
  have hdeltaSq : 0 < delta ^ 2 := sq_pos_of_pos hdelta
  let CL := compactLocalScaleCoefficient kappaMax delta
  have hCL : 0 < CL := compactLocalScaleCoefficient_pos hkappaMax hdelta
  have hconst : 4 + 12 * kappaMax ≤ CL := by
    dsimp [CL]
    unfold compactLocalScaleCoefficient
    have hdiv : 0 ≤ 2 / delta ^ 2 := div_nonneg (by norm_num) hdeltaSq.le
    nlinarith
  have hcoef : 24 * kappaMax / delta ^ 2 ≤ CL := by
    calc
      24 * kappaMax / delta ^ 2 ≤
          24 * kappaMax / delta ^ 2 + (4 + 12 * kappaMax) :=
        le_add_of_nonneg_right (by positivity)
      _ = CL := by
        dsimp [CL]
        unfold compactLocalScaleCoefficient
        ring
  calc
    targetLocalScale κ c t z ≤
        4 + 12 * kappaMax * (1 + 2 * s2 / delta ^ 2) := hbase
    _ = (4 + 12 * kappaMax) +
        (24 * kappaMax / delta ^ 2) * s2 := by ring
    _ ≤ CL + CL * s2 := add_le_add hconst
      (mul_le_mul_of_nonneg_right hcoef hs2)
    _ = compactLocalScaleCoefficient kappaMax delta * (1 + s2) := by
      dsimp [CL]
      ring

theorem compact_sourceNeighborhoodScale_lower
    {κ c t kappaMax delta : ℝ}
    (hkappaMax : 0 ≤ kappaMax) (hκ : |κ| ≤ kappaMax)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hdelta : 0 < delta)
    (hgap : delta ≤ |contractedIdentityCoefficient c t - t|)
    (z : ℝ × ℝ) :
    (compactLocalScaleCoefficient kappaMax delta * (1 + ‖z‖ ^ 2))⁻¹ ≤
      targetSourceNeighborhoodScale κ c t 1 z := by
  let L := targetLocalScale κ c t z
  let U := compactLocalScaleCoefficient kappaMax delta * (1 + ‖z‖ ^ 2)
  have hL : 0 < L := targetLocalScale_pos κ c t z
  have hLone : 1 ≤ L := by
    unfold L targetLocalScale
    have hfirst : 0 ≤ |(1 - t) * ouRetainedScale c| := abs_nonneg _
    have hsecond : 0 ≤ |t| *
        (2 + 12 * |κ| * (1 + targetPreimageRadiusBudget c t z)) := by
      have hB := targetPreimageRadiusBudget_nonneg c t z
      positivity
    linarith
  have hU : 0 < U := mul_pos
    (compactLocalScaleCoefficient_pos hkappaMax hdelta)
    (by positivity)
  have hLU : L ≤ U := by
    simpa [L, U] using targetLocalScale_le_compact_quadratic
      hkappaMax hκ hc0 hc1 ht0 ht1 hdelta hgap z
  have hinv : U⁻¹ ≤ L⁻¹ := (inv_le_inv₀ hU hL).2 hLU
  unfold targetSourceNeighborhoodScale
  rw [min_eq_right]
  · simpa [L, U, one_div] using hinv
  · exact (div_le_one hL).2 hLone

/-- Exact real expansion of the target-dependent denominator lower bound. -/
theorem targetDependentDenominatorLower_toReal_formula
    {κ c t eta : ℝ} (hc : 0 < c) (ht : t < 1)
    (z : ℝ × ℝ) :
    (targetDependentDenominatorLower κ c t eta z).toReal =
      posteriorKernelReal c t (2 * eta ^ 2) *
        (((2 * Real.pi)⁻¹) *
          Real.exp (-localRadiusUpper
            (targetPreimageRadiusBudget c t z)
            (targetSourceNeighborhoodScale κ c t eta z) 1 / 2)) *
        (4 * targetSourceNeighborhoodScale κ c t eta z ^ 2) := by
  have hk : 0 ≤ posteriorKernelReal c t (2 * eta ^ 2) :=
    (posteriorKernelReal_pos hc ht).le
  have hdensity : 0 ≤ ((2 * Real.pi)⁻¹) *
      Real.exp (-localRadiusUpper
        (targetPreimageRadiusBudget c t z)
        (targetSourceNeighborhoodScale κ c t eta z) 1 / 2) := by positivity
  have hvolume : 0 ≤ 4 * targetSourceNeighborhoodScale κ c t eta z ^ 2 := by
    positivity
  unfold targetDependentDenominatorLower nearbyKernelLowerBound
    localGaussianDensityLower
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hk, ENNReal.toReal_ofReal hdensity,
    ENNReal.toReal_ofReal hvolume]
  ring

def compactLikelihoodLower (cMin cMax T : ℝ) : ℝ :=
  (2 * Real.pi * cMax)⁻¹ * Real.exp (-1 / ((1 - T) ^ 2 * cMin))

theorem compactLikelihoodLower_pos
    {cMin cMax T : ℝ} (_hcMin : 0 < cMin)
    (hcMax : 0 < cMax) (_hT : T < 1) :
    0 < compactLikelihoodLower cMin cMax T := by
  unfold compactLikelihoodLower
  positivity

/-- Uniform lower bound for the radius-one likelihood ball on the compact
physical parameter box. -/
theorem compactLikelihoodLower_le_kernel
    {cMin cMax T c t : ℝ}
    (hcMin : 0 < cMin) (hcMinC : cMin ≤ c)
    (hcCMax : c ≤ cMax)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hT : T < 1) :
    compactLikelihoodLower cMin cMax T ≤ posteriorKernelReal c t 2 := by
  have hc : 0 < c := hcMin.trans_le hcMinC
  have hcMax : 0 < cMax := hc.trans_le hcCMax
  have ht1 : t < 1 := htT.trans_lt hT
  have hgapT : 0 < 1 - T := sub_pos.mpr hT
  have hgap_le : 1 - T ≤ 1 - t := sub_le_sub_left htT 1
  have hsq_le : (1 - T) ^ 2 ≤ (1 - t) ^ 2 := by nlinarith
  have hvMin : 0 < (1 - T) ^ 2 * cMin := mul_pos (sq_pos_of_pos hgapT) hcMin
  have hv : 0 < ouPosteriorVariance c t := ouPosteriorVariance_pos hc ht1
  have hvMin_le : (1 - T) ^ 2 * cMin ≤ ouPosteriorVariance c t := by
    unfold ouPosteriorVariance
    calc
      (1 - T) ^ 2 * cMin ≤ (1 - t) ^ 2 * cMin :=
        mul_le_mul_of_nonneg_right hsq_le hcMin.le
      _ ≤ (1 - t) ^ 2 * c :=
        mul_le_mul_of_nonneg_left hcMinC (sq_nonneg _)
  have hsq_one : (1 - t) ^ 2 ≤ 1 := by
    have hgap_one : 1 - t ≤ 1 := by linarith
    nlinarith [sub_pos.mpr ht1]
  have hv_le : ouPosteriorVariance c t ≤ cMax := by
    unfold ouPosteriorVariance
    calc
      (1 - t) ^ 2 * c ≤ 1 * c :=
        mul_le_mul_of_nonneg_right hsq_one hc.le
      _ ≤ cMax := by simpa using hcCMax
  have hpref : (2 * Real.pi * cMax)⁻¹ ≤
      (2 * Real.pi * ouPosteriorVariance c t)⁻¹ := by
    have hlo : 0 < 2 * Real.pi * ouPosteriorVariance c t := by positivity
    have hhi : 0 < 2 * Real.pi * cMax := by positivity
    exact (inv_le_inv₀ hhi hlo).2
      (mul_le_mul_of_nonneg_left hv_le (mul_nonneg (by norm_num) Real.pi_pos.le))
  have hinv : (ouPosteriorVariance c t)⁻¹ ≤
      ((1 - T) ^ 2 * cMin)⁻¹ := (inv_le_inv₀ hv hvMin).2 hvMin_le
  have hexp : Real.exp (-1 / ((1 - T) ^ 2 * cMin)) ≤
      Real.exp (-2 / (2 * ouPosteriorVariance c t)) := by
    rw [Real.exp_le_exp]
    have hone : 1 / ouPosteriorVariance c t ≤
        1 / ((1 - T) ^ 2 * cMin) := by simpa [one_div] using hinv
    rw [show -2 / (2 * ouPosteriorVariance c t) =
      -(1 / ouPosteriorVariance c t) by field_simp]
    simpa only [neg_div] using neg_le_neg hone
  unfold compactLikelihoodLower posteriorKernelReal
  exact mul_le_mul hpref hexp (Real.exp_pos _).le
    (inv_pos.mpr (by positivity)).le

def compactPriorDensityLower (delta : ℝ) (z : ℝ × ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.exp (-2) *
    Real.exp (-2 * ‖z‖ ^ 2 / delta ^ 2)

theorem compactPriorDensityLower_pos
    {delta : ℝ} (_hdelta : 0 < delta) (z : ℝ × ℝ) :
    0 < compactPriorDensityLower delta z := by
  unfold compactPriorDensityLower
  positivity

/-- Uniform lower bound on the standard-Gaussian density throughout the
selected source box. -/
theorem compactPriorDensityLower_le_local
    {κ c t delta : ℝ}
    (hdelta : 0 < delta)
    (hgap : delta ≤ |contractedIdentityCoefficient c t - t|)
    (z : ℝ × ℝ) :
    compactPriorDensityLower delta z ≤
      ((2 * Real.pi)⁻¹) *
        Real.exp (-localRadiusUpper
          (targetPreimageRadiusBudget c t z)
          (targetSourceNeighborhoodScale κ c t 1 z) 1 / 2) := by
  let B := targetPreimageRadiusBudget c t z
  let d := targetSourceNeighborhoodScale κ c t 1 z
  have hB := targetPreimageRadiusBudget_le_norm hdelta hgap z
  have hd0 : 0 ≤ d := by
    exact (targetSourceNeighborhoodScale_pos
      (κ := κ) (c := c) (t := t) (z := z) (by norm_num)).le
  have hd1 : d ≤ 1 := min_le_left _ _
  have hdsq : d ^ 2 ≤ 1 := by nlinarith
  have hradius : localRadiusUpper B d 1 / 2 ≤
      2 * ‖z‖ ^ 2 / delta ^ 2 + 2 := by
    unfold localRadiusUpper
    norm_num
    nlinarith
  have hexp : Real.exp (-2) * Real.exp (-2 * ‖z‖ ^ 2 / delta ^ 2) ≤
      Real.exp (-localRadiusUpper B d 1 / 2) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    calc
      -2 + -2 * ‖z‖ ^ 2 / delta ^ 2 =
          -(2 * ‖z‖ ^ 2 / delta ^ 2 + 2) := by ring
      _ ≤ -localRadiusUpper B d 1 / 2 := by
        simpa only [neg_div] using neg_le_neg hradius
  have hpre : 0 ≤ (2 * Real.pi)⁻¹ :=
    (inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos)).le
  unfold compactPriorDensityLower
  dsimp [B, d] at hexp ⊢
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hexp hpre

/-- Uniform source-box area lower bound obtained from the target-local-scale
estimate. -/
theorem compact_source_volume_lower
    {κ c t kappaMax delta : ℝ}
    (hkappaMax : 0 ≤ kappaMax) (hκ : |κ| ≤ kappaMax)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hdelta : 0 < delta)
    (hgap : delta ≤ |contractedIdentityCoefficient c t - t|)
    (z : ℝ × ℝ) :
    4 * (compactLocalScaleCoefficient kappaMax delta *
        (1 + ‖z‖ ^ 2))⁻¹ ^ 2 ≤
      4 * targetSourceNeighborhoodScale κ c t 1 z ^ 2 := by
  have hlower := compact_sourceNeighborhoodScale_lower
    hkappaMax hκ hc0 hc1 ht0 ht1 hdelta hgap z
  have hleft : 0 ≤ (compactLocalScaleCoefficient kappaMax delta *
      (1 + ‖z‖ ^ 2))⁻¹ := by
    exact inv_nonneg.mpr (mul_nonneg
      (compactLocalScaleCoefficient_pos hkappaMax hdelta).le (by positivity))
  have hright : 0 ≤ targetSourceNeighborhoodScale κ c t 1 z :=
    (targetSourceNeighborhoodScale_pos
      (κ := κ) (c := c) (t := t) (z := z) (by norm_num)).le
  exact mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ hleft hright).2 hlower) (by norm_num)

def compactDenominatorLower
    (cMin cMax T kappaMax delta : ℝ) (z : ℝ × ℝ) : ℝ :=
  compactLikelihoodLower cMin cMax T * compactPriorDensityLower delta z *
    (4 * (compactLocalScaleCoefficient kappaMax delta *
      (1 + ‖z‖ ^ 2))⁻¹ ^ 2)

theorem compactDenominatorLower_pos
    {cMin cMax T kappaMax delta : ℝ}
    (hcMin : 0 < cMin) (hcMax : 0 < cMax) (hT : T < 1)
    (hkappaMax : 0 ≤ kappaMax) (hdelta : 0 < delta)
    (z : ℝ × ℝ) :
    0 < compactDenominatorLower cMin cMax T kappaMax delta z := by
  unfold compactDenominatorLower
  have hU : 0 < compactLocalScaleCoefficient kappaMax delta *
      (1 + ‖z‖ ^ 2) := mul_pos
    (compactLocalScaleCoefficient_pos hkappaMax hdelta) (by positivity)
  exact mul_pos
    (mul_pos (compactLikelihoodLower_pos hcMin hcMax hT)
      (compactPriorDensityLower_pos hdelta z))
    (mul_pos (by norm_num) (sq_pos_of_pos (inv_pos.mpr hU)))

/-- Explicit denominator lower bound uniform in all parameters of the compact
box and still retaining its necessary target-radius degradation. -/
theorem compactDenominatorLower_le_targetDependent
    {κ c t cMin cMax T kappaMax delta : ℝ}
    (hcMin : 0 < cMin) (hcMinC : cMin ≤ c)
    (hcCMax : c ≤ cMax) (hcMax1 : cMax ≤ 1)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hT : T < 1)
    (hkappaMax : 0 ≤ kappaMax) (hκ : |κ| ≤ kappaMax)
    (hdelta : 0 < delta)
    (hgap : delta ≤ |contractedIdentityCoefficient c t - t|)
    (z : ℝ × ℝ) :
    compactDenominatorLower cMin cMax T kappaMax delta z ≤
      (targetDependentDenominatorLower κ c t 1 z).toReal := by
  have hc : 0 < c := hcMin.trans_le hcMinC
  have ht1 : t < 1 := htT.trans_lt hT
  have hc1 : c ≤ 1 := hcCMax.trans hcMax1
  have ht1le : t ≤ 1 := ht1.le
  have hk : compactLikelihoodLower cMin cMax T ≤
      posteriorKernelReal c t (2 * 1 ^ 2) := by
    simpa using compactLikelihoodLower_le_kernel
      hcMin hcMinC hcCMax ht0 htT hT
  have hp := compactPriorDensityLower_le_local
    (κ := κ) (c := c) (t := t) hdelta hgap z
  have hv := compact_source_volume_lower
    hkappaMax hκ hc.le hc1 ht0 ht1le hdelta hgap z
  rw [targetDependentDenominatorLower_toReal_formula hc ht1]
  unfold compactDenominatorLower
  exact mul_le_mul (mul_le_mul hk hp
      (compactPriorDensityLower_pos hdelta z).le
      (posteriorKernelReal_pos hc ht1).le)
    hv (by positivity)
    (mul_nonneg (posteriorKernelReal_pos hc ht1).le (by positivity))

/-- Likelihood height forced on the coercive source tail. -/
def offBalanceTailKernel (c t delta R : ℝ) : ℝ :=
  posteriorKernelReal c t ((delta * R / 4) ^ 2)

/-- The smallest simple radius satisfying the coercive separation gate. -/
def offBalanceSourceCutoff (delta : ℝ) (z : ℝ × ℝ) : ℝ :=
  1 + 4 * ‖z‖ / delta

/-- A tunable linear cutoff.  Taking `slope` strictly larger than four creates
the exponential slack needed to dominate the target-dependent local mass. -/
def scaledOffBalanceSourceCutoff
    (slope delta : ℝ) (z : ℝ × ℝ) : ℝ :=
  slope * (1 + ‖z‖) / delta

theorem offBalanceSourceCutoff_pos
    {delta : ℝ} (hdelta : 0 < delta) (z : ℝ × ℝ) :
    0 < offBalanceSourceCutoff delta z := by
  unfold offBalanceSourceCutoff
  positivity

theorem four_norm_div_delta_le_offBalanceSourceCutoff
    {delta : ℝ} (_hdelta : 0 < delta) (z : ℝ × ℝ) :
    4 * ‖z‖ / delta ≤ offBalanceSourceCutoff delta z := by
  unfold offBalanceSourceCutoff
  linarith

theorem scaledOffBalanceSourceCutoff_nonneg
    {slope delta : ℝ} (hslope : 0 ≤ slope) (hdelta : 0 < delta)
    (z : ℝ × ℝ) :
    0 ≤ scaledOffBalanceSourceCutoff slope delta z := by
  unfold scaledOffBalanceSourceCutoff
  positivity

/-- Uniform Gaussian-kernel tail bound on a compact physical parameter box.
This is the parameter-uniform likelihood half of the scalar CM2 comparison. -/
theorem posteriorKernelReal_le_compact_upper
    {cMin cMax T c t q : ℝ}
    (hcMin : 0 < cMin) (hcMinC : cMin ≤ c)
    (hcCMax : c ≤ cMax)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hT : T < 1)
    (hq : 0 ≤ q) :
    posteriorKernelReal c t q ≤
      (2 * Real.pi * ((1 - T) ^ 2 * cMin))⁻¹ *
        Real.exp (-q / (2 * cMax)) := by
  have hc : 0 < c := hcMin.trans_le hcMinC
  have hcMax : 0 < cMax := hc.trans_le hcCMax
  have ht1 : t < 1 := htT.trans_lt hT
  have hgapT : 0 < 1 - T := sub_pos.mpr hT
  have hgapt : 0 < 1 - t := sub_pos.mpr ht1
  have hgap_le : 1 - T ≤ 1 - t := sub_le_sub_left htT 1
  have hsq_le : (1 - T) ^ 2 ≤ (1 - t) ^ 2 := by
    nlinarith
  have hvMin : 0 < (1 - T) ^ 2 * cMin := mul_pos (sq_pos_of_pos hgapT) hcMin
  have hv : 0 < ouPosteriorVariance c t := ouPosteriorVariance_pos hc ht1
  have hvMin_le : (1 - T) ^ 2 * cMin ≤ ouPosteriorVariance c t := by
    unfold ouPosteriorVariance
    calc
      (1 - T) ^ 2 * cMin ≤ (1 - t) ^ 2 * cMin :=
        mul_le_mul_of_nonneg_right hsq_le hcMin.le
      _ ≤ (1 - t) ^ 2 * c :=
        mul_le_mul_of_nonneg_left hcMinC (sq_nonneg _)
  have hsq_one : (1 - t) ^ 2 ≤ 1 := by
    have hgap_one : 1 - t ≤ 1 := by linarith
    nlinarith
  have hv_le : ouPosteriorVariance c t ≤ cMax := by
    unfold ouPosteriorVariance
    calc
      (1 - t) ^ 2 * c ≤ 1 * c :=
        mul_le_mul_of_nonneg_right hsq_one hc.le
      _ ≤ cMax := by simpa using hcCMax
  have hpref :
      (2 * Real.pi * ouPosteriorVariance c t)⁻¹ ≤
        (2 * Real.pi * ((1 - T) ^ 2 * cMin))⁻¹ := by
    have hlo : 0 < 2 * Real.pi * ((1 - T) ^ 2 * cMin) := by positivity
    have hhi : 0 < 2 * Real.pi * ouPosteriorVariance c t := by positivity
    exact (inv_le_inv₀ hhi hlo).2
      (mul_le_mul_of_nonneg_left hvMin_le (mul_nonneg (by norm_num) Real.pi_pos.le))
  have hquot : q / (2 * cMax) ≤ q / (2 * ouPosteriorVariance c t) := by
    exact div_le_div_of_nonneg_left hq (mul_pos (by norm_num) hv)
      (mul_le_mul_of_nonneg_left hv_le (by norm_num))
  have hexp :
      Real.exp (-q / (2 * ouPosteriorVariance c t)) ≤
        Real.exp (-q / (2 * cMax)) := by
    rw [Real.exp_le_exp]
    simpa only [neg_div] using neg_le_neg hquot
  unfold posteriorKernelReal
  exact mul_le_mul hpref hexp (Real.exp_pos _).le
    (inv_pos.mpr (by positivity)).le

theorem four_norm_div_delta_le_scaledOffBalanceSourceCutoff
    {slope delta : ℝ} (hslope : 4 ≤ slope) (hdelta : 0 < delta)
    (z : ℝ × ℝ) :
    4 * ‖z‖ / delta ≤ scaledOffBalanceSourceCutoff slope delta z := by
  unfold scaledOffBalanceSourceCutoff
  apply (div_le_div_iff_of_pos_right hdelta).2
  have hz := norm_nonneg z
  nlinarith

/-- Outside a sufficiently large source radius, true off-balance coercivity
forces an explicit squared likelihood separation. -/
theorem offBalance_tail_separation
    {κ c t delta R : ℝ} {z x : ℝ × ℝ}
    (hc : c ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hdelta : 0 < delta)
    (hgap : delta ≤ |contractedIdentityCoefficient c t - t|)
    (hR : 4 * ‖z‖ / delta ≤ R)
    (hx : R < ‖x‖) :
    (delta * R / 4) ^ 2 ≤
      radiusSquared (z - ouContractedInterpolation κ c t x) := by
  let g := |contractedIdentityCoefficient c t - t|
  have hg : 0 < g := hdelta.trans_le hgap
  have hR0 : 0 ≤ R := by
    have hz0 : 0 ≤ 4 * ‖z‖ / delta := div_nonneg
      (mul_nonneg (by norm_num) (norm_nonneg z)) hdelta.le
    exact hz0.trans hR
  have hdeltaR : delta * R ≤ g * ‖x‖ := by
    exact (mul_le_mul hgap hx.le hR0 (by positivity))
  have htail : 2 * ‖z‖ ≤ (g / 2) * ‖x‖ := by
    have hfour : 4 * ‖z‖ ≤ delta * R := by
      have := (div_le_iff₀ hdelta).1 hR
      simpa [mul_comm] using this
    nlinarith
  have hnorm := half_coercivity_tail_separation
    hc ht0 ht1 x z (κ := κ) (by simpa [g] using htail)
  have hleft0 : 0 ≤ delta * R / 4 := by positivity
  have hright0 : 0 ≤ (g / 4) * ‖x‖ := by positivity
  have hsquare : (delta * R / 4) ^ 2 ≤ ((g / 4) * ‖x‖) ^ 2 :=
    (sq_le_sq₀ hleft0 hright0).2 (by
      rw [show (g / 4) * ‖x‖ = (g * ‖x‖) / 4 by ring]
      exact (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)).2 hdeltaR)
  have hnormsq : ((g / 4) * ‖x‖) ^ 2 ≤
      ‖z - ouContractedInterpolation κ c t x‖ ^ 2 :=
    (sq_le_sq₀ hright0 (norm_nonneg _)).2 (by simpa [g] using hnorm)
  exact hsquare.trans (hnormsq.trans
    (productNormSq_le_radiusSquared
      (z - ouContractedInterpolation κ c t x)))

/-- Pointwise inner/tail domination of the genuine first-moment integrand. -/
theorem sourceFirstMomentIntegrand_le_inner_add_tail
    {κ c t delta R : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hdelta : 0 < delta)
    (hgap : delta ≤ |contractedIdentityCoefficient c t - t|)
    (hR0 : 0 ≤ R) {z : ℝ × ℝ}
    (hR : 4 * ‖z‖ / delta ≤ R) (x : ℝ × ℝ) :
    ‖x‖ * additiveGaussianKernelReal (ouPosteriorVariance c t)
        (ouContractedInterpolation κ c t x) z ≤
      R * additiveGaussianKernelReal (ouPosteriorVariance c t)
          (ouContractedInterpolation κ c t x) z +
        offBalanceTailKernel c t delta R * ‖x‖ := by
  let K := additiveGaussianKernelReal (ouPosteriorVariance c t)
    (ouContractedInterpolation κ c t x) z
  have hK0 : 0 ≤ K := additiveGaussianKernelReal_nonneg
    (ouPosteriorVariance_pos hc ht1) _ _
  have htail0 : 0 ≤ offBalanceTailKernel c t delta R :=
    (posteriorKernelReal_pos hc ht1).le
  by_cases hx : ‖x‖ ≤ R
  · calc
      ‖x‖ * K ≤ R * K := mul_le_mul_of_nonneg_right hx hK0
      _ ≤ R * K + offBalanceTailKernel c t delta R * ‖x‖ :=
        le_add_of_nonneg_right (mul_nonneg htail0 (norm_nonneg x))
  · have hx' : R < ‖x‖ := lt_of_not_ge hx
    have hsep := offBalance_tail_separation
      (κ := κ) hc1 ht0 ht1.le hdelta hgap hR hx'
    have hKtail : K ≤ offBalanceTailKernel c t delta R := by
      dsimp [K]
      exact additiveGaussianKernelReal_le_of_separation hc ht1 hsep
    calc
      ‖x‖ * K ≤ ‖x‖ * offBalanceTailKernel c t delta R :=
        mul_le_mul_of_nonneg_left hKtail (norm_nonneg x)
      _ ≤ R * K + offBalanceTailKernel c t delta R * ‖x‖ := by
        rw [mul_comm ‖x‖]
        exact le_add_of_nonneg_left (mul_nonneg hR0 hK0)

/-- The actual source first moment is bounded by an inner denominator term
plus one explicitly separated Gaussian tail height times the genuine source
Gaussian first moment. -/
theorem posteriorSourceFirstMoment_le_inner_add_tail
    {κ c t delta R : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hdelta : 0 < delta)
    (hgap : delta ≤ |contractedIdentityCoefficient c t - t|)
    (hR0 : 0 ≤ R) (z : ℝ × ℝ)
    (hR : 4 * ‖z‖ / delta ≤ R) :
    posteriorSourceFirstMoment κ c t z ≤
      R * posteriorDenominatorReal κ c t z +
        offBalanceTailKernel c t delta R *
          VPSP.RadialTwistPosteriorDenominatorSpatialModulus.standardGaussianProductNormFirstMoment := by
  let v := ouPosteriorVariance c t
  let K : (ℝ × ℝ) → ℝ := fun x =>
    additiveGaussianKernelReal v (ouContractedInterpolation κ c t x) z
  let Q := offBalanceTailKernel c t delta R
  let M1 :=
    VPSP.RadialTwistPosteriorDenominatorSpatialModulus.standardGaussianProductNormFirstMoment
  have hv : 0 < v := ouPosteriorVariance_pos hc ht1
  have hKint := additiveGaussianKernelReal_integrable_source hv κ c t z
  have hnormint := integrable_standardGaussian_productNorm
  have hmajorant : Integrable (fun x : ℝ × ℝ => R * K x + Q * ‖x‖)
      standardGaussianMeasure :=
    (hKint.const_mul R).add (hnormint.const_mul Q)
  have hpoint : ∀ x : ℝ × ℝ,
      ‖x‖ * K x ≤ R * K x + Q * ‖x‖ := by
    intro x
    exact sourceFirstMomentIntegrand_le_inner_add_tail
      hc hc1 ht0 ht1 hdelta hgap hR0 hR x
  have hD : (∫ x, K x ∂standardGaussianMeasure) =
      posteriorDenominatorReal κ c t z := by
    dsimp [K, v]
    exact (posteriorDenominatorReal_eq_source_integral hc ht1 z).symm
  unfold posteriorSourceFirstMoment
  change (∫ x, ‖x‖ * K x ∂standardGaussianMeasure) ≤ _
  calc
    (∫ x, ‖x‖ * K x ∂standardGaussianMeasure) ≤
        ∫ x, R * K x + Q * ‖x‖ ∂standardGaussianMeasure := by
      exact integral_mono_ae
        (posteriorSourceFirstMoment_integrable (κ := κ) hc ht1 z) hmajorant
        (Filter.Eventually.of_forall hpoint)
    _ = R * (∫ x, K x ∂standardGaussianMeasure) +
        Q * (∫ x, ‖x‖ ∂standardGaussianMeasure) := by
      rw [integral_add (hKint.const_mul R) (hnormint.const_mul Q),
        integral_const_mul, integral_const_mul]
    _ = R * posteriorDenominatorReal κ c t z + Q * M1 := by
      rw [hD]
      rfl
    _ = _ := by rfl

/-- Complete actual inner/tail quotient atom, before the scalar
tail/local-denominator domination later in this file. -/
theorem posteriorConditionalFirstMoment_le_explicit_inner_tail
    {κ c t delta eta R : ℝ}
    (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hdelta : 0 < delta)
    (hgap : delta ≤ |contractedIdentityCoefficient c t - t|)
    (heta : 0 < eta) (hR0 : 0 ≤ R)
    (z : ℝ × ℝ) (hR : 4 * ‖z‖ / delta ≤ R) :
    posteriorConditionalFirstMoment κ c t z ≤
      R +
        offBalanceTailKernel c t delta R *
          VPSP.RadialTwistPosteriorDenominatorSpatialModulus.standardGaussianProductNormFirstMoment /
          (targetDependentDenominatorLower κ c t eta z).toReal := by
  have hgap_ne : contractedIdentityCoefficient c t ≠ t := by
    exact sub_ne_zero.mp (abs_pos.mp (hdelta.trans_le hgap))
  have hM := posteriorSourceFirstMoment_le_inner_add_tail
    hc.1 hc.2 ht.1 ht.2 hdelta hgap hR0 z hR (κ := κ)
  have hL := targetDependentDenominatorLower_toReal_le
    hc ht hgap_ne heta z (κ := κ)
  have hLpos := targetDependentDenominatorLower_toReal_pos
    (κ := κ) hc.1 ht.2 heta z
  have hDpos := posteriorDenominatorReal_pos (κ := κ) hc.1 ht.2 z
  let D := posteriorDenominatorReal κ c t z
  let L := (targetDependentDenominatorLower κ c t eta z).toReal
  let U := offBalanceTailKernel c t delta R *
    VPSP.RadialTwistPosteriorDenominatorSpatialModulus.standardGaussianProductNormFirstMoment
  have hU : 0 ≤ U := mul_nonneg (posteriorKernelReal_pos hc.1 ht.2).le
    VPSP.RadialTwistPosteriorDenominatorSpatialModulus.standardGaussianProductNormFirstMoment_nonneg
  unfold posteriorConditionalFirstMoment
  change posteriorSourceFirstMoment κ c t z / D ≤ R + U / L
  calc
    posteriorSourceFirstMoment κ c t z / D ≤ (R * D + U) / D :=
      div_le_div_of_nonneg_right (by simpa [D, U] using hM) hDpos.le
    _ = R + U / D := by
      rw [add_div, mul_div_cancel_right₀ R (ne_of_gt hDpos)]
    _ ≤ R + U / L := by
      simpa [add_comm, D, L] using add_le_add_left
        (div_le_div_of_nonneg_left hU hLpos hL) R
    _ = _ := by rfl

/-- Canonical specialization using the smallest simple separating cutoff. -/
theorem posteriorConditionalFirstMoment_le_canonical_inner_tail
    {κ c t delta eta : ℝ}
    (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hdelta : 0 < delta)
    (hgap : delta ≤ |contractedIdentityCoefficient c t - t|)
    (heta : 0 < eta) (z : ℝ × ℝ) :
    posteriorConditionalFirstMoment κ c t z ≤
      offBalanceSourceCutoff delta z +
        offBalanceTailKernel c t delta (offBalanceSourceCutoff delta z) *
          VPSP.RadialTwistPosteriorDenominatorSpatialModulus.standardGaussianProductNormFirstMoment /
          (targetDependentDenominatorLower κ c t eta z).toReal := by
  exact posteriorConditionalFirstMoment_le_explicit_inner_tail
    hc ht hdelta hgap heta (offBalanceSourceCutoff_pos hdelta z).le z
    (four_norm_div_delta_le_offBalanceSourceCutoff hdelta z)

/-- Tunable-cutoff specialization used for the compact-parameter scalar
comparison.  Unlike the minimal cutoff, `slope` can be chosen large enough
that the likelihood tail beats the Gaussian cost of the bounded preimage. -/
theorem posteriorConditionalFirstMoment_le_scaled_inner_tail
    {κ c t delta eta slope : ℝ}
    (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hdelta : 0 < delta)
    (hgap : delta ≤ |contractedIdentityCoefficient c t - t|)
    (heta : 0 < eta) (hslope : 4 ≤ slope) (z : ℝ × ℝ) :
    posteriorConditionalFirstMoment κ c t z ≤
      scaledOffBalanceSourceCutoff slope delta z +
        offBalanceTailKernel c t delta
            (scaledOffBalanceSourceCutoff slope delta z) *
          VPSP.RadialTwistPosteriorDenominatorSpatialModulus.standardGaussianProductNormFirstMoment /
          (targetDependentDenominatorLower κ c t eta z).toReal := by
  exact posteriorConditionalFirstMoment_le_explicit_inner_tail
    hc ht hdelta hgap heta
    (scaledOffBalanceSourceCutoff_nonneg
      ((by norm_num : (0 : ℝ) ≤ 4).trans hslope) hdelta z) z
    (four_norm_div_delta_le_scaledOffBalanceSourceCutoff hslope hdelta z)

/-- Pure one-dimensional cancellation behind the compact CM2 estimate.  The
strict Gaussian slack `a = b - 2 / delta²` pays exactly for the target-local
prior loss, while the quartic polynomial pays for the shrinking source ball.
Keeping this lemma independent of the posterior definitions makes the only
compactness argument in CM2 directly inspectable. -/
theorem scalarGaussianTailRatio_le
    {a b delta H D M C r : ℝ}
    (hdelta : 0 < delta) (hD : 0 < D)
    (hH : 0 ≤ H) (hM : 0 ≤ M)
    (ha : a = b - 2 / delta ^ 2)
    (hC : polynomialGaussianSlack a r ≤ C) :
    H * Real.exp (-b * r ^ 2) * M /
        (D * Real.exp (-2 * r ^ 2 / delta ^ 2) * (1 + r ^ 2)⁻¹ ^ 2) ≤
      H * M * C / D := by
  have hpoly : (1 + r ^ 2) ^ 2 = 1 + 2 * r ^ 2 + r ^ 4 := by ring
  have hone : 0 < 1 + r ^ 2 := by positivity
  have hexp :
      Real.exp (-b * r ^ 2) =
        Real.exp (-a * r ^ 2) * Real.exp (-2 * r ^ 2 / delta ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    rw [ha]
    field_simp
    ring
  have hfactor : 0 ≤ H * M / D := by positivity
  calc
    H * Real.exp (-b * r ^ 2) * M /
          (D * Real.exp (-2 * r ^ 2 / delta ^ 2) * (1 + r ^ 2)⁻¹ ^ 2) =
        (H * M / D) * polynomialGaussianSlack a r := by
          rw [hexp]
          unfold polynomialGaussianSlack
          rw [← hpoly]
          field_simp
    _ ≤ (H * M / D) * C := mul_le_mul_of_nonneg_left hC hfactor
    _ = H * M * C / D := by ring

/-- Target-independent positive part of the compact local denominator. -/
def compactDenominatorBase
    (cMin cMax T kappaMax delta : ℝ) : ℝ :=
  compactLikelihoodLower cMin cMax T * ((2 * Real.pi)⁻¹ * Real.exp (-2)) *
    (4 * (compactLocalScaleCoefficient kappaMax delta)⁻¹ ^ 2)

theorem compactDenominatorBase_pos
    {cMin cMax T kappaMax delta : ℝ}
    (hcMin : 0 < cMin) (hcMax : 0 < cMax) (hT : T < 1)
    (hkappaMax : 0 ≤ kappaMax) (hdelta : 0 < delta) :
    0 < compactDenominatorBase cMin cMax T kappaMax delta := by
  unfold compactDenominatorBase
  have hscale := compactLocalScaleCoefficient_pos hkappaMax hdelta
  exact mul_pos
    (mul_pos (compactLikelihoodLower_pos hcMin hcMax hT)
      (mul_pos (inv_pos.mpr (by positivity)) (Real.exp_pos _)))
    (mul_pos (by norm_num) (sq_pos_of_pos (inv_pos.mpr hscale)))

theorem compactDenominatorLower_factorization
    {cMin cMax T kappaMax delta : ℝ}
    (_hdelta : 0 < delta) (z : ℝ × ℝ) :
    compactDenominatorLower cMin cMax T kappaMax delta z =
      compactDenominatorBase cMin cMax T kappaMax delta *
        Real.exp (-2 * ‖z‖ ^ 2 / delta ^ 2) * (1 + ‖z‖ ^ 2)⁻¹ ^ 2 := by
  unfold compactDenominatorLower
  rw [show (compactLocalScaleCoefficient kappaMax delta *
      (1 + ‖z‖ ^ 2))⁻¹ =
      (compactLocalScaleCoefficient kappaMax delta)⁻¹ *
        (1 + ‖z‖ ^ 2)⁻¹ by
    rw [mul_inv_rev]
    ring]
  unfold compactDenominatorBase compactPriorDensityLower
  ring

/-- Compact-box likelihood tail with the target-independent quadratic
coefficient made explicit.  The discarded linear term in `(1+‖z‖)²` only
strengthens the estimate. -/
theorem offBalanceTailKernel_le_compact_radial
    {cMin cMax T c t slope delta : ℝ}
    (hcMin : 0 < cMin) (hcMinC : cMin ≤ c) (hcCMax : c ≤ cMax)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hT : T < 1)
    (hslope : 0 < slope) (hdelta : 0 < delta)
    (z : ℝ × ℝ) :
    offBalanceTailKernel c t delta
        (scaledOffBalanceSourceCutoff slope delta z) ≤
      (2 * Real.pi * ((1 - T) ^ 2 * cMin))⁻¹ *
        Real.exp (-(slope ^ 2 / (32 * cMax)) * ‖z‖ ^ 2) := by
  have hcMax : 0 < cMax := hcMin.trans_le (hcMinC.trans hcCMax)
  have hq0 : 0 ≤
      (delta * scaledOffBalanceSourceCutoff slope delta z / 4) ^ 2 := sq_nonneg _
  have hk := posteriorKernelReal_le_compact_upper
    hcMin hcMinC hcCMax ht0 htT hT hq0
  have hq :
      (delta * scaledOffBalanceSourceCutoff slope delta z / 4) ^ 2 /
          (2 * cMax) =
        slope ^ 2 / (32 * cMax) * (1 + ‖z‖) ^ 2 := by
    unfold scaledOffBalanceSourceCutoff
    field_simp
    ring
  have hb : 0 < slope ^ 2 / (32 * cMax) := by positivity
  have hsq : ‖z‖ ^ 2 ≤ (1 + ‖z‖) ^ 2 := by
    have hz := norm_nonneg z
    nlinarith
  have hexp :
      Real.exp (-(slope ^ 2 / (32 * cMax)) * (1 + ‖z‖) ^ 2) ≤
        Real.exp (-(slope ^ 2 / (32 * cMax)) * ‖z‖ ^ 2) := by
    rw [Real.exp_le_exp]
    nlinarith
  have hqneg :
      -(delta * scaledOffBalanceSourceCutoff slope delta z / 4) ^ 2 /
          (2 * cMax) =
        -(slope ^ 2 / (32 * cMax) * (1 + ‖z‖) ^ 2) := by
    simpa only [neg_div] using congrArg Neg.neg hq
  unfold offBalanceTailKernel at hk ⊢
  rw [hqneg] at hk
  have hexp' :
      Real.exp (-(slope ^ 2 / (32 * cMax) * (1 + ‖z‖) ^ 2)) ≤
        Real.exp (-(slope ^ 2 / (32 * cMax)) * ‖z‖ ^ 2) := by
    simpa only [neg_mul] using hexp
  exact hk.trans (mul_le_mul_of_nonneg_left hexp' (by positivity))

/-- Uniform bound for the *actual* tail/local-denominator quotient on a
compact off-balance parameter box.  The witness is constructed from the
one-variable polynomial-Gaussian maximum; no quotient bound is assumed. -/
theorem exists_compact_offBalance_tail_ratio_bound
    {cMin cMax T kappaMax delta slope : ℝ}
    (hcMin : 0 < cMin) (hcMax1 : cMax ≤ 1) (hT : T < 1)
    (hkappaMax : 0 ≤ kappaMax) (hdelta : 0 < delta)
    (hslope : 4 ≤ slope)
    (hslack : 2 / delta ^ 2 < slope ^ 2 / (32 * cMax)) :
    ∃ Q : ℝ, 0 ≤ Q ∧
      ∀ (κ c t : ℝ) (z : ℝ × ℝ),
        |κ| ≤ kappaMax → cMin ≤ c → c ≤ cMax →
        0 ≤ t → t ≤ T →
        delta ≤ |contractedIdentityCoefficient c t - t| →
        offBalanceTailKernel c t delta
              (scaledOffBalanceSourceCutoff slope delta z) *
            VPSP.RadialTwistPosteriorDenominatorSpatialModulus.standardGaussianProductNormFirstMoment /
            (targetDependentDenominatorLower κ c t 1 z).toReal ≤ Q := by
  let a := slope ^ 2 / (32 * cMax) - 2 / delta ^ 2
  let b := slope ^ 2 / (32 * cMax)
  let H := (2 * Real.pi * ((1 - T) ^ 2 * cMin))⁻¹
  let D := compactDenominatorBase cMin cMax T kappaMax delta
  let M :=
    VPSP.RadialTwistPosteriorDenominatorSpatialModulus.standardGaussianProductNormFirstMoment
  have ha : 0 < a := by dsimp [a]; linarith
  have hcMax : 0 < cMax := by
    by_contra hnot
    have hcMax0 : cMax ≤ 0 := le_of_not_gt hnot
    have hright : slope ^ 2 / (32 * cMax) ≤ 0 := by
      exact div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by nlinarith)
    have hleft : 0 < 2 / delta ^ 2 := by positivity
    linarith
  have hD : 0 < D := by
    exact compactDenominatorBase_pos hcMin hcMax hT hkappaMax hdelta
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hM : 0 ≤ M := by
    exact VPSP.RadialTwistPosteriorDenominatorSpatialModulus.standardGaussianProductNormFirstMoment_nonneg
  obtain ⟨C, hC0, hC⟩ := exists_polynomialGaussianSlack_upper ha
  refine ⟨H * M * C / D, by positivity, ?_⟩
  intro κ c t z hκ hcMinC hcCMax ht0 htT hgap
  have hc : 0 < c := hcMin.trans_le hcMinC
  have ht1 : t < 1 := htT.trans_lt hT
  have hcompactPos := compactDenominatorLower_pos
    hcMin hcMax hT hkappaMax hdelta z
  have hcompactLe := compactDenominatorLower_le_targetDependent
    hcMin hcMinC hcCMax hcMax1 ht0 htT hT hkappaMax hκ hdelta
      hgap z
  have hkernel := offBalanceTailKernel_le_compact_radial
    hcMin hcMinC hcCMax ht0 htT hT
      ((by norm_num : (0 : ℝ) < 4).trans_le hslope) hdelta z
  have hn0 : 0 ≤ offBalanceTailKernel c t delta
      (scaledOffBalanceSourceCutoff slope delta z) * M := by
    exact mul_nonneg (posteriorKernelReal_pos hc ht1).le hM
  have hnUpper :
      offBalanceTailKernel c t delta
          (scaledOffBalanceSourceCutoff slope delta z) * M ≤
        H * Real.exp (-b * ‖z‖ ^ 2) * M := by
    exact mul_le_mul_of_nonneg_right (by simpa [H, b] using hkernel) hM
  calc
    offBalanceTailKernel c t delta
            (scaledOffBalanceSourceCutoff slope delta z) * M /
          (targetDependentDenominatorLower κ c t 1 z).toReal ≤
        offBalanceTailKernel c t delta
            (scaledOffBalanceSourceCutoff slope delta z) * M /
          compactDenominatorLower cMin cMax T kappaMax delta z :=
      div_le_div_of_nonneg_left hn0 hcompactPos hcompactLe
    _ ≤ (H * Real.exp (-b * ‖z‖ ^ 2) * M) /
          compactDenominatorLower cMin cMax T kappaMax delta z :=
      div_le_div_of_nonneg_right hnUpper hcompactPos.le
    _ = (H * Real.exp (-b * ‖z‖ ^ 2) * M) /
          (D * Real.exp (-2 * ‖z‖ ^ 2 / delta ^ 2) *
            (1 + ‖z‖ ^ 2)⁻¹ ^ 2) := by
      rw [compactDenominatorLower_factorization hdelta]
    _ ≤ H * M * C / D := by
      exact scalarGaussianTailRatio_le hdelta hD hH hM
        (by dsimp [a, b]) (hC ‖z‖ (norm_nonneg z))
    _ = _ := rfl

/-- **CM2 (off-balance compact form).**  On every declared compact physical
parameter box separated from the contracted balance surface, the genuine
posterior conditional source first moment grows at most linearly in the
observation norm.  Both numerator and denominator are the actual posterior
integrals.  The constants are uniform in `κ`, `c`, `t`, and `z`, but may
depend on the compact box and on the chosen slack slope. -/
theorem exists_compact_linear_posteriorConditionalFirstMoment_bound
    {cMin cMax T kappaMax delta slope : ℝ}
    (hcMin : 0 < cMin) (hcMax1 : cMax ≤ 1) (hT : T < 1)
    (hkappaMax : 0 ≤ kappaMax) (hdelta : 0 < delta)
    (hslope : 4 ≤ slope)
    (hslack : 2 / delta ^ 2 < slope ^ 2 / (32 * cMax)) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (κ c t : ℝ) (z : ℝ × ℝ),
        |κ| ≤ kappaMax → cMin ≤ c → c ≤ cMax →
        0 ≤ t → t ≤ T →
        delta ≤ |contractedIdentityCoefficient c t - t| →
        posteriorConditionalFirstMoment κ c t z ≤ A + B * ‖z‖ := by
  obtain ⟨Q, hQ0, hQ⟩ := exists_compact_offBalance_tail_ratio_bound
    hcMin hcMax1 hT hkappaMax hdelta hslope hslack
  have hslope0 : 0 ≤ slope := (by norm_num : (0 : ℝ) ≤ 4).trans hslope
  have hratio0 : 0 ≤ slope / delta := div_nonneg hslope0 hdelta.le
  refine ⟨slope / delta + Q, slope / delta, add_nonneg hratio0 hQ0,
    hratio0, ?_⟩
  intro κ c t z hκ hcMinC hcCMax ht0 htT hgap
  have hc : c ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨hcMin.trans_le hcMinC, hcCMax.trans hcMax1⟩
  have ht : t ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨ht0, htT.trans_lt hT⟩
  have hinner := posteriorConditionalFirstMoment_le_scaled_inner_tail
    (κ := κ) hc ht hdelta hgap (by norm_num : (0 : ℝ) < 1) hslope z
  have htail := hQ κ c t z hκ hcMinC hcCMax ht0 htT hgap
  have hcutoff :
      scaledOffBalanceSourceCutoff slope delta z =
        slope / delta + (slope / delta) * ‖z‖ := by
    unfold scaledOffBalanceSourceCutoff
    field_simp
  calc
    posteriorConditionalFirstMoment κ c t z ≤
        scaledOffBalanceSourceCutoff slope delta z +
          offBalanceTailKernel c t delta
              (scaledOffBalanceSourceCutoff slope delta z) *
            VPSP.RadialTwistPosteriorDenominatorSpatialModulus.standardGaussianProductNormFirstMoment /
            (targetDependentDenominatorLower κ c t 1 z).toReal := hinner
    _ ≤ scaledOffBalanceSourceCutoff slope delta z + Q :=
      add_le_add (le_refl _) htail
    _ = slope / delta + Q + slope / delta * ‖z‖ := by
      rw [hcutoff]
      ring

end

end VPSP.RadialTwistOUOffBalanceConditionalMoment

#print axioms VPSP.RadialTwistOUOffBalanceConditionalMoment.offBalance_tail_separation
#print axioms VPSP.RadialTwistOUOffBalanceConditionalMoment.posteriorKernelReal_le_compact_upper
#print axioms VPSP.RadialTwistOUOffBalanceConditionalMoment.posteriorSourceFirstMoment_le_inner_add_tail
#print axioms VPSP.RadialTwistOUOffBalanceConditionalMoment.posteriorConditionalFirstMoment_le_explicit_inner_tail
#print axioms VPSP.RadialTwistOUOffBalanceConditionalMoment.posteriorConditionalFirstMoment_le_scaled_inner_tail
#print axioms VPSP.RadialTwistOUOffBalanceConditionalMoment.scalarGaussianTailRatio_le
#print axioms VPSP.RadialTwistOUOffBalanceConditionalMoment.compactDenominatorLower_factorization
#print axioms VPSP.RadialTwistOUOffBalanceConditionalMoment.offBalanceTailKernel_le_compact_radial
#print axioms VPSP.RadialTwistOUOffBalanceConditionalMoment.exists_compact_offBalance_tail_ratio_bound
#print axioms VPSP.RadialTwistOUOffBalanceConditionalMoment.exists_compact_linear_posteriorConditionalFirstMoment_bound
