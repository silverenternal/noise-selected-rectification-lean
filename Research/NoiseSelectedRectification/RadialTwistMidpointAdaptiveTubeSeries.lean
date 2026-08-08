import Research.NoiseSelectedRectification.RadialTwistMidpointLowEnergyWideningCover
import Research.NoiseSelectedRectification.RadialTwistMidpointCausticTubePolarBridge

/-!
# Adaptive midpoint tube series

This file compares the explicit epsilon-dependent squared-radius tubes from
`RadialTwistMidpointLowEnergyWideningCover` with the fixed, proof-selected
physical tube series.  The comparison is made in the exact polar normal
coordinate; no inclusion of source sets is used as a surrogate for equality
of their integrals.
-/

namespace VPSP.RadialTwistMidpointAdaptiveTubeSeries

open Filter Topology Real Set MeasureTheory intervalIntegral
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedCoercivity
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorDenominatorSpatialModulus
open VPSP.RadialTwistCausticLaw
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistBalancedPhaseGeometry
open VPSP.RadialTwistBalancedPhaseCovering
open VPSP.RadialTwistMidpointOneCircleGaussianScaling
open VPSP.RadialTwistMidpointCausticTubeCoordinates
open VPSP.RadialTwistMidpointOneCirclePrelimitTail
open VPSP.RadialTwistMidpointOneCircleFullNormal
open VPSP.RadialTwistMidpointPosteriorVelocity
open VPSP.RadialTwistMidpointOneCircleAngularLift
open VPSP.RadialTwistMidpointCircleSeriesTannery
open VPSP.RadialTwistMidpointCausticTubePolarBridge
open VPSP.RadialTwistMidpointCausticTubeDecomposition
open VPSP.RadialTwistMidpointLowEnergyWideningCover
open VPSP.RadialTwistMidpointExpandingCompactGapAudit
open VPSP.RadialTwistMidpointCausticTailSchedule

noncomputable section

private theorem radiusSquared_smul (a : ℝ) (x : ℝ × ℝ) :
    radiusSquared (a • x) = a ^ 2 * radiusSquared x := by
  simp [radiusSquared, smul_eq_mul]
  ring

/-- Squared-radius truncation in the exact rescaled radial coordinate. -/
def adaptiveSquaredRadiusNormalSet (r ε : ℝ) : Set ℝ :=
  {u | 0 ≤ r + ε * u ∧
    |(r + ε * u) ^ 2 - r ^ 2| ≤ midpointAdaptiveSquaredRadiusWidth ε}

/-- One adaptive radial fibre, expressed in the same normal coordinate as the
fixed physical tube contribution. -/
def adaptiveTubeNormalIntegrand (κ r ε u : ℝ) : ℝ :=
  (adaptiveSquaredRadiusNormalSet r ε).indicator
    (fun v => rescaledOneCircleLikelihoodIntegrand κ r ε (0, v)) u

def adaptiveTubeNormalContribution (κ r ε : ℝ) : ℝ :=
  ∫ u : ℝ, adaptiveTubeNormalIntegrand κ r ε u ∂volume

def adaptiveFullCircleContribution (κ r ε : ℝ) : ℝ :=
  (2 * Real.pi) * adaptiveTubeNormalContribution κ r ε

theorem measurableSet_adaptiveSquaredRadiusNormalSet (r ε : ℝ) :
    MeasurableSet (adaptiveSquaredRadiusNormalSet r ε) := by
  have hlinear : Measurable (fun u : ℝ => r + ε * u) := by fun_prop
  have hsquared : Measurable (fun u : ℝ =>
      |(r + ε * u) ^ 2 - r ^ 2|) := by fun_prop
  exact (measurableSet_le measurable_const hlinear).inter
    (measurableSet_le hsquared measurable_const)

/-- At `kappa=pi`, distance in squared radius from an integer caustic is a
lower bound for the absolute half-angle cosine throughout the half-spacing
tube.  The statement is uniform in the integer phase. -/
theorem abs_radius_sub_caustic_le_abs_cos_halfAngle
    {R : ℝ} (n : ℤ)
    (hnear : |R - integerCausticRadiusSq Real.pi n| ≤ 1 / 2) :
    |R - integerCausticRadiusSq Real.pi n| ≤
      |Real.cos (affineProfile Real.pi R / 2)| := by
  let d := R - integerCausticRadiusSq Real.pi n
  have hd : |Real.pi / 2 * d| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
    have := mul_le_mul_of_nonneg_left hnear (show 0 ≤ Real.pi / 2 by positivity)
    nlinarith [Real.pi_pos]
  have hsin := Real.mul_abs_le_abs_sin hd
  have hphase : affineProfile Real.pi R / 2 =
      (Real.pi / 2 * d + Real.pi / 2) + (n : ℝ) * Real.pi := by
    have hzero := halfAngle_phase_sub_zero Real.pi_ne_zero R n
    dsimp [d, halfAngleZero] at hzero ⊢
    linarith
  rw [hphase, Real.cos_add_int_mul_pi, Real.cos_add_pi_div_two]
  have hzpow : |((-1 : ℝ) ^ n)| = 1 := by
    rw [abs_zpow]
    norm_num
  rw [abs_mul, abs_neg, hzpow, one_mul]
  have hpi : |Real.pi / 2| = Real.pi / 2 := abs_of_pos (by positivity)
  rw [abs_mul, hpi] at hsin
  have hcoefficient : 2 / Real.pi * (Real.pi / 2 * |d|) = |d| := by
    field_simp [Real.pi_ne_zero]
  rw [hcoefficient] at hsin
  simpa [d] using hsin

/-- Exact phase-uniform normal coercivity on every adaptive physical tube.
The lower bound improves with the fourth power of the circle radius and is
independent of any proof-selected tube width. -/
theorem adaptive_rescaledCentre_energy_lower
    {r ε u : ℝ} {n : ℤ} (hr : 1 ≤ r)
    (hradius : r ^ 2 = integerCausticRadiusSq Real.pi n)
    (hε : ε ∈ Ioc (0 : ℝ) (1 / 2))
    (hW : midpointAdaptiveSquaredRadiusWidth ε ≤ 1 / 2)
    (hu : u ∈ adaptiveSquaredRadiusNormalSet r ε) :
    r ^ 4 * u ^ 2 / 4 ≤
      radiusSquared
        (rescaledActualMidpointTubeCentre Real.pi r ε 0 u) := by
  let q := r + ε * u
  let Q := q ^ 2
  let d := Q - r ^ 2
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hq0 : 0 ≤ q := by simpa [adaptiveSquaredRadiusNormalSet, q] using hu.1
  have hdW : |d| ≤ midpointAdaptiveSquaredRadiusWidth ε := by
    simpa [adaptiveSquaredRadiusNormalSet, q, Q, d] using hu.2
  have hdHalf : |d| ≤ 1 / 2 := hdW.trans hW
  have hQLower : r ^ 2 / 2 ≤ Q := by
    have hdLower := (abs_le.mp hdHalf).1
    have hrSq : 1 ≤ r ^ 2 := by nlinarith
    dsimp [d] at hdLower
    linarith
  have hqrLower : r ≤ q + r := by linarith
  have hqr0 : 0 ≤ q + r := (by linarith : 0 ≤ r).trans hqrLower
  have hdFactor : d = ε * u * (q + r) := by
    dsimp [d, Q, q]
    ring
  have hdSqLower : ε ^ 2 * u ^ 2 * r ^ 2 ≤ d ^ 2 := by
    have habs : ε * |u| * r ≤ |d| := by
      rw [hdFactor, abs_mul, abs_mul, abs_of_pos hε.1,
        abs_of_nonneg hqr0]
      gcongr
      exact mul_nonneg hε.1.le (abs_nonneg u)
    have hleft0 : 0 ≤ ε * |u| * r := by
      exact mul_nonneg (mul_nonneg hε.1.le (abs_nonneg u)) (by linarith)
    have hsquare := (sq_le_sq₀ hleft0 (abs_nonneg d)).2 habs
    rw [sq_abs] at hsquare
    calc
      ε ^ 2 * u ^ 2 * r ^ 2 = (ε * |u| * r) ^ 2 := by
        rw [← sq_abs u]
        ring
      _ ≤ d ^ 2 := hsquare
  have hcos := abs_radius_sub_caustic_le_abs_cos_halfAngle
    (R := Q) n (by simpa [d, hradius] using hdHalf)
  have hcosSq : d ^ 2 ≤
      Real.cos (affineProfile Real.pi Q / 2) ^ 2 := by
    have := (sq_le_sq₀ (abs_nonneg d)
      (abs_nonneg (Real.cos (affineProfile Real.pi Q / 2)))).2
      (by simpa [d, hradius] using hcos)
    simpa only [sq_abs] using this
  have hsqrtLower : (1 / 2 : ℝ) ≤ Real.sqrt (1 - ε ^ 2) := by
    have hεUpper : ε ≤ 1 / 2 := hε.2
    have hεSq : ε ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      (sq_le_sq₀ hε.1.le (by norm_num)).2 hεUpper
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hcoefficient : (1 / 2 : ℝ) ≤
      4 * contractedIdentityCoefficient (ε ^ 2) (1 / 2 : ℝ) *
        (1 / 2 : ℝ) := by
    convert hsqrtLower using 1
    simp [contractedIdentityCoefficient, ouRetainedScale]
    ring
  have hactualEnergy : ε ^ 2 * r ^ 4 * u ^ 2 / 4 ≤
      radiusSquared
        (actualMidpointTubeCentre Real.pi r ε 0 u) := by
    have hgeom := radiusSquared_ouContractedInterpolation_eq_gap_add_halfAngle
      Real.pi (ε ^ 2) (1 / 2 : ℝ) (q, 0)
    have hQ : radiusSquared (q, (0 : ℝ)) = Q := by
      simp [radiusSquared, Q]
    have hactual : actualMidpointTubeCentre Real.pi r ε 0 u =
        ouContractedInterpolation Real.pi (ε ^ 2) (1 / 2 : ℝ) (q, 0) := by
      simp [actualMidpointTubeCentre, causticTubeCoordinate, q]
    rw [hactual, hgeom, hQ]
    have hgap : 0 ≤
        (contractedIdentityCoefficient (ε ^ 2) (1 / 2 : ℝ) -
          (1 / 2 : ℝ)) ^ 2 := sq_nonneg _
    have hphase : d ^ 2 * Q / 2 ≤
        4 * contractedIdentityCoefficient (ε ^ 2) (1 / 2 : ℝ) *
          (1 / 2 : ℝ) *
          Real.cos (affineProfile Real.pi Q / 2) ^ 2 * Q := by
      have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
      calc
        d ^ 2 * Q / 2 = (1 / 2 : ℝ) * d ^ 2 * Q := by ring
        _ ≤ (4 * contractedIdentityCoefficient (ε ^ 2) (1 / 2 : ℝ) *
            (1 / 2 : ℝ)) *
              Real.cos (affineProfile Real.pi Q / 2) ^ 2 * Q := by
          gcongr
        _ = _ := by ring
    have hnormal : ε ^ 2 * r ^ 4 * u ^ 2 / 4 ≤ d ^ 2 * Q / 2 := by
      calc
        ε ^ 2 * r ^ 4 * u ^ 2 / 4 =
            (ε ^ 2 * u ^ 2 * r ^ 2) * (r ^ 2 / 2) / 2 := by ring
        _ ≤ d ^ 2 * Q / 2 := by gcongr
    calc
      ε ^ 2 * r ^ 4 * u ^ 2 / 4 ≤ d ^ 2 * Q / 2 := hnormal
      _ ≤ 4 * contractedIdentityCoefficient (ε ^ 2) (1 / 2 : ℝ) *
          (1 / 2 : ℝ) *
          Real.cos (affineProfile Real.pi Q / 2) ^ 2 * Q := hphase
      _ ≤ ((contractedIdentityCoefficient (ε ^ 2) (1 / 2 : ℝ) -
            (1 / 2 : ℝ)) ^ 2 +
          4 * contractedIdentityCoefficient (ε ^ 2) (1 / 2 : ℝ) *
            (1 / 2 : ℝ) *
            Real.cos (affineProfile Real.pi Q / 2) ^ 2) * Q := by
        have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
        nlinarith [mul_nonneg hgap hQ0]
  rw [rescaledActualMidpointTubeCentre,
    radiusSquared_smul]
  have hεne : ε ≠ 0 := ne_of_gt hε.1
  have hscale : ε⁻¹ ^ 2 *
      (ε ^ 2 * r ^ 4 * u ^ 2 / 4) = r ^ 4 * u ^ 2 / 4 := by
    field_simp [hεne]
  rw [← hscale]
  exact mul_le_mul_of_nonneg_left hactualEnergy (sq_nonneg ε⁻¹)

theorem adaptive_normalSet_implies_halfRadius
    {r ε u : ℝ} (hr : 1 ≤ r)
    (hW : midpointAdaptiveSquaredRadiusWidth ε ≤ 1 / 2)
    (hu : u ∈ adaptiveSquaredRadiusNormalSet r ε) :
    |ε * u| ≤ r / 2 := by
  let q := r + ε * u
  have hr0 : 0 ≤ r := by linarith
  have hq0 : 0 ≤ q := by simpa [adaptiveSquaredRadiusNormalSet, q] using hu.1
  have hraw : |q ^ 2 - r ^ 2| ≤ midpointAdaptiveSquaredRadiusWidth ε := by
    simpa [adaptiveSquaredRadiusNormalSet, q] using hu.2
  have hnear : |q ^ 2 - r ^ 2| ≤ 1 / 2 := hraw.trans hW
  have hrSq : 1 ≤ r ^ 2 := by nlinarith
  have hqLower : r / 2 ≤ q := by
    by_contra hnot
    have hlt : q < r / 2 := lt_of_not_ge hnot
    have hqSq : q ^ 2 < r ^ 2 / 4 := by nlinarith
    have habsLower := neg_le_of_abs_le hnear
    nlinarith
  have hqUpper : q ≤ 3 * r / 2 := by
    by_contra hnot
    have hlt : 3 * r / 2 < q := lt_of_not_ge hnot
    have hqSq : 9 * r ^ 2 / 4 < q ^ 2 := by nlinarith
    have habsUpper := le_of_abs_le hnear
    nlinarith
  rw [abs_le]
  constructor <;> dsimp [q] at hqLower hqUpper <;> linarith

/-- The adaptive normal fibre is controlled by the same summable
radius-only envelope used by the fixed physical series.  This is the key
uniform estimate: its constants do not contain the selected width. -/
theorem norm_adaptiveTubeNormalIntegrand_le_prelimitMajorant
    {r ε u : ℝ} {n : ℤ} (hr : 1 ≤ r)
    (hradius : r ^ 2 = integerCausticRadiusSq Real.pi n)
    (hε : ε ∈ Ioc (0 : ℝ) (1 / 2))
    (hW : midpointAdaptiveSquaredRadiusWidth ε ≤ 1 / 2) :
    ‖adaptiveTubeNormalIntegrand Real.pi r ε u‖ ≤
      oneCirclePrelimitMajorant Real.pi r (r / 2) u := by
  by_cases hu : u ∈ adaptiveSquaredRadiusNormalSet r ε
  · rw [adaptiveTubeNormalIntegrand, Set.indicator_of_mem hu]
    let z := rescaledActualMidpointTubeCentre Real.pi r ε 0 u
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
    have hhalf := adaptive_normalSet_implies_halfRadius hr hW hu
    have hsource := sourceGaussianTubeFactor_le_on_halfRadiusTube
      hr0 (le_refl (r / 2)) hhalf
    have hsource0 := sourceGaussianTubeFactor_nonneg r (ε * u)
    have henergy := adaptive_rescaledCentre_energy_lower
      hr hradius hε hW hu
    have hpiSq : Real.pi ^ 2 ≤ 16 := by
      have hpi := Real.pi_lt_four.le
      nlinarith [Real.pi_pos, sq_nonneg (4 - Real.pi)]
    have hslopeCoefficient :
        oneCircleNormalSlope Real.pi r ^ 2 / 2 ≤ r ^ 4 / 2 := by
      unfold oneCircleNormalSlope
      rw [abs_of_pos Real.pi_pos]
      have hrSq0 : 0 ≤ r ^ 4 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hpiSq hrSq0]
    have hexponent :
        -2 * radiusSquared z ≤
          -(oneCircleNormalSlope Real.pi r ^ 2 / 2) * u ^ 2 := by
      have huSq0 : 0 ≤ u ^ 2 := sq_nonneg u
      have hscaled :
          (oneCircleNormalSlope Real.pi r ^ 2 / 2) * u ^ 2 ≤
            (r ^ 4 / 2) * u ^ 2 :=
        mul_le_mul_of_nonneg_right hslopeCoefficient huSq0
      dsimp [z] at henergy ⊢
      nlinarith
    have hexpTail : Real.exp (-2 * radiusSquared z) ≤
        Real.exp (-(oneCircleNormalSlope Real.pi r ^ 2 / 2) * u ^ 2) :=
      Real.exp_le_exp.mpr hexponent
    have hexpEnvelope : Real.exp (-2 * radiusSquared z) ≤
        oneCirclePrelimitNormalEnvelope Real.pi r (r / 2) u := by
      unfold oneCirclePrelimitNormalEnvelope
      have hindicator : 0 ≤
          (Icc (-(2 * (r + r / 2) /
              oneCircleNormalSlope Real.pi r))
            (2 * (r + r / 2) /
              oneCircleNormalSlope Real.pi r)).indicator
            (fun _ : ℝ => (1 : ℝ)) u :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) u
      exact hexpTail.trans (le_add_of_nonneg_left hindicator)
    rw [rescaledOneCircleLikelihoodIntegrand_eq_profile (ne_of_gt hε.1)]
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by positivity) hsource0)]
    unfold oneCirclePrelimitMajorant
    calc
      (2 / Real.pi) * Real.exp (-2 * radiusSquared z) *
          sourceGaussianTubeFactor r (ε * u) ≤
        (2 / Real.pi) * Real.exp (-2 * radiusSquared z) *
          ((2 * Real.pi)⁻¹ *
            (Real.exp (-(r ^ 2) / 8) * (3 * r / 2))) := by
          gcongr
      _ ≤ ((2 / Real.pi) * (2 * Real.pi)⁻¹ *
          (Real.exp (-(r ^ 2) / 8) * (3 * r / 2))) *
          oneCirclePrelimitNormalEnvelope Real.pi r (r / 2) u := by
        have hprefactor :
            0 ≤ (2 / Real.pi) * (2 * Real.pi)⁻¹ *
              (Real.exp (-(r ^ 2) / 8) * (3 * r / 2)) := by
          positivity
        calc
          (2 / Real.pi) * Real.exp (-2 * radiusSquared z) *
              ((2 * Real.pi)⁻¹ *
                (Real.exp (-(r ^ 2) / 8) * (3 * r / 2))) =
            ((2 / Real.pi) * (2 * Real.pi)⁻¹ *
              (Real.exp (-(r ^ 2) / 8) * (3 * r / 2))) *
              Real.exp (-2 * radiusSquared z) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hexpEnvelope hprefactor
  · rw [adaptiveTubeNormalIntegrand, Set.indicator_of_notMem hu, norm_zero]
    unfold oneCirclePrelimitMajorant
    exact mul_nonneg (by positivity)
      (oneCirclePrelimitNormalEnvelope_nonneg Real.pi r (r / 2) u)

theorem sqrt_neg_log_tendsto_atTop :
    Tendsto (fun ε : ℝ => Real.sqrt (-Real.log ε))
      (𝓝[>] 0) atTop := by
  exact Real.tendsto_sqrt_atTop.comp
    (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)

/-- The adaptive normal window exhausts the whole rescaled normal line.  The
proof uses the explicit width formula; it is not a hypothesis about selected
tube radii. -/
theorem eventually_mem_adaptiveSquaredRadiusNormalSet
    {r : ℝ} (hr : 0 < r) (u : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, u ∈ adaptiveSquaredRadiusNormalSet r ε := by
  let C := |u| * (2 * r + 1)
  have hq : Tendsto (fun ε : ℝ => r + ε * u) (𝓝[>] 0) (𝓝 r) := by
    have hε0 : Tendsto (fun ε : ℝ => ε * u) (𝓝[>] 0) (𝓝 0) := by
      simpa using
        ((tendsto_id.mono_left
          (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)).mul_const u)
    simpa using tendsto_const_nhds.add hε0
  have hqpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 ≤ r + ε * u :=
    hq.eventually (Ici_mem_nhds hr)
  have hsmallT : Tendsto (fun ε : ℝ => ε * u) (𝓝[>] 0) (𝓝 0) := by
    simpa using
      ((tendsto_id.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)).mul_const u)
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, |ε * u| ≤ 1 := by
    have hmem := hsmallT.eventually
      (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num)
        (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [hmem] with ε hε
    exact abs_le.mpr hε
  have hlargeT : Tendsto
      (fun ε : ℝ => 6 * Real.sqrt (-Real.log ε))
      (𝓝[>] 0) atTop :=
    sqrt_neg_log_tendsto_atTop.const_mul_atTop (by norm_num)
  have hlarge : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      C ≤ 6 * Real.sqrt (-Real.log ε) :=
    hlargeT.eventually (eventually_ge_atTop C)
  filter_upwards [self_mem_nhdsWithin, hqpos, hsmall, hlarge]
    with ε hε hq0 hεsmall hεlarge
  constructor
  · exact hq0
  · have hr0 : 0 ≤ r := hr.le
    have hlinear : |2 * r + ε * u| ≤ 2 * r + 1 := by
      calc
        |2 * r + ε * u| ≤ |2 * r| + |ε * u| := abs_add_le _ _
        _ ≤ 2 * r + 1 := by
          rw [abs_of_nonneg (by positivity : 0 ≤ 2 * r)]
          linarith
    have hC0 : 0 ≤ C := by dsimp [C]; positivity
    have habsFactor :
        |(r + ε * u) ^ 2 - r ^ 2| =
          ε * |u| * |2 * r + ε * u| := by
      rw [show (r + ε * u) ^ 2 - r ^ 2 =
        ε * u * (2 * r + ε * u) by ring]
      rw [abs_mul, abs_mul, abs_of_pos hε]
    rw [habsFactor]
    unfold midpointAdaptiveSquaredRadiusWidth midpointLowEnergyScale
      causticEnergyWideningWidth
    calc
      ε * |u| * |2 * r + ε * u| ≤ ε * C := by
        have hmul := mul_le_mul_of_nonneg_left hlinear
          (mul_nonneg hε.le (abs_nonneg u))
        simpa [C, mul_assoc] using hmul
      _ ≤ ε * (6 * Real.sqrt (-Real.log ε)) :=
        mul_le_mul_of_nonneg_left hεlarge hε.le
      _ = 6 * (ε * Real.sqrt (-Real.log ε)) := by ring

theorem midpointAdaptiveSquaredRadiusWidth_tendsto_zero :
    Tendsto midpointAdaptiveSquaredRadiusWidth (𝓝[>] 0) (𝓝 0) := by
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp
    midpointLowEnergyScale_sq_tendsto_zero
  have hscale : Tendsto midpointLowEnergyScale (𝓝[>] 0) (𝓝 0) := by
    have hsqrt' : Tendsto
        (fun ε : ℝ => Real.sqrt (midpointLowEnergyScale ε ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
      have heq :
          (fun ε : ℝ => Real.sqrt (midpointLowEnergyScale ε ^ 2)) =ᶠ[𝓝[>] 0]
            ((fun x : ℝ => Real.sqrt x) ∘
              fun ε : ℝ => midpointLowEnergyScale ε ^ 2) :=
        Filter.Eventually.of_forall fun _ε => rfl
      have hsqrt'' := hsqrt.congr' heq.symm
      simpa only [Real.sqrt_zero] using hsqrt''
    apply hsqrt'.congr'
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
      with ε hε
    rw [Real.sqrt_sq_eq_abs,
      abs_of_nonneg (le_of_lt
        (midpointLowEnergyScale_pos hε.1
          (lt_of_le_of_lt hε.2 (by norm_num))))]
  change Tendsto (fun ε : ℝ => 6 * midpointLowEnergyScale ε)
    (𝓝[>] 0) (𝓝 0)
  simpa using
    (tendsto_const_nhds.mul hscale :
      Tendsto (fun ε : ℝ => 6 * midpointLowEnergyScale ε)
        (𝓝[>] 0) (𝓝 (6 * 0)))

theorem adaptiveTubeNormalIntegrand_tendsto
    {r : ℝ} (hr : 0 < r)
    (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet Real.pi) (u : ℝ) :
    Tendsto (fun ε : ℝ => adaptiveTubeNormalIntegrand Real.pi r ε u)
      (𝓝[>] 0) (𝓝 (oneCircleNormalLimitProfile Real.pi r u)) := by
  have hbase := rescaledOneCircleLikelihoodIntegrand_tendsto
    hr hradius (0, u)
  apply hbase.congr'
  filter_upwards [eventually_mem_adaptiveSquaredRadiusNormalSet hr u]
    with ε hε
  rw [adaptiveTubeNormalIntegrand, Set.indicator_of_mem hε]

/-- Each adaptive circle has the same normal limit as its fixed physical
tube.  The cutoff tends to infinity because of the explicit logarithmic
schedule, and domination uses the phase-uniform envelope proved above. -/
theorem adaptiveTubeNormalContribution_tendsto
    {r : ℝ} {n : ℤ} (hr : 1 ≤ r)
    (hradius : r ^ 2 = integerCausticRadiusSq Real.pi n) :
    Tendsto (fun ε : ℝ => adaptiveTubeNormalContribution Real.pi r ε)
      (𝓝[>] 0) (𝓝 (oneCircleFullNormalCoefficient Real.pi r)) := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hradiusSet : r ^ 2 ∈ midpointCausticRadiusSqSet Real.pi := by
    apply (mem_midpointCausticRadiusSqSet_iff Real.pi_ne_zero).2
    refine ⟨?_, n, ?_⟩
    · positivity
    · exact hradius
  have hW : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      midpointAdaptiveSquaredRadiusWidth ε ≤ 1 / 2 :=
    midpointAdaptiveSquaredRadiusWidth_tendsto_zero.eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hmeas : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      AEStronglyMeasurable
        (adaptiveTubeNormalIntegrand Real.pi r ε) volume := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ((continuous_rescaledOneCircleLikelihoodIntegrand_of_ne
      (ne_of_gt hε) Real.pi r).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable.indicator
          (measurableSet_adaptiveSquaredRadiusNormalSet r ε)
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ᵐ u ∂volume,
        ‖adaptiveTubeNormalIntegrand Real.pi r ε u‖ ≤
          oneCirclePrelimitMajorant Real.pi r (r / 2) u := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num), hW]
      with ε hε hwidth
    exact Filter.Eventually.of_forall fun u =>
      norm_adaptiveTubeNormalIntegrand_le_prelimitMajorant
        hr hradius hε hwidth
  have hintegrable :
      Integrable (oneCirclePrelimitMajorant Real.pi r (r / 2)) volume :=
    integrable_oneCirclePrelimitMajorant Real.pi_ne_zero hr0
  have hpointwise : ∀ᵐ u ∂volume,
      Tendsto (fun ε : ℝ => adaptiveTubeNormalIntegrand Real.pi r ε u)
        (𝓝[>] 0) (𝓝 (oneCircleNormalLimitProfile Real.pi r u)) :=
    Filter.Eventually.of_forall
      (adaptiveTubeNormalIntegrand_tendsto hr0 hradiusSet)
  have hdom := tendsto_integral_filter_of_dominated_convergence
    (oneCirclePrelimitMajorant Real.pi r (r / 2)) hmeas hbound
      hintegrable hpointwise
  rw [integral_oneCircleNormalLimitProfile] at hdom
  simpa [adaptiveTubeNormalContribution] using hdom

theorem adaptiveFullCircleContribution_tendsto
    {r : ℝ} {n : ℤ} (hr : 1 ≤ r)
    (hradius : r ^ 2 = integerCausticRadiusSq Real.pi n) :
    Tendsto (fun ε : ℝ => adaptiveFullCircleContribution Real.pi r ε)
      (𝓝[>] 0) (𝓝 (oneCircleFullTubeCoefficient Real.pi r)) := by
  simpa [adaptiveFullCircleContribution, oneCircleFullTubeCoefficient] using
    (tendsto_const_nhds.mul
      (adaptiveTubeNormalContribution_tendsto hr hradius))

/-- The integrated adaptive circle is bounded by the existing summable
full-phase majorant for every radius in the infinite positive tail. -/
theorem norm_adaptiveFullCircleContribution_le
    {r ε : ℝ} {n : ℤ} (hr2 : 2 ≤ r)
    (hradius : r ^ 2 = integerCausticRadiusSq Real.pi n)
    (hε : ε ∈ Ioc (0 : ℝ) (1 / 2))
    (hW : midpointAdaptiveSquaredRadiusWidth ε ≤ 1 / 2) :
    ‖adaptiveFullCircleContribution Real.pi r ε‖ ≤
      oneCircleFullPhaseMajorant Real.pi r := by
  have hr : 1 ≤ r := le_trans (by norm_num) hr2
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hintegrable :
      Integrable (oneCirclePrelimitMajorant Real.pi r (r / 2)) volume :=
    integrable_oneCirclePrelimitMajorant Real.pi_ne_zero hr0
  have hnormal : ‖adaptiveTubeNormalContribution Real.pi r ε‖ ≤
      ∫ u : ℝ, oneCirclePrelimitMajorant Real.pi r (r / 2) u ∂volume := by
    unfold adaptiveTubeNormalContribution
    apply MeasureTheory.norm_integral_le_of_norm_le hintegrable
    exact Filter.Eventually.of_forall fun u =>
      norm_adaptiveTubeNormalIntegrand_le_prelimitMajorant
        hr hradius hε hW
  have hintegral := integral_oneCirclePrelimitMajorant_le
    Real.pi_ne_zero hr0 hr2 (by linarith : 0 ≤ r / 2)
      (le_refl (r / 2))
  unfold adaptiveFullCircleContribution
  calc
    ‖(2 * Real.pi) * adaptiveTubeNormalContribution Real.pi r ε‖ =
        (2 * Real.pi) *
          ‖adaptiveTubeNormalContribution Real.pi r ε‖ := by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      simp [Real.norm_eq_abs]
    _ ≤ (2 * Real.pi) *
        (∫ u : ℝ, oneCirclePrelimitMajorant Real.pi r (r / 2) u
          ∂volume) := by gcongr
    _ ≤ (2 * Real.pi) * oneCircleNormalPhaseMajorant Real.pi r := by
      gcongr
    _ = oneCircleFullPhaseMajorant Real.pi r := rfl

/-- Guarded adaptive contribution for one integer phase. -/
def adaptivePhysicalIntegerCircleContribution (n : ℤ) (ε : ℝ) : ℝ :=
  let R := integerCausticRadiusSq Real.pi n
  if 0 < R then adaptiveFullCircleContribution Real.pi (Real.sqrt R) ε
  else 0

/-- The actual adaptive integer-phase series. -/
def adaptivePhysicalIntegerCircleSeries (ε : ℝ) : ℝ :=
  ∑' n : ℤ, adaptivePhysicalIntegerCircleContribution n ε

private theorem integerCausticRadiusSq_pi (n : ℤ) :
    integerCausticRadiusSq Real.pi n = 5 + 2 * (n : ℝ) := by
  unfold integerCausticRadiusSq
  field_simp [Real.pi_ne_zero]
  ring

theorem one_le_sqrt_integerCausticRadiusSq_pi
    {n : ℤ} (hR : 0 < integerCausticRadiusSq Real.pi n) :
    1 ≤ Real.sqrt (integerCausticRadiusSq Real.pi n) := by
  have hn : (-2 : ℤ) ≤ n := by
    by_contra hnot
    have hn' : n ≤ -3 := by omega
    have hnReal : (n : ℝ) ≤ -3 := by exact_mod_cast hn'
    rw [integerCausticRadiusSq_pi] at hR
    linarith
  have hnReal : (-2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hR1 : 1 ≤ integerCausticRadiusSq Real.pi n := by
    rw [integerCausticRadiusSq_pi]
    linarith
  exact Real.le_sqrt_of_sq_le (by simpa using hR1)

theorem adaptivePhysicalIntegerCircleContribution_tendsto
    {n : ℤ} (hR : 0 < integerCausticRadiusSq Real.pi n) :
    Tendsto (adaptivePhysicalIntegerCircleContribution n)
      (𝓝[>] 0)
      (𝓝 (oneCircleFullTubeCoefficient Real.pi
        (Real.sqrt (integerCausticRadiusSq Real.pi n)))) := by
  let r := Real.sqrt (integerCausticRadiusSq Real.pi n)
  have hr : 1 ≤ r := one_le_sqrt_integerCausticRadiusSq_pi hR
  have hradius : r ^ 2 = integerCausticRadiusSq Real.pi n := by
    exact Real.sq_sqrt hR.le
  have hlim := adaptiveFullCircleContribution_tendsto hr hradius
  apply hlim.congr'
  filter_upwards with ε
  simp [adaptivePhysicalIntegerCircleContribution, hR, r]

theorem adaptivePhysicalIntegerCircleContribution_ofNat_tendsto
    (n : ℕ) :
    Tendsto (fun ε : ℝ =>
      adaptivePhysicalIntegerCircleContribution (n : ℤ) ε)
      (𝓝[>] 0)
      (𝓝 (oneCircleFullTubeCoefficient Real.pi
        (Real.sqrt (positiveCausticRadiusSq Real.pi n)))) := by
  have hR : 0 < positiveCausticRadiusSq Real.pi n := by
    linarith [positiveCausticRadiusSq_ge_four Real.pi_pos n]
  simpa [integerCausticRadiusSq_ofNat] using
    (adaptivePhysicalIntegerCircleContribution_tendsto
      (n := (n : ℤ)) (by simpa [integerCausticRadiusSq_ofNat] using hR))

theorem norm_adaptivePhysicalIntegerCircleContribution_ofNat_le
    (n : ℕ) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 2))
    (hW : midpointAdaptiveSquaredRadiusWidth ε ≤ 1 / 2) :
    ‖adaptivePhysicalIntegerCircleContribution (n : ℤ) ε‖ ≤
      physicalCircleFullPhaseMajorant Real.pi (n : ℤ) := by
  let R := positiveCausticRadiusSq Real.pi n
  let r := Real.sqrt R
  have hR : 0 < R := by
    dsimp [R]
    linarith [positiveCausticRadiusSq_ge_four Real.pi_pos n]
  have hr2 : 2 ≤ r := by
    apply Real.le_sqrt_of_sq_le
    dsimp [R]
    nlinarith [positiveCausticRadiusSq_ge_four Real.pi_pos n]
  have hradius : r ^ 2 = integerCausticRadiusSq Real.pi (n : ℤ) := by
    rw [integerCausticRadiusSq_ofNat]
    exact Real.sq_sqrt hR.le
  have hbound := norm_adaptiveFullCircleContribution_le
    hr2 hradius hε hW
  rw [adaptivePhysicalIntegerCircleContribution]
  simp only [integerCausticRadiusSq_ofNat, hR, ↓reduceIte, R]
  rw [physicalCircleFullPhaseMajorant_ofNat Real.pi_pos]
  exact hbound

theorem adaptivePositiveIntegerCircleSeries_tendsto :
    Tendsto
      (fun ε : ℝ => ∑' n : ℕ,
        adaptivePhysicalIntegerCircleContribution (n : ℤ) ε)
      (𝓝[>] 0)
      (𝓝 (∑' n : ℕ, oneCircleFullTubeCoefficient Real.pi
        (Real.sqrt (positiveCausticRadiusSq Real.pi n)))) := by
  have hbound : Summable (fun n : ℕ =>
      physicalCircleFullPhaseMajorant Real.pi (n : ℤ)) :=
    summable_physicalCircleFullPhaseMajorant_ofNat Real.pi_pos
  have hbranch := adaptivePhysicalIntegerCircleContribution_ofNat_tendsto
  have hW : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      midpointAdaptiveSquaredRadiusWidth ε ≤ 1 / 2 :=
    midpointAdaptiveSquaredRadiusWidth_tendsto_zero.eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hdom : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ n : ℕ,
      ‖adaptivePhysicalIntegerCircleContribution (n : ℤ) ε‖ ≤
        physicalCircleFullPhaseMajorant Real.pi (n : ℤ) := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num), hW]
      with ε hε hwidth
    exact fun n => norm_adaptivePhysicalIntegerCircleContribution_ofNat_le
      n hε hwidth
  exact tendsto_tsum_of_dominated_convergence hbound hbranch hdom

private theorem nonphysical_negSucc_of_two_le
    {n : ℕ} (hn : 2 ≤ n) :
    ¬ 0 < integerCausticRadiusSq Real.pi (-((n + 1 : ℕ) : ℤ)) := by
  rw [integerCausticRadiusSq_pi]
  have hnReal : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast
  linarith

private theorem adaptive_negSuccContribution_eq_zero_of_two_le
    {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) :
    adaptivePhysicalIntegerCircleContribution (-((n + 1 : ℕ) : ℤ)) ε = 0 := by
  have hnon := nonphysical_negSucc_of_two_le hn
  unfold adaptivePhysicalIntegerCircleContribution
  rw [if_neg hnon]

private theorem physical_negSuccContribution_eq_zero_of_two_le
    {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) :
    physicalIntegerCircleTubeContribution Real.pi Real.pi_pos
        (-((n + 1 : ℕ) : ℤ)) ε = 0 := by
  have hnon := nonphysical_negSucc_of_two_le hn
  unfold physicalIntegerCircleTubeContribution
  rw [if_neg hnon]

def adaptiveNegativeIntegerCircleSeries (ε : ℝ) : ℝ :=
  ∑' n : ℕ,
    adaptivePhysicalIntegerCircleContribution (-((n + 1 : ℕ) : ℤ)) ε

def physicalNegativeIntegerCircleSeries (ε : ℝ) : ℝ :=
  ∑' n : ℕ,
    physicalIntegerCircleTubeContribution Real.pi Real.pi_pos
      (-((n + 1 : ℕ) : ℤ)) ε

def negativeIntegerCircleLimit : ℝ :=
  ∑ n ∈ Finset.range 2,
    oneCircleFullTubeCoefficient Real.pi
      (Real.sqrt (integerCausticRadiusSq Real.pi (-((n + 1 : ℕ) : ℤ))))

theorem adaptiveNegativeIntegerCircleSeries_eq_sum (ε : ℝ) :
    adaptiveNegativeIntegerCircleSeries ε =
      ∑ n ∈ Finset.range 2,
        adaptivePhysicalIntegerCircleContribution (-((n + 1 : ℕ) : ℤ)) ε := by
  unfold adaptiveNegativeIntegerCircleSeries
  rw [tsum_eq_sum]
  intro n hn
  exact adaptive_negSuccContribution_eq_zero_of_two_le
    (Nat.le_of_not_gt (by simpa using hn)) ε

theorem physicalNegativeIntegerCircleSeries_eq_sum (ε : ℝ) :
    physicalNegativeIntegerCircleSeries ε =
      ∑ n ∈ Finset.range 2,
        physicalIntegerCircleTubeContribution Real.pi Real.pi_pos
          (-((n + 1 : ℕ) : ℤ)) ε := by
  unfold physicalNegativeIntegerCircleSeries
  rw [tsum_eq_sum]
  intro n hn
  exact physical_negSuccContribution_eq_zero_of_two_le
    (Nat.le_of_not_gt (by simpa using hn)) ε

private theorem negSucc_radius_pos_of_mem_range_two
    {n : ℕ} (hn : n ∈ Finset.range 2) :
    0 < integerCausticRadiusSq Real.pi (-((n + 1 : ℕ) : ℤ)) := by
  have hnlt : n < 2 := Finset.mem_range.mp hn
  interval_cases n <;> norm_num [integerCausticRadiusSq_pi]

theorem adaptiveNegativeIntegerCircleSeries_tendsto :
    Tendsto adaptiveNegativeIntegerCircleSeries (𝓝[>] 0)
      (𝓝 negativeIntegerCircleLimit) := by
  rw [show adaptiveNegativeIntegerCircleSeries = fun ε : ℝ =>
      ∑ n ∈ Finset.range 2,
        adaptivePhysicalIntegerCircleContribution
          (-((n + 1 : ℕ) : ℤ)) ε by
    funext ε
    exact adaptiveNegativeIntegerCircleSeries_eq_sum ε]
  unfold negativeIntegerCircleLimit
  apply tendsto_finsetSum
  intro n hn
  exact adaptivePhysicalIntegerCircleContribution_tendsto
    (negSucc_radius_pos_of_mem_range_two hn)

theorem physicalNegativeIntegerCircleSeries_tendsto :
    Tendsto physicalNegativeIntegerCircleSeries (𝓝[>] 0)
      (𝓝 negativeIntegerCircleLimit) := by
  rw [show physicalNegativeIntegerCircleSeries = fun ε : ℝ =>
      ∑ n ∈ Finset.range 2,
        physicalIntegerCircleTubeContribution Real.pi Real.pi_pos
          (-((n + 1 : ℕ) : ℤ)) ε by
    funext ε
    exact physicalNegativeIntegerCircleSeries_eq_sum ε]
  unfold negativeIntegerCircleLimit
  apply tendsto_finsetSum
  intro n hn
  exact physicalIntegerCircleTubeContribution_tendsto Real.pi_pos _
    (negSucc_radius_pos_of_mem_range_two hn)

theorem physicalPositiveIntegerCircleSeries_tendsto :
    Tendsto
      (fun ε : ℝ => ∑' n : ℕ,
        physicalIntegerCircleTubeContribution Real.pi Real.pi_pos (n : ℤ) ε)
      (𝓝[>] 0)
      (𝓝 (∑' n : ℕ, oneCircleFullTubeCoefficient Real.pi
        (Real.sqrt (positiveCausticRadiusSq Real.pi n)))) := by
  apply (positiveCirclePhysicalTubeSeries_tendsto Real.pi_pos).congr'
  filter_upwards with ε
  apply tsum_congr
  intro n
  exact (physicalIntegerCircleTubeContribution_ofNat
    Real.pi_pos n ε).symm

def adaptiveDecomposedIntegerCircleSeries (ε : ℝ) : ℝ :=
  (∑' n : ℕ, adaptivePhysicalIntegerCircleContribution (n : ℤ) ε) +
    adaptiveNegativeIntegerCircleSeries ε

def physicalDecomposedIntegerCircleSeries (ε : ℝ) : ℝ :=
  (∑' n : ℕ,
    physicalIntegerCircleTubeContribution Real.pi Real.pi_pos (n : ℤ) ε) +
    physicalNegativeIntegerCircleSeries ε

def adaptiveIntegerCircleSeriesLimit : ℝ :=
  (∑' n : ℕ, oneCircleFullTubeCoefficient Real.pi
    (Real.sqrt (positiveCausticRadiusSq Real.pi n))) +
    negativeIntegerCircleLimit

theorem adaptiveDecomposedIntegerCircleSeries_tendsto :
    Tendsto adaptiveDecomposedIntegerCircleSeries (𝓝[>] 0)
      (𝓝 adaptiveIntegerCircleSeriesLimit) := by
  exact adaptivePositiveIntegerCircleSeries_tendsto.add
    adaptiveNegativeIntegerCircleSeries_tendsto

theorem physicalDecomposedIntegerCircleSeries_tendsto :
    Tendsto physicalDecomposedIntegerCircleSeries (𝓝[>] 0)
      (𝓝 adaptiveIntegerCircleSeriesLimit) := by
  exact physicalPositiveIntegerCircleSeries_tendsto.add
    physicalNegativeIntegerCircleSeries_tendsto

theorem summable_adaptivePhysicalIntegerCircleContribution_ofNat
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 2))
    (hW : midpointAdaptiveSquaredRadiusWidth ε ≤ 1 / 2) :
    Summable (fun n : ℕ =>
      adaptivePhysicalIntegerCircleContribution (n : ℤ) ε) := by
  apply Summable.of_norm_bounded
    (summable_physicalCircleFullPhaseMajorant_ofNat Real.pi_pos)
  intro n
  exact norm_adaptivePhysicalIntegerCircleContribution_ofNat_le n hε hW

theorem summable_adaptivePhysicalIntegerCircleContribution_negSucc
    (ε : ℝ) :
    Summable (fun n : ℕ =>
      adaptivePhysicalIntegerCircleContribution (-((n + 1 : ℕ) : ℤ)) ε) := by
  apply summable_of_hasFiniteSupport
  exact (Finset.finite_toSet (Finset.range 2)).subset fun n hnSupport => by
    by_contra hn
    exact hnSupport (adaptive_negSuccContribution_eq_zero_of_two_le
      (Nat.le_of_not_gt (by simpa using hn)) ε)

theorem summable_physicalIntegerCircleContribution_negSucc (ε : ℝ) :
    Summable (fun n : ℕ =>
      physicalIntegerCircleTubeContribution Real.pi Real.pi_pos
        (-((n + 1 : ℕ) : ℤ)) ε) := by
  apply summable_of_hasFiniteSupport
  exact (Finset.finite_toSet (Finset.range 2)).subset fun n hnSupport => by
    by_contra hn
    exact hnSupport (physical_negSuccContribution_eq_zero_of_two_le
      (Nat.le_of_not_gt (by simpa using hn)) ε)

theorem adaptivePhysicalIntegerCircleSeries_eq_decomposed
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 2))
    (hW : midpointAdaptiveSquaredRadiusWidth ε ≤ 1 / 2) :
    adaptivePhysicalIntegerCircleSeries ε =
      adaptiveDecomposedIntegerCircleSeries ε := by
  let f : ℤ → ℝ := fun n => adaptivePhysicalIntegerCircleContribution n ε
  have hpos : Summable (fun n : ℕ => f (n : ℤ)) :=
    summable_adaptivePhysicalIntegerCircleContribution_ofNat hε hW
  have hneg : Summable (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ))) :=
    summable_adaptivePhysicalIntegerCircleContribution_negSucc ε
  unfold adaptivePhysicalIntegerCircleSeries
    adaptiveDecomposedIntegerCircleSeries adaptiveNegativeIntegerCircleSeries
  change (∑' n : ℤ, f n) =
    (∑' n : ℕ, f (n : ℤ)) + ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))
  exact tsum_of_nat_of_neg_add_one hpos hneg

def selectedPhysicalIntegerCircleSeries (ε : ℝ) : ℝ :=
  ∑' n : ℤ,
    physicalIntegerCircleTubeContribution Real.pi Real.pi_pos n ε

theorem selectedPhysicalIntegerCircleSeries_eq_decomposed
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    selectedPhysicalIntegerCircleSeries ε =
      physicalDecomposedIntegerCircleSeries ε := by
  let f : ℤ → ℝ := fun n =>
    physicalIntegerCircleTubeContribution Real.pi Real.pi_pos n ε
  have hpos : Summable (fun n : ℕ => f (n : ℤ)) :=
    summable_physicalIntegerCircleTubeContribution_ofNat Real.pi_pos hε
  have hneg : Summable (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ))) :=
    summable_physicalIntegerCircleContribution_negSucc ε
  unfold selectedPhysicalIntegerCircleSeries
    physicalDecomposedIntegerCircleSeries physicalNegativeIntegerCircleSeries
  change (∑' n : ℤ, f n) =
    (∑' n : ℕ, f (n : ℤ)) + ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))
  exact tsum_of_nat_of_neg_add_one hpos hneg

theorem adaptivePhysicalIntegerCircleSeries_tendsto :
    Tendsto adaptivePhysicalIntegerCircleSeries (𝓝[>] 0)
      (𝓝 adaptiveIntegerCircleSeriesLimit) := by
  have hW : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      midpointAdaptiveSquaredRadiusWidth ε ≤ 1 / 2 :=
    midpointAdaptiveSquaredRadiusWidth_tendsto_zero.eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  apply adaptiveDecomposedIntegerCircleSeries_tendsto.congr'
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num), hW]
    with ε hε hwidth
  exact (adaptivePhysicalIntegerCircleSeries_eq_decomposed hε hwidth).symm

theorem selectedPhysicalIntegerCircleSeries_tendsto :
    Tendsto selectedPhysicalIntegerCircleSeries (𝓝[>] 0)
      (𝓝 adaptiveIntegerCircleSeriesLimit) := by
  apply physicalDecomposedIntegerCircleSeries_tendsto.congr'
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
    with ε hε
  exact (selectedPhysicalIntegerCircleSeries_eq_decomposed hε).symm

/-- Main series-alignment theorem.  The adaptive all-integer series and the
existing proof-selected physical series have vanishing difference.  The
proof combines the phase-uniform Tannery bound on the infinite positive tail
with an exact two-term negative prefix; it never asks the selected widths for
a uniform positive lower bound. -/
theorem adaptive_sub_selectedPhysicalIntegerCircleSeries_tendsto_zero :
    Tendsto (fun ε : ℝ =>
      adaptivePhysicalIntegerCircleSeries ε -
        selectedPhysicalIntegerCircleSeries ε)
      (𝓝[>] 0) (𝓝 0) := by
  simpa using adaptivePhysicalIntegerCircleSeries_tendsto.sub
    selectedPhysicalIntegerCircleSeries_tendsto

/-! ## Exact bridge to the actual adaptive source annuli -/

def adaptivePhysicalIntegerCircleSourceTube (n : ℤ) (ε : ℝ) :
    Set (ℝ × ℝ) :=
  let R := integerCausticRadiusSq Real.pi n
  if 0 < R then
    {x | |radiusSquared x - R| ≤ midpointAdaptiveSquaredRadiusWidth ε}
  else ∅

def adaptivePhysicalIntegerCircleSourceContribution (n : ℤ) (ε : ℝ) : ℝ :=
  ∫ x in adaptivePhysicalIntegerCircleSourceTube n ε,
    midpointRescaledDenominatorIntegrand Real.pi ε x
    ∂standardGaussianMeasure

def adaptivePhysicalIntegerCircleSourceSeries (ε : ℝ) : ℝ :=
  ∑' n : ℤ, adaptivePhysicalIntegerCircleSourceContribution n ε

theorem measurableSet_adaptivePhysicalIntegerCircleSourceTube
    (n : ℤ) (ε : ℝ) :
    MeasurableSet (adaptivePhysicalIntegerCircleSourceTube n ε) := by
  rw [adaptivePhysicalIntegerCircleSourceTube]
  split_ifs
  · exact measurableSet_le (by unfold radiusSquared; fun_prop) measurable_const
  · exact MeasurableSet.empty

theorem adaptiveSourceContribution_eq_volume
    (n : ℤ) (ε : ℝ) :
    adaptivePhysicalIntegerCircleSourceContribution n ε =
      ∫ x in adaptivePhysicalIntegerCircleSourceTube n ε,
        midpointRescaledDenominatorLebesgueIntegrand Real.pi ε x
        ∂volume := by
  let S := adaptivePhysicalIntegerCircleSourceTube n ε
  have hS : MeasurableSet S :=
    measurableSet_adaptivePhysicalIntegerCircleSourceTube n ε
  have htop : ∀ᵐ x ∂(volume.restrict S),
      standardGaussianDensity x < ⊤ :=
    Filter.Eventually.of_forall fun x => by simp [standardGaussianDensity]
  unfold adaptivePhysicalIntegerCircleSourceContribution standardGaussianMeasure
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    standardGaussianDensity_measurable htop _ hS]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  simp [midpointRescaledDenominatorLebesgueIntegrand, smul_eq_mul]

private theorem mem_squaredRadius_Icc_iff
    {R W q : ℝ} (hR : 0 < R) (hW0 : 0 ≤ W) (hWR : W < R)
    (hq : 0 ≤ q) :
    |q ^ 2 - R| ≤ W ↔
      q ∈ Icc (Real.sqrt (R - W)) (Real.sqrt (R + W)) := by
  have hLower0 : 0 ≤ R - W := by linarith
  have hUpper0 : 0 ≤ R + W := by linarith
  have hsqrtLower0 : 0 ≤ Real.sqrt (R - W) := Real.sqrt_nonneg _
  have hsqrtUpper0 : 0 ≤ Real.sqrt (R + W) := Real.sqrt_nonneg _
  have hsqrtLowerSq : Real.sqrt (R - W) ^ 2 = R - W :=
    Real.sq_sqrt hLower0
  have hsqrtUpperSq : Real.sqrt (R + W) ^ 2 = R + W :=
    Real.sq_sqrt hUpper0
  constructor
  · intro habs
    rcases abs_le.mp habs with ⟨hl, hu⟩
    constructor
    · by_contra hnot
      have hlt : q < Real.sqrt (R - W) := lt_of_not_ge hnot
      have hsq : q ^ 2 < Real.sqrt (R - W) ^ 2 := by
        nlinarith [sq_nonneg (Real.sqrt (R - W) - q)]
      nlinarith
    · by_contra hnot
      have hlt : Real.sqrt (R + W) < q := lt_of_not_ge hnot
      have hsq : Real.sqrt (R + W) ^ 2 < q ^ 2 := by
        nlinarith [sq_nonneg (q - Real.sqrt (R + W))]
      nlinarith
  · rintro ⟨hl, hu⟩
    rw [abs_le]
    constructor
    · have hsq : Real.sqrt (R - W) ^ 2 ≤ q ^ 2 := by
        nlinarith [sq_nonneg (q - Real.sqrt (R - W))]
      nlinarith
    · have hsq : q ^ 2 ≤ Real.sqrt (R + W) ^ 2 := by
        nlinarith [sq_nonneg (Real.sqrt (R + W) - q)]
      nlinarith

/-- Exact polar integration on a closed squared-radius annulus.  Closed
endpoints are retained so this theorem matches the cover literally. -/
theorem integral_squaredRadiusTube_eq_two_pi_mul_radial
    {R W : ℝ} (hR : 0 < R) (hW0 : 0 ≤ W) (hWR : W < R)
    (ε : ℝ) :
    (∫ x in {x : ℝ × ℝ | |radiusSquared x - R| ≤ W},
        midpointRescaledDenominatorLebesgueIntegrand Real.pi ε x ∂volume) =
      (2 * Real.pi) *
        ∫ q in Icc (Real.sqrt (R - W)) (Real.sqrt (R + W)),
          midpointRescaledDenominatorRadialIntegrand Real.pi ε q ∂volume := by
  let S : Set (ℝ × ℝ) := {x | |radiusSquared x - R| ≤ W}
  have hS : MeasurableSet S := by
    exact measurableSet_le (by unfold radiusSquared; fun_prop) measurable_const
  have htarget : MeasurableSet polarCoord.target :=
    polarCoord.open_target.measurableSet
  let P : Set (ℝ × ℝ) :=
    Icc (Real.sqrt (R - W)) (Real.sqrt (R + W)) ×ˢ
      Ioo (-Real.pi) Real.pi
  have hP : MeasurableSet P := measurableSet_Icc.prod measurableSet_Ioo
  have hLowerPos : 0 < Real.sqrt (R - W) :=
    Real.sqrt_pos.2 (sub_pos.mpr hWR)
  rw [← MeasureTheory.integral_indicator hS]
  rw [← integral_comp_polarCoord_symm]
  calc
    (∫ p in polarCoord.target,
        p.1 • S.indicator
          (midpointRescaledDenominatorLebesgueIntegrand Real.pi ε)
          (polarCoord.symm p) ∂volume) =
        ∫ p in P,
          midpointRescaledDenominatorRadialIntegrand Real.pi ε p.1 * 1
          ∂volume := by
      rw [← MeasureTheory.integral_indicator htarget,
        ← MeasureTheory.integral_indicator hP]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with p
      by_cases hp : p ∈ polarCoord.target
      · have hpq : 0 < p.1 := hp.1
        have hpθ : p.2 ∈ Ioo (-Real.pi) Real.pi := hp.2
        have hrsPolar : radiusSquared (polarCoord.symm p) = p.1 ^ 2 := by
          unfold radiusSquared
          simp [polarCoord_symm_apply]
          nlinarith [Real.sin_sq_add_cos_sq p.2]
        have hmem : polarCoord.symm p ∈ S ↔
            p.1 ∈ Icc (Real.sqrt (R - W)) (Real.sqrt (R + W)) := by
          dsimp [S]
          rw [hrsPolar]
          exact mem_squaredRadius_Icc_iff hR hW0 hWR hpq.le
        by_cases hq : p.1 ∈
            Icc (Real.sqrt (R - W)) (Real.sqrt (R + W))
        · have hpP : p ∈ P := ⟨hq, hpθ⟩
          rw [Set.indicator_of_mem hp, Set.indicator_of_mem hpP,
            Set.indicator_of_mem (hmem.mpr hq)]
          rw [smul_eq_mul,
            polar_midpointRescaledDenominatorLebesgueIntegrand_eq_radial
              hpq Real.pi ε p.2]
          ring
        · have hpP : p ∉ P := fun h => hq h.1
          have hpS : polarCoord.symm p ∉ S := fun h => hq (hmem.mp h)
          rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hpP,
            Set.indicator_of_notMem hpS]
          simp
      · have hpP : p ∉ P := by
          intro h
          apply hp
          exact ⟨lt_of_lt_of_le hLowerPos h.1.1, h.2⟩
        rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hpP]
    _ = (2 * Real.pi) *
        ∫ q in Icc (Real.sqrt (R - W)) (Real.sqrt (R + W)),
          midpointRescaledDenominatorRadialIntegrand Real.pi ε q ∂volume := by
      dsimp [P]
      rw [Measure.volume_eq_prod]
      rw [MeasureTheory.setIntegral_prod_mul
        (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (midpointRescaledDenominatorRadialIntegrand Real.pi ε)
        (fun _ : ℝ => (1 : ℝ))
        (Icc (Real.sqrt (R - W)) (Real.sqrt (R + W)))
        (Ioo (-Real.pi) Real.pi)]
      have hangle : ∫ _θ : ℝ in Ioo (-Real.pi) Real.pi, (1 : ℝ) =
          2 * Real.pi := by
        rw [MeasureTheory.integral_const]
        simp [Real.pi_pos.le]
        ring
      rw [hangle]
      ring

theorem adaptiveSquaredRadiusNormalSet_eq_Icc
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hW0 : 0 ≤ midpointAdaptiveSquaredRadiusWidth ε)
    (hWr : midpointAdaptiveSquaredRadiusWidth ε < r ^ 2) :
    adaptiveSquaredRadiusNormalSet r ε =
      Icc
        ((Real.sqrt (r ^ 2 - midpointAdaptiveSquaredRadiusWidth ε) - r) / ε)
        ((Real.sqrt (r ^ 2 + midpointAdaptiveSquaredRadiusWidth ε) - r) / ε) := by
  let W := midpointAdaptiveSquaredRadiusWidth ε
  let l := Real.sqrt (r ^ 2 - W)
  let b := Real.sqrt (r ^ 2 + W)
  have hR : 0 < r ^ 2 := sq_pos_of_pos hr
  have hlpos : 0 < l := Real.sqrt_pos.2 (by dsimp [W]; linarith)
  ext u
  change (0 ≤ r + ε * u ∧ |(r + ε * u) ^ 2 - r ^ 2| ≤ W) ↔
    u ∈ Icc ((l - r) / ε) ((b - r) / ε)
  constructor
  · rintro ⟨hq0, hnear⟩
    have hqIcc : r + ε * u ∈ Icc l b := by
      exact (mem_squaredRadius_Icc_iff hR hW0 hWr hq0).mp hnear
    constructor
    · exact (div_le_iff₀ hε).2 (by linarith [hqIcc.1])
    · exact (le_div_iff₀ hε).2 (by linarith [hqIcc.2])
  · rintro ⟨hl, hu⟩
    have hqLower : l ≤ r + ε * u := by
      have := (div_le_iff₀ hε).1 hl
      linarith
    have hqUpper : r + ε * u ≤ b := by
      have := (le_div_iff₀ hε).1 hu
      linarith
    have hq0 : 0 ≤ r + ε * u := le_of_lt (hlpos.trans_le hqLower)
    exact ⟨hq0,
      (mem_squaredRadius_Icc_iff hR hW0 hWr hq0).mpr
        ⟨hqLower, hqUpper⟩⟩

/-- Exact affine substitution from the polar radial interval to the adaptive
normal fibre. -/
theorem integral_radialAdaptiveTube_eq_normal
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hW0 : 0 ≤ midpointAdaptiveSquaredRadiusWidth ε)
    (hWr : midpointAdaptiveSquaredRadiusWidth ε < r ^ 2) :
    (∫ q in Icc
        (Real.sqrt (r ^ 2 - midpointAdaptiveSquaredRadiusWidth ε))
        (Real.sqrt (r ^ 2 + midpointAdaptiveSquaredRadiusWidth ε)),
        midpointRescaledDenominatorRadialIntegrand Real.pi ε q ∂volume) =
      adaptiveTubeNormalContribution Real.pi r ε := by
  let W := midpointAdaptiveSquaredRadiusWidth ε
  let l := Real.sqrt (r ^ 2 - W)
  let b := Real.sqrt (r ^ 2 + W)
  let a := (l - r) / ε
  let c := (b - r) / ε
  have hR : 0 < r ^ 2 := sq_pos_of_pos hr
  have hl0 : 0 ≤ l := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hlSq : l ^ 2 = r ^ 2 - W := Real.sq_sqrt (by dsimp [W]; linarith)
  have hbSq : b ^ 2 = r ^ 2 + W := Real.sq_sqrt (by dsimp [W]; linarith)
  have hlb : l ≤ b := by
    apply Real.sqrt_le_sqrt
    dsimp [W]
    linarith
  have hac : a ≤ c := by
    dsimp [a, c]
    exact (div_le_div_iff_of_pos_right hε).2 (by linarith)
  have hnormal :
      (fun u : ℝ => adaptiveTubeNormalIntegrand Real.pi r ε u) =
        (Icc a c).indicator
          (fun u => ε * midpointRescaledDenominatorRadialIntegrand Real.pi ε
            (r + ε * u)) := by
    funext u
    have hset := adaptiveSquaredRadiusNormalSet_eq_Icc
      hr hε hW0 hWr
    change (adaptiveSquaredRadiusNormalSet r ε).indicator
      (fun v => rescaledOneCircleLikelihoodIntegrand Real.pi r ε (0, v)) u = _
    rw [hset]
    by_cases hu : u ∈ Icc a c
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
      apply rescaledOneCircleLikelihoodIntegrand_axis_eq hε
      have huNormal : u ∈ adaptiveSquaredRadiusNormalSet r ε := by
        rw [hset]
        exact hu
      exact huNormal.1
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]
  rw [adaptiveTubeNormalContribution, hnormal,
    MeasureTheory.integral_indicator measurableSet_Icc]
  rw [integral_Icc_eq_integral_Ioc]
  rw [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le hac]
  rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.mul_integral_comp_add_mul]
  have hleft : r + ε * a = l := by
    dsimp [a]
    field_simp [ne_of_gt hε]
    ring
  have hright : r + ε * c = b := by
    dsimp [c]
    field_simp [ne_of_gt hε]
    ring
  rw [hleft, hright, intervalIntegral.integral_of_le hlb]

/-- Exact termwise equality between an actual closed adaptive source annulus
and its normal-coordinate contribution. -/
theorem adaptivePhysicalIntegerCircleSourceContribution_eq_coordinate
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 2))
    (hW : midpointAdaptiveSquaredRadiusWidth ε ≤ 1 / 2) (n : ℤ) :
    adaptivePhysicalIntegerCircleSourceContribution n ε =
      adaptivePhysicalIntegerCircleContribution n ε := by
  let R := integerCausticRadiusSq Real.pi n
  let W := midpointAdaptiveSquaredRadiusWidth ε
  by_cases hR : 0 < R
  · let r := Real.sqrt R
    have hr : 0 < r := Real.sqrt_pos.2 hR
    have hrSq : r ^ 2 = R := Real.sq_sqrt hR.le
    have hε1 : ε < 1 := lt_of_le_of_lt hε.2 (by norm_num)
    have hW0 : 0 ≤ W := by
      dsimp [W]
      exact midpointAdaptiveSquaredRadiusWidth_nonneg hε.1 hε1
    have hWR : W < R := by
      have hR1 : 1 ≤ R := by
        rw [show R = integerCausticRadiusSq Real.pi n by rfl]
        have hsqrt := one_le_sqrt_integerCausticRadiusSq_pi hR
        nlinarith [Real.sq_sqrt hR.le]
      dsimp [W] at hW ⊢
      linarith
    rw [adaptiveSourceContribution_eq_volume]
    unfold adaptivePhysicalIntegerCircleSourceTube
    rw [if_pos hR]
    calc
      (∫ x in {x : ℝ × ℝ | |radiusSquared x - R| ≤ W},
          midpointRescaledDenominatorLebesgueIntegrand Real.pi ε x ∂volume) =
        (2 * Real.pi) *
          ∫ q in Icc (Real.sqrt (R - W)) (Real.sqrt (R + W)),
            midpointRescaledDenominatorRadialIntegrand Real.pi ε q
            ∂volume :=
        integral_squaredRadiusTube_eq_two_pi_mul_radial hR hW0 hWR ε
      _ = (2 * Real.pi) * adaptiveTubeNormalContribution Real.pi r ε := by
        congr 1
        simpa [hrSq, W, r] using
          (integral_radialAdaptiveTube_eq_normal hr hε.1 hW0
            (by simpa [hrSq] using hWR))
      _ = adaptivePhysicalIntegerCircleContribution n ε := by
        unfold adaptivePhysicalIntegerCircleContribution
        rw [if_pos hR]
        rfl
  · have hR' : ¬ 0 < integerCausticRadiusSq Real.pi n := by simpa [R] using hR
    unfold adaptivePhysicalIntegerCircleSourceContribution
      adaptivePhysicalIntegerCircleSourceTube
      adaptivePhysicalIntegerCircleContribution
    simp [hR']

/-- The actual adaptive source-annulus series is exactly the adaptive normal
series at every sufficiently small positive scale. -/
theorem adaptivePhysicalIntegerCircleSourceSeries_eq_coordinate
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 2))
    (hW : midpointAdaptiveSquaredRadiusWidth ε ≤ 1 / 2) :
    adaptivePhysicalIntegerCircleSourceSeries ε =
      adaptivePhysicalIntegerCircleSeries ε := by
  unfold adaptivePhysicalIntegerCircleSourceSeries
    adaptivePhysicalIntegerCircleSeries
  apply tsum_congr
  exact adaptivePhysicalIntegerCircleSourceContribution_eq_coordinate hε hW

/-- Under the small-width regime, the guarded source annulus is literally
the all-integer tube used in the low-energy cover.  Nonphysical phases are
proved empty from the exact `5+2n` radius formula. -/
theorem midpointAdaptiveIntegerPhaseTube_eq_sourceTube
    {ε : ℝ} (hW : midpointAdaptiveSquaredRadiusWidth ε ≤ 1 / 2) (n : ℤ) :
    midpointAdaptiveIntegerPhaseTube ε n =
      adaptivePhysicalIntegerCircleSourceTube n ε := by
  let R := integerCausticRadiusSq Real.pi n
  let W := midpointAdaptiveSquaredRadiusWidth ε
  by_cases hR : 0 < R
  · unfold midpointAdaptiveIntegerPhaseTube
      adaptivePhysicalIntegerCircleSourceTube integerCausticRadiusTube
    rw [if_pos hR]
    ext x
    simp only [mem_Icc, mem_setOf_eq, abs_le]
    constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith
  · have hn : n ≤ -3 := by
      by_contra hnot
      have hnLower : (-2 : ℤ) ≤ n := by omega
      have hnReal : (-2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnLower
      have hRpos : 0 < R := by
        dsimp [R]
        rw [integerCausticRadiusSq_pi]
        linarith
      exact hR hRpos
    have hnReal : (n : ℝ) ≤ -3 := by exact_mod_cast hn
    have hRUpper : R ≤ -1 := by
      dsimp [R]
      rw [integerCausticRadiusSq_pi]
      linarith
    unfold midpointAdaptiveIntegerPhaseTube
      adaptivePhysicalIntegerCircleSourceTube integerCausticRadiusTube
    rw [if_neg hR]
    ext x
    simp only [mem_setOf_eq, mem_Icc, mem_empty_iff_false, iff_false]
    intro hx
    have hx0 : 0 ≤ radiusSquared x := by unfold radiusSquared; positivity
    linarith [hx.2]

theorem midpointAdaptiveCausticTubeUnion_eq_sourceUnion
    {ε : ℝ} (hW : midpointAdaptiveSquaredRadiusWidth ε ≤ 1 / 2) :
    midpointAdaptiveCausticTubeUnion ε =
      ⋃ n : ℤ, adaptivePhysicalIntegerCircleSourceTube n ε := by
  unfold midpointAdaptiveCausticTubeUnion
  apply iUnion_congr
  exact midpointAdaptiveIntegerPhaseTube_eq_sourceTube hW

/-- Countable additivity identifies the caustic part of the actual adaptive
cover with the actual source-annulus series. -/
theorem integral_midpointAdaptiveCausticTubeUnion_eq_sourceSeries
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 2))
    (hW : midpointAdaptiveSquaredRadiusWidth ε ≤ 1 / 2) :
    (∫ x in midpointAdaptiveCausticTubeUnion ε,
        midpointRescaledDenominatorIntegrand Real.pi ε x
        ∂standardGaussianMeasure) =
      adaptivePhysicalIntegerCircleSourceSeries ε := by
  rw [midpointAdaptiveCausticTubeUnion_eq_sourceUnion hW]
  have hWOne : midpointAdaptiveSquaredRadiusWidth ε < 1 :=
    lt_of_le_of_lt hW (by norm_num)
  have hpairwise : Pairwise fun m n : ℤ =>
      Disjoint (adaptivePhysicalIntegerCircleSourceTube m ε)
        (adaptivePhysicalIntegerCircleSourceTube n ε) := by
    intro m n hmn
    rw [← midpointAdaptiveIntegerPhaseTube_eq_sourceTube hW m,
      ← midpointAdaptiveIntegerPhaseTube_eq_sourceTube hW n]
    exact disjoint_midpointAdaptiveIntegerPhaseTube hWOne hmn
  rw [show adaptivePhysicalIntegerCircleSourceSeries ε =
      ∑' n : ℤ, ∫ x in adaptivePhysicalIntegerCircleSourceTube n ε,
        midpointRescaledDenominatorIntegrand Real.pi ε x
        ∂standardGaussianMeasure by rfl]
  apply MeasureTheory.integral_iUnion
  · exact fun n => measurableSet_adaptivePhysicalIntegerCircleSourceTube n ε
  · exact hpairwise
  · exact (integrable_midpointRescaledDenominatorIntegrand hε.1).integrableOn

theorem adaptivePhysicalIntegerCircleSourceSeries_tendsto :
    Tendsto adaptivePhysicalIntegerCircleSourceSeries (𝓝[>] 0)
      (𝓝 adaptiveIntegerCircleSeriesLimit) := by
  have hW : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      midpointAdaptiveSquaredRadiusWidth ε ≤ 1 / 2 :=
    midpointAdaptiveSquaredRadiusWidth_tendsto_zero.eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  apply adaptivePhysicalIntegerCircleSeries_tendsto.congr'
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num), hW]
    with ε hε hwidth
  exact (adaptivePhysicalIntegerCircleSourceSeries_eq_coordinate hε hwidth).symm

theorem integral_midpointAdaptiveCausticTubeUnion_tendsto :
    Tendsto
      (fun ε : ℝ =>
        ∫ x in midpointAdaptiveCausticTubeUnion ε,
          midpointRescaledDenominatorIntegrand Real.pi ε x
          ∂standardGaussianMeasure)
      (𝓝[>] 0) (𝓝 adaptiveIntegerCircleSeriesLimit) := by
  have hW : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      midpointAdaptiveSquaredRadiusWidth ε ≤ 1 / 2 :=
    midpointAdaptiveSquaredRadiusWidth_tendsto_zero.eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  apply adaptivePhysicalIntegerCircleSourceSeries_tendsto.congr'
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num), hW]
    with ε hε hwidth
  exact (integral_midpointAdaptiveCausticTubeUnion_eq_sourceSeries
    hε hwidth).symm

/-- Final actual-source alignment with the existing selected physical tube
series. -/
theorem adaptiveSourceSeries_sub_selectedPhysicalSeries_tendsto_zero :
    Tendsto (fun ε : ℝ =>
      adaptivePhysicalIntegerCircleSourceSeries ε -
        selectedPhysicalIntegerCircleSeries ε)
      (𝓝[>] 0) (𝓝 0) := by
  simpa using adaptivePhysicalIntegerCircleSourceSeries_tendsto.sub
    selectedPhysicalIntegerCircleSeries_tendsto

theorem adaptiveTubeUnionIntegral_sub_selectedPhysicalSeries_tendsto_zero :
    Tendsto (fun ε : ℝ =>
      (∫ x in midpointAdaptiveCausticTubeUnion ε,
          midpointRescaledDenominatorIntegrand Real.pi ε x
          ∂standardGaussianMeasure) -
        selectedPhysicalIntegerCircleSeries ε)
      (𝓝[>] 0) (𝓝 0) := by
  simpa using integral_midpointAdaptiveCausticTubeUnion_tendsto.sub
    selectedPhysicalIntegerCircleSeries_tendsto

def midpointLowEnergyWideningContribution (ε : ℝ) : ℝ :=
  ∫ x in midpointLowEnergyWidening Real.pi ε,
    midpointRescaledDenominatorIntegrand Real.pi ε x
    ∂standardGaussianMeasure

/-- Exact finite-noise bookkeeping identity for the widening.  The cover is
the disjoint origin/tube union and, because the low-energy set is contained
in it, also the disjoint low-energy/halo union. -/
theorem midpointLowEnergyWideningContribution_sub_selected_eq
    {ε : ℝ} (hε : 0 < ε) (hεHalf : ε ≤ 1 / 2)
    (hscale : midpointLowEnergyScale ε ≤ 1 / 12)
    (hW : midpointAdaptiveSquaredRadiusWidth ε ≤ 1 / 2) :
    midpointLowEnergyWideningContribution ε -
        selectedPhysicalIntegerCircleSeries ε =
      midpointAdaptiveOriginContribution ε +
        ((∫ x in midpointAdaptiveCausticTubeUnion ε,
            midpointRescaledDenominatorIntegrand Real.pi ε x
            ∂standardGaussianMeasure) -
          selectedPhysicalIntegerCircleSeries ε) -
        (∫ x in midpointAdaptiveAddedHalo ε,
          midpointRescaledDenominatorIntegrand Real.pi ε x
          ∂standardGaussianMeasure) := by
  let f := midpointRescaledDenominatorIntegrand Real.pi ε
  have hInt := integrable_midpointRescaledDenominatorIntegrand
    (κ := Real.pi) hε
  have hWOne : midpointAdaptiveSquaredRadiusWidth ε < 1 :=
    lt_of_le_of_lt hW (by norm_num)
  have hlowSub := midpointLowEnergyWidening_subset_adaptive_cover
    hε hεHalf hscale
  have hcoverOriginTube :
      (∫ x in midpointAdaptiveLowEnergyCover ε, f x
          ∂standardGaussianMeasure) =
        midpointAdaptiveOriginContribution ε +
          ∫ x in midpointAdaptiveCausticTubeUnion ε, f x
            ∂standardGaussianMeasure := by
    have hsplit := MeasureTheory.setIntegral_union
      (disjoint_midpointAdaptiveOriginBranch_causticTubeUnion hWOne)
      (measurableSet_midpointAdaptiveCausticTubeUnion ε)
      hInt.integrableOn hInt.integrableOn
    simpa [midpointAdaptiveLowEnergyCover,
      midpointAdaptiveOriginContribution, f] using hsplit
  have hdisLowHalo : Disjoint
      (midpointLowEnergyWidening Real.pi ε)
      (midpointAdaptiveAddedHalo ε) := by
    rw [Set.disjoint_left]
    intro x hxLow hxHalo
    exact hxHalo.2 hxLow
  have hunionLowHalo :
      midpointLowEnergyWidening Real.pi ε ∪
        midpointAdaptiveAddedHalo ε =
      midpointAdaptiveLowEnergyCover ε := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hlowSub hx
      · exact hx.1
    · intro hxCover
      by_cases hxLow : x ∈ midpointLowEnergyWidening Real.pi ε
      · exact mem_union_left _ hxLow
      · exact mem_union_right _ ⟨hxCover, hxLow⟩
  have hcoverLowHalo :
      (∫ x in midpointAdaptiveLowEnergyCover ε, f x
          ∂standardGaussianMeasure) =
        (∫ x in midpointLowEnergyWidening Real.pi ε, f x
          ∂standardGaussianMeasure) +
        ∫ x in midpointAdaptiveAddedHalo ε, f x
          ∂standardGaussianMeasure := by
    have hsplit := MeasureTheory.setIntegral_union hdisLowHalo
      (measurableSet_midpointAdaptiveAddedHalo ε)
      hInt.integrableOn hInt.integrableOn
    rw [hunionLowHalo] at hsplit
    exact hsplit
  unfold midpointLowEnergyWideningContribution
  dsimp [f] at hcoverOriginTube hcoverLowHalo
  linarith

/-- Final closure of the widening gap: the actual epsilon-dependent
low-energy contribution and the existing selected physical tube series have
vanishing difference. -/
theorem midpointLowEnergyWideningContribution_sub_selected_tendsto_zero :
    Tendsto (fun ε : ℝ =>
      midpointLowEnergyWideningContribution ε -
        selectedPhysicalIntegerCircleSeries ε)
      (𝓝[>] 0) (𝓝 0) := by
  have hscale : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      midpointLowEnergyScale ε ≤ 1 / 12 := by
    have hsquare := midpointLowEnergyScale_sq_tendsto_zero.eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < (1 / 12) ^ 2))
    filter_upwards [hsquare,
      Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hs hε
    have hw0 : 0 ≤ midpointLowEnergyScale ε :=
      (midpointLowEnergyScale_pos hε.1
        (lt_of_le_of_lt hε.2 (by norm_num))).le
    exact ((sq_lt_sq₀ hw0 (by norm_num)).mp hs).le
  have hW : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      midpointAdaptiveSquaredRadiusWidth ε ≤ 1 / 2 :=
    midpointAdaptiveSquaredRadiusWidth_tendsto_zero.eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hidentity : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      midpointLowEnergyWideningContribution ε -
          selectedPhysicalIntegerCircleSeries ε =
        midpointAdaptiveOriginContribution ε +
          ((∫ x in midpointAdaptiveCausticTubeUnion ε,
              midpointRescaledDenominatorIntegrand Real.pi ε x
              ∂standardGaussianMeasure) -
            selectedPhysicalIntegerCircleSeries ε) -
          (∫ x in midpointAdaptiveAddedHalo ε,
            midpointRescaledDenominatorIntegrand Real.pi ε x
            ∂standardGaussianMeasure) := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
      hscale, hW] with ε hε hs hwidth
    exact midpointLowEnergyWideningContribution_sub_selected_eq
      hε.1 hε.2 hs hwidth
  have hhalo := midpointAdaptiveAddedHalo_tendsto_zero
  have hrhs := midpointAdaptiveOriginContribution_tendsto_zero.add
    adaptiveTubeUnionIntegral_sub_selectedPhysicalSeries_tendsto_zero |>.sub hhalo
  have hrhs' : Tendsto
      (fun ε : ℝ =>
        midpointAdaptiveOriginContribution ε +
          ((∫ x in midpointAdaptiveCausticTubeUnion ε,
              midpointRescaledDenominatorIntegrand Real.pi ε x
              ∂standardGaussianMeasure) -
            selectedPhysicalIntegerCircleSeries ε) -
          (∫ x in midpointAdaptiveAddedHalo ε,
            midpointRescaledDenominatorIntegrand Real.pi ε x
            ∂standardGaussianMeasure))
      (𝓝[>] 0) (𝓝 0) := by simpa using hrhs
  have heq :
      (fun ε : ℝ =>
        midpointLowEnergyWideningContribution ε -
          selectedPhysicalIntegerCircleSeries ε) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ =>
        midpointAdaptiveOriginContribution ε +
          ((∫ x in midpointAdaptiveCausticTubeUnion ε,
              midpointRescaledDenominatorIntegrand Real.pi ε x
              ∂standardGaussianMeasure) -
            selectedPhysicalIntegerCircleSeries ε) -
          (∫ x in midpointAdaptiveAddedHalo ε,
            midpointRescaledDenominatorIntegrand Real.pi ε x
            ∂standardGaussianMeasure)) := hidentity
  exact hrhs'.congr' heq.symm

theorem selectedPhysicalIntegerCircleSeries_tendsto_existingLimit :
    Tendsto selectedPhysicalIntegerCircleSeries (𝓝[>] 0)
      (𝓝 (fullPhysicalIntegerPhaseTubeLimit Real.pi Real.pi_pos)) := by
  apply (fullPhysicalIntegerPhaseTubeSeries_tendsto Real.pi_pos).congr'
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
    with ε hε
  exact (coordinateSeries_eq_fullPhysicalIntegerPhaseTubeSeries
    Real.pi_pos hε).symm

theorem adaptiveIntegerCircleSeriesLimit_eq_existingLimit :
    adaptiveIntegerCircleSeriesLimit =
      fullPhysicalIntegerPhaseTubeLimit Real.pi Real.pi_pos := by
  exact tendsto_nhds_unique selectedPhysicalIntegerCircleSeries_tendsto
    selectedPhysicalIntegerCircleSeries_tendsto_existingLimit

def midpointHighEnergyComplement (ε : ℝ) : Set (ℝ × ℝ) :=
  (midpointLowEnergyWidening Real.pi ε)ᶜ

theorem measurableSet_midpointHighEnergyComplement (ε : ℝ) :
    MeasurableSet (midpointHighEnergyComplement ε) :=
  (measurableSet_midpointLowEnergyWidening Real.pi ε).compl

/-- The whole high-energy complement, without an expanding-ball
restriction, has `O(epsilon)` contribution. -/
theorem setIntegral_midpointHighEnergyComplement_le
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∫ x in midpointHighEnergyComplement ε,
        midpointRescaledDenominatorIntegrand Real.pi ε x
        ∂standardGaussianMeasure) ≤
      (2 / Real.pi) * ε := by
  let S := midpointHighEnergyComplement ε
  let C := (2 / Real.pi) * ε
  have hS : MeasurableSet S := measurableSet_midpointHighEnergyComplement ε
  have hInt := integrable_midpointRescaledDenominatorIntegrand
    (κ := Real.pi) hε
  have hmono :
      (∫ x in S, midpointRescaledDenominatorIntegrand Real.pi ε x
          ∂standardGaussianMeasure) ≤
        ∫ _x in S, C ∂standardGaussianMeasure := by
    apply setIntegral_mono_on hInt.integrableOn integrableOn_const hS
    intro x hx
    apply midpointRescaledDenominatorIntegrand_le_epsilon_of_energySeparated
      hε hε1
    exact le_of_not_gt hx
  have hmassENN : standardGaussianMeasure S ≤ 1 := by
    calc
      standardGaussianMeasure S ≤ standardGaussianMeasure Set.univ :=
        measure_mono (subset_univ S)
      _ = 1 := measure_univ
  have hmass : (standardGaussianMeasure S).toReal ≤ 1 := by
    have hreal := ENNReal.toReal_mono
      (show (1 : ENNReal) ≠ ⊤ by simp) hmassENN
    simpa using hreal
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    (∫ x in S, midpointRescaledDenominatorIntegrand Real.pi ε x
        ∂standardGaussianMeasure) ≤
        ∫ _x in S, C ∂standardGaussianMeasure := hmono
    _ = C * (standardGaussianMeasure S).toReal := by
      rw [setIntegral_const]
      simp [Measure.real, mul_comm]
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hmass hC
    _ = (2 / Real.pi) * ε := by simp [C]

theorem midpointHighEnergyComplementContribution_tendsto_zero :
    Tendsto
      (fun ε : ℝ =>
        ∫ x in midpointHighEnergyComplement ε,
          midpointRescaledDenominatorIntegrand Real.pi ε x
          ∂standardGaussianMeasure)
      (𝓝[>] 0) (𝓝 0) := by
  have hnonneg : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 ≤ ∫ x in midpointHighEnergyComplement ε,
        midpointRescaledDenominatorIntegrand Real.pi ε x
        ∂standardGaussianMeasure := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    apply MeasureTheory.integral_nonneg_of_ae
    exact Filter.Eventually.of_forall fun x => by
      unfold midpointRescaledDenominatorIntegrand
      exact mul_nonneg hε.le
        (additiveGaussianKernelReal_nonneg
          (ouPosteriorVariance_pos (sq_pos_of_pos hε) (by norm_num)) _ _)
  have hupper : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∫ x in midpointHighEnergyComplement ε,
        midpointRescaledDenominatorIntegrand Real.pi ε x
        ∂standardGaussianMeasure) ≤ (2 / Real.pi) * ε := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
      with ε hε
    exact setIntegral_midpointHighEnergyComplement_le hε.1 hε.2
  have hlim : Tendsto (fun ε : ℝ => (2 / Real.pi) * ε)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_id.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)))
  exact squeeze_zero' hnonneg hupper hlim

theorem integral_univ_eq_lowEnergy_add_highEnergy
    {ε : ℝ} (hε : 0 < ε) :
    (∫ x, midpointRescaledDenominatorIntegrand Real.pi ε x
        ∂standardGaussianMeasure) =
      midpointLowEnergyWideningContribution ε +
        ∫ x in midpointHighEnergyComplement ε,
          midpointRescaledDenominatorIntegrand Real.pi ε x
          ∂standardGaussianMeasure := by
  let S := midpointLowEnergyWidening Real.pi ε
  let f := midpointRescaledDenominatorIntegrand Real.pi ε
  have hInt := integrable_midpointRescaledDenominatorIntegrand
    (κ := Real.pi) hε
  have hsplit := MeasureTheory.setIntegral_union
    (disjoint_compl_right : Disjoint S Sᶜ)
    (measurableSet_midpointLowEnergyWidening Real.pi ε).compl
    hInt.integrableOn hInt.integrableOn
  have hunion : S ∪ Sᶜ = Set.univ := union_compl_self S
  rw [hunion] at hsplit
  simpa [midpointLowEnergyWideningContribution,
    midpointHighEnergyComplement, S, f] using hsplit

/-- Limit of the full codimension-one normalized source denominator. -/
theorem integral_midpointRescaledDenominatorIntegrand_tendsto_existingLimit :
    Tendsto
      (fun ε : ℝ =>
        ∫ x, midpointRescaledDenominatorIntegrand Real.pi ε x
          ∂standardGaussianMeasure)
      (𝓝[>] 0)
      (𝓝 (fullPhysicalIntegerPhaseTubeLimit Real.pi Real.pi_pos)) := by
  have hlowGap :=
    midpointLowEnergyWideningContribution_sub_selected_tendsto_zero
  have hlow : Tendsto midpointLowEnergyWideningContribution
      (𝓝[>] 0)
      (𝓝 (fullPhysicalIntegerPhaseTubeLimit Real.pi Real.pi_pos)) := by
    have hsum := hlowGap.add
      selectedPhysicalIntegerCircleSeries_tendsto_existingLimit
    simpa using hsum
  have hsum := hlow.add midpointHighEnergyComplementContribution_tendsto_zero
  have hsum' : Tendsto
      (fun ε : ℝ =>
        midpointLowEnergyWideningContribution ε +
          ∫ x in midpointHighEnergyComplement ε,
            midpointRescaledDenominatorIntegrand Real.pi ε x
            ∂standardGaussianMeasure)
      (𝓝[>] 0)
      (𝓝 (fullPhysicalIntegerPhaseTubeLimit Real.pi Real.pi_pos)) := by
    simpa using hsum
  apply hsum'.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_univ_eq_lowEnergy_add_highEnergy hε).symm

/-- The true posterior denominator, multiplied by its caustic normalization
`epsilon`, converges to the existing physical circle-series coefficient. -/
theorem epsilon_mul_posteriorDenominatorReal_tendsto_existingLimit :
    Tendsto
      (fun ε : ℝ =>
        ε * posteriorDenominatorReal Real.pi (ε ^ 2) (1 / 2 : ℝ) 0)
      (𝓝[>] 0)
      (𝓝 (fullPhysicalIntegerPhaseTubeLimit Real.pi Real.pi_pos)) := by
  apply integral_midpointRescaledDenominatorIntegrand_tendsto_existingLimit.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact integral_midpointRescaledDenominatorIntegrand_eq_posteriorDenominator
    (κ := Real.pi) hε

end

end VPSP.RadialTwistMidpointAdaptiveTubeSeries

#print axioms VPSP.RadialTwistMidpointAdaptiveTubeSeries.abs_radius_sub_caustic_le_abs_cos_halfAngle
#print axioms VPSP.RadialTwistMidpointAdaptiveTubeSeries.norm_adaptiveTubeNormalIntegrand_le_prelimitMajorant
#print axioms VPSP.RadialTwistMidpointAdaptiveTubeSeries.adaptive_sub_selectedPhysicalIntegerCircleSeries_tendsto_zero
#print axioms VPSP.RadialTwistMidpointAdaptiveTubeSeries.adaptivePhysicalIntegerCircleSourceContribution_eq_coordinate
#print axioms VPSP.RadialTwistMidpointAdaptiveTubeSeries.integral_midpointAdaptiveCausticTubeUnion_eq_sourceSeries
#print axioms VPSP.RadialTwistMidpointAdaptiveTubeSeries.adaptiveTubeUnionIntegral_sub_selectedPhysicalSeries_tendsto_zero
#print axioms VPSP.RadialTwistMidpointAdaptiveTubeSeries.midpointLowEnergyWideningContribution_sub_selected_tendsto_zero
#print axioms VPSP.RadialTwistMidpointAdaptiveTubeSeries.midpointHighEnergyComplementContribution_tendsto_zero
#print axioms VPSP.RadialTwistMidpointAdaptiveTubeSeries.epsilon_mul_posteriorDenominatorReal_tendsto_existingLimit
