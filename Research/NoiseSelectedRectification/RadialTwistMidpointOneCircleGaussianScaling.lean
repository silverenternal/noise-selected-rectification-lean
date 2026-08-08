import Research.NoiseSelectedRectification.RadialTwistMidpointCausticTubeCoordinates
import Research.NoiseSelectedRectification.RadialTwistPositiveNoisePosterior
import Research.NoiseSelectedRectification.RadialTwistCausticLaw
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# One-circle midpoint Gaussian normal scaling

For one fixed positive caustic radius, this file rescales a finite normal
window `h = ε u` in the actual positive-refresh midpoint likelihood with
`c = ε²`.  The source Gaussian radial density and the true polar tube
Jacobian `|r+εu|` remain in the integrand.

The theorem is deliberately local to one circle and one fixed rescaled window.
It neither sums the caustic-circle family nor controls the complementary
source region.
-/

namespace VPSP.RadialTwistMidpointOneCircleGaussianScaling

open Filter Topology Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCoreJacobian
open VPSP.RadialTwistDissipation
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedSurjectivity
open VPSP.RadialTwistPositiveNoisePosterior
open VPSP.RadialTwistCausticLaw
open VPSP.RadialTwistMidpointPosteriorVelocity
open VPSP.RadialTwistMidpointCausticLinearization
open VPSP.RadialTwistMidpointCausticRadialRemainder
open VPSP.RadialTwistMidpointCausticCircleNormalRemainder
open VPSP.RadialTwistMidpointCausticTubeCoordinates

noncomputable section

-- These are the same coherent calculus instances used by the upstream
-- product-max-norm midpoint derivative modules.  Keeping them local avoids
-- exporting a second global instance while making their derivative theorems
-- composable here.
attribute [local instance 2000] SeminormedAddCommGroup.toAddCommGroup
attribute [local instance 3000] NormedAddCommGroup.toAddCommGroup
attribute [local instance 2000] NormedSpace.toModule

local instance radialRealNormedSpace : NormedSpace ℝ ℝ :=
  RCLike.toInnerProductSpaceReal.toNormedSpace

/-- Actual positive-refresh midpoint centre along a rescaled normal tube ray. -/
def actualMidpointTubeCentre
    (κ r ε φ u : ℝ) : ℝ × ℝ :=
  ouContractedInterpolation κ (ε ^ 2) (1 / 2 : ℝ)
    (causticTubeCoordinate r (φ, ε * u))

/-- The centre divided by the normal scale `ε`. -/
def rescaledActualMidpointTubeCentre
    (κ r ε φ u : ℝ) : ℝ × ℝ :=
  ε⁻¹ • actualMidpointTubeCentre κ r ε φ u

/-- Exact source Gaussian radial factor, including the unsigned tube
Jacobian. -/
def sourceGaussianTubeFactor (r h : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.exp (-((r + h) ^ 2) / 2) * |r + h|

/-- `ε²` times the actual two-dimensional likelihood, multiplied by the
source Gaussian radial factor and the tube Jacobian.  A later outer `ε²`
comes from `sqrt(c)=ε` and `dh=ε du`. -/
def rescaledOneCircleLikelihoodIntegrand
    (κ r ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  ε ^ 2 *
      additiveGaussianKernelReal (ouPosteriorVariance (ε ^ 2) (1 / 2 : ℝ))
        (actualMidpointTubeCentre κ r ε p.1 p.2) 0 *
    sourceGaussianTubeFactor r (ε * p.2)

/-- Candidate pointwise finite-window profile.  Its coefficient is derived
from the exact kernel normalization below; it is not the coefficient of the
full caustic series. -/
def oneCircleLimitIntegrand (κ r : ℝ) (p : ℝ × ℝ) : ℝ :=
  (2 / Real.pi) * Real.exp (-2 * (κ ^ 2 * r ^ 4 * p.2 ^ 2)) *
    ((2 * Real.pi)⁻¹ * Real.exp (-(r ^ 2) / 2) * r)

/-- The axis source curve used to differentiate the actual contracted centre. -/
def actualMidpointAxisCurve (κ r u : ℝ) (ε : ℝ) : ℝ × ℝ :=
  ouContractedInterpolation κ (ε ^ 2) (1 / 2 : ℝ) (r + ε * u, 0)

theorem rescaledActualMidpointAxisCurve_tendsto_of_caustic
    {κ r : ℝ} (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ)
    (u : ℝ) :
    Tendsto (fun ε : ℝ => ε⁻¹ • actualMidpointAxisCurve κ r u ε)
      (𝓝[>] 0) (𝓝 (u • midpointAxisDerivative κ r)) := by
  rcases hradius.2 with ⟨n, hn⟩
  have hsin : Real.sin (affineProfile κ (r ^ 2)) = 0 := by
    rw [hn, add_comm, Real.sin_add_int_mul_two_pi]
    exact Real.sin_pi
  have hcos : Real.cos (affineProfile κ (r ^ 2)) = -1 := by
    rw [hn]
    exact Real.cos_int_mul_two_pi_add_pi n
  let s : ℝ → ℝ := fun ε => r + ε * u
  let phase : ℝ → ℝ := fun ε => affineProfile κ ((s ε) ^ 2)
  have hs : HasDerivAt s u 0 := by
    simpa [s, add_comm] using
      ((hasDerivAt_id (0 : ℝ)).mul_const u).const_add r
  have hphase : HasDerivAt phase (κ * (2 * r * u)) 0 := by
    simpa only [phase, affineProfile, s, Nat.cast_ofNat, Nat.reduceSub,
      pow_one, Pi.pow_apply, zero_mul, add_zero] using
      (((hs.pow 2).sub_const 4).const_mul κ)
  have hcosPhase := (Real.hasDerivAt_cos (phase 0)).comp 0 hphase
  have hmidFirstRaw := (hs.const_mul (1 / 2 : ℝ)).add
    ((hcosPhase.const_mul (1 / 2 : ℝ)).mul hs)
  have hmidFirstDerivative :
      (1 / 2 : ℝ) * u +
        ((1 / 2 : ℝ) * (-Real.sin (phase 0) * (κ * (2 * r * u))) * s 0 +
          (1 / 2 : ℝ) * Real.cos (phase 0) * u) = 0 := by
    simp [s, phase, hsin, hcos]
  have hsinPhase := (Real.hasDerivAt_sin (phase 0)).comp 0 hphase
  have hsecondRaw := (hsinPhase.mul hs).const_mul (1 / 2 : ℝ)
  have hsecondDerivative :
      (1 / 2 : ℝ) *
        (Real.cos (phase 0) * (κ * (2 * r * u)) * s 0 +
          Real.sin (phase 0) * u) = -κ * r ^ 2 * u := by
    simp [s, phase, hsin, hcos]
    ring_nf
  have hcurve : actualMidpointAxisCurve κ r u = fun ε =>
      ((1 / 2 : ℝ) * Real.sqrt (1 - ε ^ 2) * s ε +
          (1 / 2 : ℝ) * Real.cos (phase ε) * s ε,
        (1 / 2 : ℝ) * Real.sin (phase ε) * s ε) := by
    funext ε
    unfold actualMidpointAxisCurve ouContractedInterpolation ouRetainedScale
      affineRadialTwist radialTwist
    ext <;> simp [s, phase, rotate, radiusSquared, smul_eq_mul]
    all_goals ring_nf
  have hmidFirstZero :
      (1 / 2 : ℝ) * s 0 + (1 / 2 : ℝ) * Real.cos (phase 0) * s 0 = 0 := by
    simp [s, phase, hcos]
  have hsecondZero :
      (1 / 2 : ℝ) * Real.sin (phase 0) * s 0 = 0 := by
    simp [s, phase, hsin]
  have hsecondZeroRaw :
      (1 / 2 : ℝ) * (Real.sin (phase 0) * s 0) = 0 := by
    simp [s, phase, hsin]
  have hmidFirstSlopeRaw := hmidFirstRaw.tendsto_slope_zero_right
  have hmidFirstDerivativeRaw :
      (1 / 2 : ℝ) * u +
        ((1 / 2 : ℝ) * (-Real.sin (phase 0) * (κ * (2 * r * u))) * s 0 +
          (1 / 2 : ℝ) * (Real.cos ∘ phase) 0 * u) = 0 := by
    simpa only [Function.comp_apply] using hmidFirstDerivative
  rw [hmidFirstDerivativeRaw] at hmidFirstSlopeRaw
  have hmidFirstSlope : Tendsto
      (fun ε : ℝ => ε⁻¹ *
        ((1 / 2 : ℝ) * s ε + (1 / 2 : ℝ) * Real.cos (phase ε) * s ε))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul,
      zero_add, hmidFirstZero, sub_zero] using hmidFirstSlopeRaw
  have hsecondSlopeRaw := hsecondRaw.tendsto_slope_zero_right
  have hsecondDerivativeRaw :
      (1 / 2 : ℝ) *
        (Real.cos (phase 0) * (κ * (2 * r * u)) * s 0 +
          (Real.sin ∘ phase) 0 * u) = -κ * r ^ 2 * u := by
    simpa only [Function.comp_apply] using hsecondDerivative
  rw [hsecondDerivativeRaw] at hsecondSlopeRaw
  have hsecondSlope : Tendsto
      (fun ε : ℝ => ε⁻¹ * ((1 / 2 : ℝ) * Real.sin (phase ε) * s ε))
      (𝓝[>] 0) (𝓝 (-κ * r ^ 2 * u)) := by
    simp only [Function.comp_apply, Pi.mul_apply, smul_eq_mul,
      zero_add, hsecondZeroRaw, sub_zero] at hsecondSlopeRaw
    convert hsecondSlopeRaw using 1
    funext ε
    ring_nf
  have hcorrection : Tendsto
      (fun ε : ℝ => ε⁻¹ *
        ((1 / 2 : ℝ) * (Real.sqrt (1 - ε ^ 2) - 1) * s ε))
      (𝓝[>] 0) (𝓝 0) := by
    have hsqrt : Tendsto (fun ε : ℝ => Real.sqrt (1 - ε ^ 2))
        (𝓝[>] 0) (𝓝 1) := by
      have hcont : ContinuousAt (fun ε : ℝ => Real.sqrt (1 - ε ^ 2)) 0 := by
        fun_prop
      simpa using hcont.tendsto.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)
    have hden : Tendsto (fun ε : ℝ => Real.sqrt (1 - ε ^ 2) + 1)
        (𝓝[>] 0) (𝓝 (1 + 1)) := hsqrt.add_const 1
    have hnum : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)).neg
    have hquot : Tendsto
        (fun ε : ℝ => -ε / (Real.sqrt (1 - ε ^ 2) + 1))
        (𝓝[>] 0) (𝓝 0) := by
      convert hnum.div hden (by norm_num) using 1
      · funext ε
        rfl
      · norm_num
    have hsLimit : Tendsto (fun ε : ℝ => (1 / 2 : ℝ) * s ε)
        (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * r)) := by
      have hsContinuous : ContinuousAt (fun ε : ℝ => (1 / 2 : ℝ) * s ε) 0 := by
        unfold s
        fun_prop
      simpa [s] using hsContinuous.tendsto.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)
    have hproduct := hquot.mul hsLimit
    have hproductZero : Tendsto
        (fun ε : ℝ =>
          (-ε / (Real.sqrt (1 - ε ^ 2) + 1)) * ((1 / 2 : ℝ) * s ε))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using hproduct
    apply hproductZero.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    have hε0 : ε ≠ 0 := ne_of_gt hε.1
    have hnonneg : 0 ≤ 1 - ε ^ 2 := by
      have hle : ε ≤ 1 := le_of_lt hε.2
      have hge : 0 ≤ ε := le_of_lt hε.1
      have hfactor : 0 ≤ (1 - ε) * (1 + ε) :=
        mul_nonneg (sub_nonneg.mpr hle) (add_nonneg zero_le_one hge)
      nlinarith
    have hsqrtSq := Real.sq_sqrt hnonneg
    have hdenPos : 0 < Real.sqrt (1 - ε ^ 2) + 1 := by positivity
    have hid : Real.sqrt (1 - ε ^ 2) - 1 =
        -(ε ^ 2) / (Real.sqrt (1 - ε ^ 2) + 1) := by
      field_simp [ne_of_gt hdenPos]
      nlinarith
    rw [hid]
    field_simp [hε0, ne_of_gt hdenPos]
  have hfirstTotal := hmidFirstSlope.add hcorrection
  have hfirstActual : Tendsto
      (fun ε : ℝ => ε⁻¹ *
        ((1 / 2 : ℝ) * Real.sqrt (1 - ε ^ 2) * s ε +
          (1 / 2 : ℝ) * Real.cos (phase ε) * s ε))
      (𝓝[>] 0) (𝓝 0) := by
    convert hfirstTotal using 1
    · funext ε
      ring_nf
    · ring_nf
  have hpair := hfirstActual.prodMk hsecondSlope
  have hderiv : (0, -κ * r ^ 2 * u) = u • midpointAxisDerivative κ r := by
    rw [midpointAxisDerivative_eq_causticLinearization_unitRadial
      ⟨hradius.1, ⟨n, hn⟩⟩]
    apply Prod.ext
    · simp [causticLinearization_apply, dot, quarterTurn, smul_eq_mul]
    · simp [causticLinearization_apply, dot, quarterTurn, smul_eq_mul]
      ring_nf
  rw [← hderiv]
  rw [nhds_prod_eq]
  apply hpair.congr'
  filter_upwards with ε
  rw [hcurve]
  ext <;> simp [smul_eq_mul]

/-- The rescaled actual centre converges to the genuine caustic normal
linearization, including the positive-refresh contraction term. -/
theorem rescaledActualMidpointTubeCentre_tendsto
    {κ r : ℝ} (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ)
    (φ u : ℝ) :
    Tendsto (fun ε : ℝ => rescaledActualMidpointTubeCentre κ r ε φ u)
      (𝓝[>] 0)
      (𝓝 (rotate φ (u • midpointAxisDerivative κ r))) := by
  have haxis := rescaledActualMidpointAxisCurve_tendsto_of_caustic hradius u
  have hrotate : Continuous (rotate φ) := by
    unfold rotate
    fun_prop
  have hrotated := hrotate.continuousAt.tendsto.comp haxis
  apply hrotated.congr'
  filter_upwards with ε
  have hcoord : causticTubeCoordinate r (φ, ε * u) =
      rotate φ (r + ε * u, 0) := by
    ext <;> simp [causticTubeCoordinate, rotate]
    all_goals ring_nf
  unfold rescaledActualMidpointTubeCentre actualMidpointTubeCentre
    actualMidpointAxisCurve
  rw [hcoord]
  rw [ouContractedInterpolation_rotate]
  change rotate φ (ε⁻¹ •
      ouContractedInterpolation κ (ε ^ 2) (1 / 2) (r + ε * u, 0)) =
    ε⁻¹ • rotate φ
      (ouContractedInterpolation κ (ε ^ 2) (1 / 2) (r + ε * u, 0))
  exact rotate_smul φ ε⁻¹ _

/-- Pointwise convergence of the squared standardized actual centre. -/
theorem radiusSquared_rescaledActualMidpointTubeCentre_tendsto
    {κ r : ℝ} (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ)
    (φ u : ℝ) :
    Tendsto
      (fun ε : ℝ => radiusSquared
        (rescaledActualMidpointTubeCentre κ r ε φ u))
      (𝓝[>] 0) (𝓝 (κ ^ 2 * r ^ 4 * u ^ 2)) := by
  have h := (by
    unfold radiusSquared
    fun_prop : Continuous radiusSquared).continuousAt.tendsto.comp
      (rescaledActualMidpointTubeCentre_tendsto hradius φ u)
  change Tendsto
    (fun ε : ℝ => radiusSquared
      (rescaledActualMidpointTubeCentre κ r ε φ u))
    (𝓝[>] 0)
    (𝓝 (radiusSquared (rotate φ (u • midpointAxisDerivative κ r)))) at h
  convert h using 1
  rw [radiusSquared_rotate]
  rw [midpointAxisDerivative_eq_causticLinearization_unitRadial hradius]
  simp [causticLinearization_apply, dot, quarterTurn, radiusSquared, smul_eq_mul]
  ring_nf

/-- Exact cancellation of the two-dimensional kernel height by `ε²`. -/
theorem rescaled_actual_midpoint_kernel_exact
    {ε : ℝ} (hε : ε ≠ 0) (κ r φ u : ℝ) :
    ε ^ 2 *
        additiveGaussianKernelReal (ouPosteriorVariance (ε ^ 2) (1 / 2 : ℝ))
          (actualMidpointTubeCentre κ r ε φ u) 0 =
      (2 / Real.pi) * Real.exp
        (-2 * radiusSquared
          (rescaledActualMidpointTubeCentre κ r ε φ u)) := by
  have hrecover : actualMidpointTubeCentre κ r ε φ u =
      ε • rescaledActualMidpointTubeCentre κ r ε φ u := by
    simp [rescaledActualMidpointTubeCentre, hε]
  rw [hrecover]
  unfold additiveGaussianKernelReal ouPosteriorVariance
  have hradius : radiusSquared
      (0 - ε • rescaledActualMidpointTubeCentre κ r ε φ u) =
      ε ^ 2 * radiusSquared
        (rescaledActualMidpointTubeCentre κ r ε φ u) := by
    simp [radiusSquared, smul_eq_mul]
    ring_nf
  rw [hradius]
  field_simp [hε, Real.pi_ne_zero]
  ring_nf

/-- The source radial factor, including the tube Jacobian, converges to its
value on the fixed circle. -/
theorem sourceGaussianTubeFactor_tendsto (r u : ℝ) :
    Tendsto (fun ε : ℝ => sourceGaussianTubeFactor r (ε * u))
      (𝓝 0)
      (𝓝 ((2 * Real.pi)⁻¹ * Real.exp (-(r ^ 2) / 2) * |r|)) := by
  unfold sourceGaussianTubeFactor
  convert (by fun_prop : ContinuousAt
    (fun ε : ℝ => (2 * Real.pi)⁻¹ *
      Real.exp (-((r + ε * u) ^ 2) / 2) * |r + ε * u|) 0).tendsto using 1;
    norm_num

/-- Pointwise limit of the fully weighted actual one-circle likelihood. -/
theorem rescaledOneCircleLikelihoodIntegrand_tendsto
    {κ r : ℝ} (hr : 0 < r)
    (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ)
    (p : ℝ × ℝ) :
    Tendsto (fun ε : ℝ => rescaledOneCircleLikelihoodIntegrand κ r ε p)
      (𝓝[>] 0) (𝓝 (oneCircleLimitIntegrand κ r p)) := by
  have hprofile : Continuous (fun q : ℝ =>
      (2 / Real.pi) * Real.exp (-2 * q)) := by fun_prop
  have hkernel := hprofile.continuousAt.tendsto.comp
    (radiusSquared_rescaledActualMidpointTubeCentre_tendsto
      hradius p.1 p.2)
  have hsource := (sourceGaussianTubeFactor_tendsto r p.2).mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)
  have hprod := hkernel.mul hsource
  have hlimit :
      (2 / Real.pi) * Real.exp (-2 * (κ ^ 2 * r ^ 4 * p.2 ^ 2)) *
          ((2 * Real.pi)⁻¹ * Real.exp (-(r ^ 2) / 2) * |r|) =
        oneCircleLimitIntegrand κ r p := by
    simp [oneCircleLimitIntegrand, abs_of_pos hr]
  rw [← hlimit]
  apply hprod.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [Function.comp_apply]
  unfold rescaledOneCircleLikelihoodIntegrand
  rw [rescaled_actual_midpoint_kernel_exact (ne_of_gt hε)]

/-- A fixed angular period and fixed rescaled normal window.  This is the
domain on which the one-circle dominated-convergence atom is proved. -/
def oneCircleWindow (U : ℝ) : Set (ℝ × ℝ) :=
  Icc (-Real.pi) Real.pi ×ˢ Icc (-U) U

/-- The actual local circle contribution after `h = εu`.  The factor `ε²`
inside the integrand is exactly `sqrt(c) dh` when `c=ε²` and `dh=ε du`. -/
def oneCircleRescaledWindowContribution
    (κ r U ε : ℝ) : ℝ :=
  ∫ p in oneCircleWindow U,
    rescaledOneCircleLikelihoodIntegrand κ r ε p ∂volume

/-- A simple constant majorant on one fixed rescaled normal window. -/
def oneCircleWindowMajorant (r U : ℝ) : ℝ :=
  (2 / Real.pi) * (2 * Real.pi)⁻¹ * (|r| + U)

theorem measurableSet_oneCircleWindow (U : ℝ) :
    MeasurableSet (oneCircleWindow U) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem finiteMeasure_restrict_oneCircleWindow (U : ℝ) :
    IsFiniteMeasure (volume.restrict (oneCircleWindow U)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top

theorem integrableOn_oneCircleWindowMajorant (r U : ℝ) :
    IntegrableOn (fun _ : ℝ × ℝ => oneCircleWindowMajorant r U)
      (oneCircleWindow U) volume := by
  letI := finiteMeasure_restrict_oneCircleWindow U
  exact integrable_const _

theorem sourceGaussianTubeFactor_nonneg (r h : ℝ) :
    0 ≤ sourceGaussianTubeFactor r h := by
  unfold sourceGaussianTubeFactor
  positivity

theorem sourceGaussianTubeFactor_le_on_window
    {r U ε u : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    (hu : u ∈ Icc (-U) U) :
    sourceGaussianTubeFactor r (ε * u) ≤
      (2 * Real.pi)⁻¹ * (|r| + U) := by
  have huabs : |u| ≤ U := (abs_le.mpr hu)
  have hεabs : |ε| = ε := abs_of_pos hε.1
  have hradius : |r + ε * u| ≤ |r| + U := by
    calc
      |r + ε * u| ≤ |r| + |ε * u| := abs_add_le _ _
      _ = |r| + ε * |u| := by rw [abs_mul, hεabs]
      _ ≤ |r| + U := by
        gcongr
        exact (mul_le_of_le_one_left (abs_nonneg u) hε.2).trans huabs
  have hexp : Real.exp (-((r + ε * u) ^ 2) / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg (r + ε * u))) (by norm_num)
  unfold sourceGaussianTubeFactor
  calc
    (2 * Real.pi)⁻¹ * Real.exp (-((r + ε * u) ^ 2) / 2) * |r + ε * u|
        ≤ (2 * Real.pi)⁻¹ * 1 * |r + ε * u| := by
          gcongr
    _ ≤ (2 * Real.pi)⁻¹ * (|r| + U) := by
      simpa using mul_le_mul_of_nonneg_left hradius (by positivity)

theorem rescaledOneCircleLikelihoodIntegrand_eq_profile
    {ε : ℝ} (hε : ε ≠ 0) (κ r : ℝ) (p : ℝ × ℝ) :
    rescaledOneCircleLikelihoodIntegrand κ r ε p =
      ((2 / Real.pi) * Real.exp
        (-2 * radiusSquared
          (rescaledActualMidpointTubeCentre κ r ε p.1 p.2))) *
        sourceGaussianTubeFactor r (ε * p.2) := by
  unfold rescaledOneCircleLikelihoodIntegrand
  rw [rescaled_actual_midpoint_kernel_exact hε]

theorem norm_rescaledOneCircleLikelihoodIntegrand_le_on_window
    {κ r U ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    {p : ℝ × ℝ} (hp : p ∈ oneCircleWindow U) :
    ‖rescaledOneCircleLikelihoodIntegrand κ r ε p‖ ≤
      oneCircleWindowMajorant r U := by
  have hkernelNonneg : 0 ≤ (2 / Real.pi) * Real.exp
      (-2 * radiusSquared
        (rescaledActualMidpointTubeCentre κ r ε p.1 p.2)) := by
    positivity
  have hkernelLe : (2 / Real.pi) * Real.exp
      (-2 * radiusSquared
        (rescaledActualMidpointTubeCentre κ r ε p.1 p.2)) ≤
      2 / Real.pi := by
    apply mul_le_of_le_one_right (by positivity)
    rw [Real.exp_le_one_iff]
    unfold radiusSquared
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (by positivity : 0 ≤
        (rescaledActualMidpointTubeCentre κ r ε p.1 p.2).1 ^ 2 +
          (rescaledActualMidpointTubeCentre κ r ε p.1 p.2).2 ^ 2)
  have hsourceNonneg := sourceGaussianTubeFactor_nonneg r (ε * p.2)
  have hsourceLe := sourceGaussianTubeFactor_le_on_window
    (r := r) hε hp.2
  rw [rescaledOneCircleLikelihoodIntegrand_eq_profile
    (ne_of_gt hε.1)]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hkernelNonneg hsourceNonneg)]
  calc
    (2 / Real.pi) * Real.exp
          (-2 * radiusSquared
            (rescaledActualMidpointTubeCentre κ r ε p.1 p.2)) *
        sourceGaussianTubeFactor r (ε * p.2)
        ≤ (2 / Real.pi) * sourceGaussianTubeFactor r (ε * p.2) :=
      mul_le_mul_of_nonneg_right hkernelLe hsourceNonneg
    _ ≤ (2 / Real.pi) * ((2 * Real.pi)⁻¹ * (|r| + U)) :=
      mul_le_mul_of_nonneg_left hsourceLe (by positivity)
    _ = oneCircleWindowMajorant r U := by
      unfold oneCircleWindowMajorant
      ring_nf

/-- Fixed-window dominated convergence for one genuine positive-radius
caustic circle.  This is a local denominator scaling atom: it retains the
source Gaussian factor, the exact tube Jacobian, and the actual midpoint
likelihood.  It does not sum circles or control the complementary source
region. -/
theorem oneCircleRescaledWindowContribution_tendsto
    {κ r U : ℝ} (hr : 0 < r) (_hU : 0 ≤ U)
    (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ) :
    Tendsto (fun ε : ℝ => oneCircleRescaledWindowContribution κ r U ε)
      (𝓝[>] 0)
      (𝓝 (∫ p in oneCircleWindow U,
        oneCircleLimitIntegrand κ r p ∂volume)) := by
  have hmeas : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable
        (rescaledOneCircleLikelihoodIntegrand κ r ε)
        (volume.restrict (oneCircleWindow U)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have heq : rescaledOneCircleLikelihoodIntegrand κ r ε = fun p =>
        ((2 / Real.pi) * Real.exp
          (-2 * radiusSquared
            (rescaledActualMidpointTubeCentre κ r ε p.1 p.2))) *
          sourceGaussianTubeFactor r (ε * p.2) := by
      funext p
      exact rescaledOneCircleLikelihoodIntegrand_eq_profile
        (ne_of_gt hε) κ r p
    rw [heq]
    have htube : Continuous (fun p : ℝ × ℝ =>
        causticTubeCoordinate r (p.1, ε * p.2)) := by
      unfold causticTubeCoordinate
      fun_prop
    have htwist : Continuous (affineRadialTwist κ) :=
      continuous_iff_continuousAt.mpr fun x =>
        (hasFDerivAt_affineRadialTwist κ x).continuousAt
    have hcenter : Continuous (fun p : ℝ × ℝ =>
        actualMidpointTubeCentre κ r ε p.1 p.2) := by
      unfold actualMidpointTubeCentre ouContractedInterpolation
      exact ((htube.const_smul (ouRetainedScale (ε ^ 2))).const_smul
        (1 - (1 / 2 : ℝ))).add
          ((htwist.comp htube).const_smul (1 / 2 : ℝ))
    have hrescaled : Continuous (fun p : ℝ × ℝ =>
        rescaledActualMidpointTubeCentre κ r ε p.1 p.2) := by
      unfold rescaledActualMidpointTubeCentre
      exact hcenter.const_smul ε⁻¹
    have hradiusContinuous : Continuous (fun p : ℝ × ℝ =>
        radiusSquared
          (rescaledActualMidpointTubeCentre κ r ε p.1 p.2)) := by
      unfold radiusSquared
      exact ((continuous_fst.comp hrescaled).pow 2).add
        ((continuous_snd.comp hrescaled).pow 2)
    have hsourceContinuous : Continuous (fun p : ℝ × ℝ =>
        sourceGaussianTubeFactor r (ε * p.2)) := by
      unfold sourceGaussianTubeFactor
      fun_prop
    exact (((continuous_const.mul
      (Real.continuous_exp.comp
        (continuous_const.mul hradiusContinuous))).mul
          hsourceContinuous).aestronglyMeasurable)
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ p ∂volume.restrict (oneCircleWindow U),
        ‖rescaledOneCircleLikelihoodIntegrand κ r ε p‖ ≤
          oneCircleWindowMajorant r U := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    filter_upwards [ae_restrict_mem (measurableSet_oneCircleWindow U)] with p hp
    exact norm_rescaledOneCircleLikelihoodIntegrand_le_on_window hε hp
  have hpointwise : ∀ᵐ p ∂volume.restrict (oneCircleWindow U),
      Tendsto (fun ε : ℝ =>
        rescaledOneCircleLikelihoodIntegrand κ r ε p)
        (𝓝[>] 0) (𝓝 (oneCircleLimitIntegrand κ r p)) :=
    Filter.Eventually.of_forall
      (rescaledOneCircleLikelihoodIntegrand_tendsto hr hradius)
  have hdom := tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ × ℝ => oneCircleWindowMajorant r U)
    hmeas hbound (integrableOn_oneCircleWindowMajorant r U) hpointwise
  simpa [oneCircleRescaledWindowContribution, Measure.restrict_apply,
    measurableSet_oneCircleWindow U] using hdom

/-- Quantitative eventual two-sided form of the fixed-window limit.  This is
the precise local upper/lower denominator statement available before proving
positivity of the limiting coefficient and removing the normal cutoff. -/
theorem eventually_oneCircleRescaledWindowContribution_twoSided
    {κ r U δ : ℝ} (hr : 0 < r) (hU : 0 ≤ U) (hδ : 0 < δ)
    (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∫ p in oneCircleWindow U,
          oneCircleLimitIntegrand κ r p ∂volume) - δ <
        oneCircleRescaledWindowContribution κ r U ε ∧
      oneCircleRescaledWindowContribution κ r U ε <
        (∫ p in oneCircleWindow U,
          oneCircleLimitIntegrand κ r p ∂volume) + δ := by
  have hnear := Metric.tendsto_nhds.mp
    (oneCircleRescaledWindowContribution_tendsto hr hU hradius) δ hδ
  filter_upwards [hnear] with ε hε
  rw [Real.dist_eq] at hε
  rcases abs_sub_lt_iff.mp hε with ⟨hupper, hlower⟩
  constructor <;> linarith

end

end VPSP.RadialTwistMidpointOneCircleGaussianScaling

#print axioms VPSP.RadialTwistMidpointOneCircleGaussianScaling.rescaledActualMidpointAxisCurve_tendsto_of_caustic
#print axioms VPSP.RadialTwistMidpointOneCircleGaussianScaling.rescaledActualMidpointTubeCentre_tendsto
#print axioms VPSP.RadialTwistMidpointOneCircleGaussianScaling.rescaled_actual_midpoint_kernel_exact
#print axioms VPSP.RadialTwistMidpointOneCircleGaussianScaling.rescaledOneCircleLikelihoodIntegrand_tendsto
#print axioms VPSP.RadialTwistMidpointOneCircleGaussianScaling.oneCircleRescaledWindowContribution_tendsto
#print axioms VPSP.RadialTwistMidpointOneCircleGaussianScaling.eventually_oneCircleRescaledWindowContribution_twoSided
