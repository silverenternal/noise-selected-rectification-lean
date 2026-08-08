import Research.NoiseSelectedRectification.P1RadialGeometricBudget
import Research.NoiseSelectedRectification.P1RadialCircleBranchLaw
import Research.NoiseSelectedRectification.P1GeometricPosteriorLaw
import Research.NoiseSelectedRectification.RadialTwistMidpointAdaptiveTubeSeries

/-!
# A uniform normal envelope for the radial P1 witness

The positive radial witness previously had two logically separate facts:
every caustic circle admits a local nonlinear normal window, and the
epsilon-dependent adaptive squared-radius tubes admit a circlewise majorant.
This module records the quantitative uniform part of the latter statement.

For the actual `kappa = pi` witness, every positive circle has radius at
least two.  Consequently the compact part and the Gaussian part of the
prelimit normal envelope are both dominated by one fixed integrable function
of the rescaled normal coordinate.  The only branch-dependent factor left is
the physical source Gaussian/tangential factor.  This is an actual
normal-coordinate estimate for the adaptive tubes; it is not a definition of
a chart-envelope mass and it does not claim a general nonlinear theorem.
-/

namespace VPSP.P1RadialUniformNormalEnvelope

open Filter Topology Set MeasureTheory
open VPSP.P1IntrinsicTubeBudget
open VPSP.P1GeometricPosteriorLaw
open VPSP.P1CountablePosteriorLaw
open VPSP.CleanStratumGaussianLocalization
open VPSP.CountableStratifiedGaussianPosteriorSelection
open VPSP.P1RadialIntrinsicGeometry
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistMidpointOneCirclePrelimitTail
open VPSP.RadialTwistMidpointOneCircleFullNormal
open VPSP.RadialTwistMidpointAdaptiveTubeSeries
open VPSP.RadialTwistMidpointLowEnergyWideningCover
open VPSP.RadialTwistMidpointPosteriorVelocity

noncomputable section

/-- A branch-independent integrable normal-coordinate envelope.  The compact
term is large enough for every physical positive circle, and the Gaussian
term uses the least available normal slope (`pi`). -/
def universalPositiveNormalEnvelope (u : ℝ) : ℝ :=
  (Icc (-(6 / Real.pi)) (6 / Real.pi)).indicator (fun _ : ℝ => 1) u +
    Real.exp (-(Real.pi ^ 2 / 2) * u ^ 2)

theorem universalPositiveNormalEnvelope_nonneg (u : ℝ) :
    0 ≤ universalPositiveNormalEnvelope u := by
  unfold universalPositiveNormalEnvelope
  exact add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (Real.exp_nonneg _)

theorem integrable_universalPositiveNormalEnvelope :
    Integrable universalPositiveNormalEnvelope volume := by
  unfold universalPositiveNormalEnvelope
  have hcompact : Integrable
      ((Icc (-(6 / Real.pi)) (6 / Real.pi)).indicator (fun _ : ℝ => (1 : ℝ)))
      volume := by
    exact (integrableOn_const (s := Icc (-(6 / Real.pi)) (6 / Real.pi))
      measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hgaussian : Integrable (fun u : ℝ =>
      Real.exp (-(Real.pi ^ 2 / 2) * u ^ 2)) volume := by
    exact integrable_exp_neg_mul_sq (by positivity)
  exact hcompact.add hgaussian

private theorem universal_compact_radius_bound {r : ℝ} (hr : 2 ≤ r) :
    2 * (r + r / 2) / oneCircleNormalSlope Real.pi r ≤ 6 / Real.pi := by
  have hrpos : 0 < r := by linarith
  unfold oneCircleNormalSlope
  rw [abs_of_pos Real.pi_pos]
  field_simp [Real.pi_ne_zero, ne_of_gt hrpos]
  nlinarith [mul_pos Real.pi_pos hrpos]

private theorem compact_interval_subset_universal {r : ℝ} (hr : 2 ≤ r) :
    Icc (-(2 * (r + r / 2) / oneCircleNormalSlope Real.pi r))
      (2 * (r + r / 2) / oneCircleNormalSlope Real.pi r) ⊆
      Icc (-(6 / Real.pi)) (6 / Real.pi) := by
  intro u hu
  have hbound := universal_compact_radius_bound hr
  constructor <;> linarith [hu.1, hu.2]

private theorem normal_slope_ge_pi {r : ℝ} (hr : 2 ≤ r) :
    Real.pi ≤ oneCircleNormalSlope Real.pi r := by
  unfold oneCircleNormalSlope
  rw [abs_of_pos Real.pi_pos]
  have hr2 : 4 ≤ r ^ 2 := by nlinarith
  nlinarith [mul_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4)]

/-- The actual one-circle prelimit normal envelope at the canonical adaptive
half-radius scale is bounded by a single reference density, uniformly over
the whole positive radial family. -/
theorem oneCirclePrelimitNormalEnvelope_le_universal
    {r u : ℝ} (hr : 2 ≤ r) :
    oneCirclePrelimitNormalEnvelope Real.pi r (r / 2) u ≤
      universalPositiveNormalEnvelope u := by
  let small : Set ℝ := Icc (-(2 * (r + r / 2) /
    oneCircleNormalSlope Real.pi r))
      (2 * (r + r / 2) / oneCircleNormalSlope Real.pi r)
  let large : Set ℝ := Icc (-(6 / Real.pi)) (6 / Real.pi)
  have hsubset : small ⊆ large := compact_interval_subset_universal hr
  have hcompact : small.indicator (fun _ : ℝ => (1 : ℝ)) u ≤
      large.indicator (fun _ : ℝ => (1 : ℝ)) u := by
    by_cases hu : u ∈ small
    · have hlarge : u ∈ large := hsubset hu
      simp [hu, hlarge]
    · rw [Set.indicator_of_notMem hu]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) u
  have hslope : Real.pi ≤ oneCircleNormalSlope Real.pi r := normal_slope_ge_pi hr
  have hslope_sq : Real.pi ^ 2 ≤ oneCircleNormalSlope Real.pi r ^ 2 := by
    nlinarith [Real.pi_pos, oneCircleNormalSlope_pos Real.pi_ne_zero
      (by linarith : 0 < r)]
  have hgaussian :
      Real.exp (-(oneCircleNormalSlope Real.pi r ^ 2 / 2) * u ^ 2) ≤
        Real.exp (-(Real.pi ^ 2 / 2) * u ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    nlinarith
  change small.indicator (fun _ : ℝ => (1 : ℝ)) u +
      Real.exp (-(oneCircleNormalSlope Real.pi r ^ 2 / 2) * u ^ 2) ≤
    large.indicator (fun _ : ℝ => (1 : ℝ)) u +
      Real.exp (-(Real.pi ^ 2 / 2) * u ^ 2)
  exact add_le_add hcompact hgaussian

/-- The normal part of the adaptive-tube likelihood has a true uniform
integrable envelope.  This isolates the physical radial Gaussian factor from
the local normal-coordinate calculation. -/
theorem norm_adaptiveTubeNormalIntegrand_le_uniform
    {r ε : ℝ} {n : ℤ} (hr : 2 ≤ r)
    (hradius : r ^ 2 = integerCausticRadiusSq Real.pi n)
    (hε : ε ∈ Ioc (0 : ℝ) (1 / 2))
    (hW : midpointAdaptiveSquaredRadiusWidth ε ≤ 1 / 2) (u : ℝ) :
    ‖adaptiveTubeNormalIntegrand Real.pi r ε u‖ ≤
      ((2 / Real.pi) * (2 * Real.pi)⁻¹ *
        (Real.exp (-(r ^ 2) / 8) * (3 * r / 2))) *
        universalPositiveNormalEnvelope u := by
  have hpre := norm_adaptiveTubeNormalIntegrand_le_prelimitMajorant
    (r := r) (ε := ε) (u := u) (by linarith : 1 ≤ r) hradius hε hW
  have hnormal := oneCirclePrelimitNormalEnvelope_le_universal (r := r) (u := u) hr
  have hprefactor : 0 ≤ (2 / Real.pi) * (2 * Real.pi)⁻¹ *
      (Real.exp (-(r ^ 2) / 8) * (3 * r / 2)) := by
    positivity
  unfold oneCirclePrelimitMajorant at hpre
  exact hpre.trans (mul_le_mul_of_nonneg_left hnormal hprefactor)

/-- The preceding inequality is genuinely branch-uniform for the actual
positive caustic circles. -/
theorem norm_positiveCausticAdaptiveNormalIntegrand_le_uniform
    (n : ℕ) {ε u : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) (1 / 2))
    (hW : midpointAdaptiveSquaredRadiusWidth ε ≤ 1 / 2) :
    ‖adaptiveTubeNormalIntegrand Real.pi
      (positiveCausticRadius Real.pi n) ε u‖ ≤
      ((2 / Real.pi) * (2 * Real.pi)⁻¹ *
        (Real.exp (-(positiveCausticRadiusSq Real.pi n) / 8) *
          (3 * positiveCausticRadius Real.pi n / 2))) *
        universalPositiveNormalEnvelope u := by
  have hr : 2 ≤ positiveCausticRadius Real.pi n :=
    positiveCausticRadius_ge_two Real.pi_pos n
  have hradius : positiveCausticRadius Real.pi n ^ 2 =
      integerCausticRadiusSq Real.pi (n : ℤ) := by
    rw [positiveCausticRadius_sq Real.pi_pos n,
      integerCausticRadiusSq_ofNat]
  have h := norm_adaptiveTubeNormalIntegrand_le_uniform
    (r := positiveCausticRadius Real.pi n) (n := (n : ℤ)) hr hradius hε hW u
  simpa [positiveCausticRadius_sq Real.pi_pos n] using h

/-- The branch-dependent prefactor in the uniform normal estimate is itself
summable.  This is the missing countable step for the *adaptive* radial
normal-coordinate envelope: the universal normal density carries no hidden
branch index, while the remaining physical source-radius factor has an
explicit polynomial--Gaussian tail. -/
theorem summable_positiveCausticRadius_mul_exp_eighth :
    Summable (fun n : ℕ =>
      positiveCausticRadius Real.pi n *
        Real.exp (-(positiveCausticRadiusSq Real.pi n) / 8)) := by
  let C : ℝ := Real.exp (-(5 : ℝ) / 8)
  have hzero : Summable (fun n : ℕ => Real.exp (-(1 / 4 : ℝ) * (n : ℝ))) := by
    simpa only [pow_zero, one_mul] using
      (Real.summable_pow_mul_exp_neg_nat_mul 0 (by norm_num : (0 : ℝ) < 1 / 4))
  have hone : Summable (fun n : ℕ =>
      (n : ℝ) * Real.exp (-(1 / 4 : ℝ) * (n : ℝ))) := by
    simpa only [pow_one] using
      (Real.summable_pow_mul_exp_neg_nat_mul 1 (by norm_num : (0 : ℝ) < 1 / 4))
  have hmajorant : Summable (fun n : ℕ =>
      positiveCausticRadiusSq Real.pi n *
        Real.exp (-(positiveCausticRadiusSq Real.pi n) / 8)) := by
    have hsum := (hzero.mul_left (5 * C)).add (hone.mul_left (2 * C))
    refine hsum.congr ?_
    intro n
    have hR : positiveCausticRadiusSq Real.pi n = 5 + 2 * (n : ℝ) := by
      unfold positiveCausticRadiusSq
      field_simp [Real.pi_ne_zero]
      ring
    have hexp : Real.exp (-(positiveCausticRadiusSq Real.pi n) / 8) =
        C * Real.exp (-(1 / 4 : ℝ) * (n : ℝ)) := by
      rw [hR]
      change Real.exp (-(5 + 2 * (n : ℝ)) / 8) =
        Real.exp (-(5 : ℝ) / 8) * Real.exp (-(1 / 4 : ℝ) * (n : ℝ))
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp, hR]
    ring
  apply hmajorant.of_nonneg_of_le
  · intro n
    exact mul_nonneg (positiveCausticRadius_pos Real.pi_pos n).le
      (Real.exp_nonneg _)
  · intro n
    have hR : 4 ≤ positiveCausticRadiusSq Real.pi n :=
      positiveCausticRadiusSq_ge_four Real.pi_pos n
    have hsqrt : positiveCausticRadius Real.pi n ≤
        positiveCausticRadiusSq Real.pi n := by
      unfold positiveCausticRadius
      rw [Real.sqrt_le_iff]
      constructor
      · linarith
      · nlinarith
    exact mul_le_mul_of_nonneg_right hsqrt (Real.exp_nonneg _)

/-- Summability of the full branch prefactor in the uniform adaptive normal
envelope.  Together with `integrable_universalPositiveNormalEnvelope`, this
is a literal countably summable pointwise normal-coordinate majorant. -/
theorem summable_positiveCausticAdaptiveUniformPrefactor :
    Summable (fun n : ℕ =>
      ((2 / Real.pi) * (2 * Real.pi)⁻¹ *
        (Real.exp (-(positiveCausticRadiusSq Real.pi n) / 8) *
          (3 * positiveCausticRadius Real.pi n / 2)))) := by
  have hbase := summable_positiveCausticRadius_mul_exp_eighth
  have hscaled := hbase.mul_left ((2 / Real.pi) * (2 * Real.pi)⁻¹ * (3 / 2))
  refine hscaled.congr ?_
  intro n
  ring

/-! ## Reconnecting the adaptive envelope to physical tube geometry -/

/-- The physical annular radius times the actual normal scale is also
*upper* bounded by the circle radius in the explicit `kappa = pi` witness.
Together with the lower bound from `P1RadialIntrinsicGeometry`, this pins down
the exact scale at which the normal integration cancels the circle-length
factor. -/
theorem positiveCausticTubeRadius_mul_normalScale_le_linear
    (n : ℕ) :
    positiveCausticGeometricTubeRadius Real.pi n *
        positiveCausticNormalScale Real.pi n ≤
      Real.pi * positiveCausticRadius Real.pi n / 16 := by
  let r := positiveCausticRadius Real.pi n
  let r' := positiveCausticRadius Real.pi (n + 1)
  have hr : 0 < r := by simpa [r] using positiveCausticRadius_pos Real.pi_pos n
  have hr' : 0 < r' := by
    simpa [r'] using positiveCausticRadius_pos Real.pi_pos (n + 1)
  have hle : r ≤ r' := by
    simpa [r, r'] using positiveCausticRadius_le_succ Real.pi_pos n
  have hidentity :
      positiveCausticGeometricTubeRadius Real.pi n *
          positiveCausticNormalScale Real.pi n =
        Real.pi * r ^ 2 / (16 * r') := by
    unfold positiveCausticGeometricTubeRadius positiveCausticNormalScale
    change (Real.pi / (4 * Real.pi * r')) * (Real.pi * r ^ 2 / 4) =
      Real.pi * r ^ 2 / (16 * r')
    field_simp [Real.pi_ne_zero, ne_of_gt hr']
    ring
  rw [hidentity]
  have hnum : 0 ≤ Real.pi * r ^ 2 :=
    mul_nonneg Real.pi_pos.le (sq_nonneg r)
  have hden : 0 < 16 * r := by positivity
  have hden_le : 16 * r ≤ 16 * r' := by gcongr
  calc
    Real.pi * r ^ 2 / (16 * r') ≤ Real.pi * r ^ 2 / (16 * r) :=
      div_le_div_of_nonneg_left hnum hden hden_le
    _ = Real.pi * r / 16 := by
      field_simp [ne_of_gt hr]

/-- The fixed analytic constant obtained by integrating the actual adaptive
normal majorant.  It is not a learned or posterior-derived coefficient. -/
def adaptiveNormalEnvelopeConstant : ℝ :=
  ((2 / Real.pi) * (2 * Real.pi)⁻¹ *
    ((3 / 2 : ℝ) * (24 + 2 * Real.sqrt (2 * Real.pi))) / Real.pi) *
      (Real.pi / 16)

theorem adaptiveNormalEnvelopeConstant_nonneg :
    0 ≤ adaptiveNormalEnvelopeConstant := by
  unfold adaptiveNormalEnvelopeConstant
  positivity

/-- Physical factorwise geometry sized for the *prelimit* adaptive envelope.
The tangential term is the true Gaussian circle-length factor times the
fixed normal-integration constant above.  The normal radius and normal
Jacobian are exactly the independently proved annular radius and midpoint
normal scale. -/
def positiveCausticAdaptiveEnvelopeGeometry : GaussianTubeGeometry where
  normalRadius := positiveCausticGeometricTubeRadius Real.pi
  normalJacobianLower := positiveCausticNormalScale Real.pi
  weightedTangentialSize := fun n => adaptiveNormalEnvelopeConstant *
    positiveCausticRadius Real.pi n *
      Real.exp (-(positiveCausticRadiusSq Real.pi n) / 8)
  overlapMultiplicity := fun _ => 1
  normalRadius_pos := positiveCausticGeometricTubeRadius_pos Real.pi_pos
  normalJacobianLower_pos := positiveCausticNormalScale_pos Real.pi_pos
  weightedTangentialSize_nonneg := fun n =>
    mul_nonneg (mul_nonneg adaptiveNormalEnvelopeConstant_nonneg
      (positiveCausticRadius_pos Real.pi_pos n).le) (Real.exp_nonneg _)
  overlapMultiplicity_nonneg := fun _ => zero_le_one

/-- The actual prelimit normal-majorant mass on every positive caustic circle
is bounded by the budget made from physical radius, normal scale, source
circle length and the fixed analytic normal constant.  This is the radial
instance of the chart-envelope inequality; it does not assume an integrated
branch majorant. -/
theorem integral_oneCirclePrelimitMajorant_le_adaptiveTubeBudget
    (n : ℕ) :
    (∫ u : ℝ, oneCirclePrelimitMajorant Real.pi
      (positiveCausticRadius Real.pi n)
      (positiveCausticRadius Real.pi n / 2) u ∂volume) ≤
      gaussianTubeBudget positiveCausticAdaptiveEnvelopeGeometry n := by
  let r := positiveCausticRadius Real.pi n
  let D := positiveCausticGeometricTubeRadius Real.pi n *
    positiveCausticNormalScale Real.pi n
  let K : ℝ := (2 / Real.pi) * (2 * Real.pi)⁻¹ *
    ((3 / 2 : ℝ) * (24 + 2 * Real.sqrt (2 * Real.pi))) / Real.pi
  have hr : 0 < r := by simpa [r] using positiveCausticRadius_pos Real.pi_pos n
  have hr2 : 2 ≤ r := by simpa [r] using positiveCausticRadius_ge_two Real.pi_pos n
  have hphase := integral_oneCirclePrelimitMajorant_le Real.pi_ne_zero hr hr2
    (by positivity : 0 ≤ r / 2) (le_rfl : r / 2 ≤ r / 2)
  have hphase_def : oneCircleNormalPhaseMajorant Real.pi r =
      K * Real.exp (-(r ^ 2) / 8) := by
    unfold oneCircleNormalPhaseMajorant K
    rw [abs_of_pos Real.pi_pos]
  have hDpos : 0 < D := by
    dsimp [D]
    exact mul_pos (positiveCausticGeometricTubeRadius_pos Real.pi_pos n)
      (positiveCausticNormalScale_pos Real.pi_pos n)
  have hDupper : D ≤ Real.pi * r / 16 := by
    simpa [D, r] using positiveCausticTubeRadius_mul_normalScale_le_linear n
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hE : 0 ≤ Real.exp (-(r ^ 2) / 8) := Real.exp_nonneg _
  have hratio : K * Real.exp (-(r ^ 2) / 8) ≤
      (K * (Real.pi / 16) * r * Real.exp (-(r ^ 2) / 8)) / D := by
    have hscale : D ≤ Real.pi * r / 16 := hDupper
    have hscale_pos : 0 < Real.pi * r / 16 := by positivity
    have hleft : 0 ≤ K * Real.exp (-(r ^ 2) / 8) := mul_nonneg hK hE
    have hrewrite : K * Real.exp (-(r ^ 2) / 8) =
        (K * (Real.pi / 16) * r * Real.exp (-(r ^ 2) / 8)) /
          (Real.pi * r / 16) := by
      field_simp [Real.pi_ne_zero, ne_of_gt hr]
    rw [hrewrite]
    exact div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg (mul_nonneg hK (by positivity)) hr.le) hE)
      hDpos hscale
  rw [hphase_def] at hphase
  calc
    (∫ u : ℝ, oneCirclePrelimitMajorant Real.pi r (r / 2) u ∂volume) ≤
        K * Real.exp (-(r ^ 2) / 8) := hphase
    _ ≤ (K * (Real.pi / 16) * r * Real.exp (-(r ^ 2) / 8)) / D := hratio
    _ = gaussianTubeBudget positiveCausticAdaptiveEnvelopeGeometry n := by
      unfold gaussianTubeBudget positiveCausticAdaptiveEnvelopeGeometry
      dsimp [adaptiveNormalEnvelopeConstant, K, D, r]
      rw [positiveCausticRadius_sq Real.pi_pos n]
      ring

/-- The physical adaptive-envelope budget is summable.  Its proof uses the
independent lower tube-radius/normal-scale estimate and the explicitly proved
`r_n exp(-r_n^2/8)` tail, so neither a posterior coefficient nor a branchwise
envelope sequence is imported as a hypothesis. -/
theorem summable_gaussianTubeBudget_positiveCausticAdaptiveEnvelopeGeometry :
    Summable (gaussianTubeBudget positiveCausticAdaptiveEnvelopeGeometry) := by
  let C : ℝ := Real.pi / (8 * (1 + Real.pi / (4 * Real.pi)))
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hmajorant : Summable (fun n : ℕ =>
      (adaptiveNormalEnvelopeConstant / C) *
        (positiveCausticRadius Real.pi n *
          Real.exp (-(positiveCausticRadiusSq Real.pi n) / 8))) :=
    summable_positiveCausticRadius_mul_exp_eighth.mul_left _
  apply hmajorant.of_norm_bounded
  intro n
  have hbudget_nonneg : 0 ≤ gaussianTubeBudget positiveCausticAdaptiveEnvelopeGeometry n :=
    gaussianTubeBudget_nonneg _ _
  rw [Real.norm_of_nonneg hbudget_nonneg]
  have hDlower : C ≤
      positiveCausticGeometricTubeRadius Real.pi n *
        positiveCausticNormalScale Real.pi n := by
    simpa [C] using positiveCausticTubeRadius_mul_normalScale_ge Real.pi_pos n
  have hnum : 0 ≤ adaptiveNormalEnvelopeConstant *
      positiveCausticRadius Real.pi n *
      Real.exp (-(positiveCausticRadiusSq Real.pi n) / 8) := by
    exact mul_nonneg
      (mul_nonneg adaptiveNormalEnvelopeConstant_nonneg
        (positiveCausticRadius_pos Real.pi_pos n).le)
      (Real.exp_nonneg _)
  have hbound :
      (adaptiveNormalEnvelopeConstant * positiveCausticRadius Real.pi n *
        Real.exp (-(positiveCausticRadiusSq Real.pi n) / 8)) /
        (positiveCausticGeometricTubeRadius Real.pi n *
          positiveCausticNormalScale Real.pi n) ≤
      (adaptiveNormalEnvelopeConstant * positiveCausticRadius Real.pi n *
        Real.exp (-(positiveCausticRadiusSq Real.pi n) / 8)) / C :=
    div_le_div_of_nonneg_left hnum hC hDlower
  change ((1 : ℝ) * (adaptiveNormalEnvelopeConstant *
      positiveCausticRadius Real.pi n *
      Real.exp (-(positiveCausticRadiusSq Real.pi n) / 8))) /
      (positiveCausticGeometricTubeRadius Real.pi n *
        positiveCausticNormalScale Real.pi n) ≤
      (adaptiveNormalEnvelopeConstant / C) *
        (positiveCausticRadius Real.pi n *
          Real.exp (-(positiveCausticRadiusSq Real.pi n) / 8))
  calc
    ((1 : ℝ) * (adaptiveNormalEnvelopeConstant * positiveCausticRadius Real.pi n *
        Real.exp (-(positiveCausticRadiusSq Real.pi n) / 8))) /
        (positiveCausticGeometricTubeRadius Real.pi n *
          positiveCausticNormalScale Real.pi n) =
        (adaptiveNormalEnvelopeConstant * positiveCausticRadius Real.pi n *
          Real.exp (-(positiveCausticRadiusSq Real.pi n) / 8)) /
          (positiveCausticGeometricTubeRadius Real.pi n *
            positiveCausticNormalScale Real.pi n) := by ring
    _ ≤ (adaptiveNormalEnvelopeConstant * positiveCausticRadius Real.pi n *
          Real.exp (-(positiveCausticRadiusSq Real.pi n) / 8)) / C := hbound
    _ = (adaptiveNormalEnvelopeConstant / C) *
        (positiveCausticRadius Real.pi n *
          Real.exp (-(positiveCausticRadiusSq Real.pi n) / 8)) := by ring

/-! ## A concrete clean-chart instantiation, not just a budget estimate -/

/-- The actual normal-coordinate profile for the positive radial tail.  It is
zero away from the small-noise regime in which the adaptive geometric window
has been proved.  This definition does not alter the `epsilon -> 0+` object;
it makes the chart family total in its noise argument, as required by the
general selector interface. -/
def adaptivePositiveNormalProfile (epsilon : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  if epsilon ∈ Ioc (0 : ℝ) (1 / 2) ∧
      midpointAdaptiveSquaredRadiusWidth epsilon ≤ 1 / 2 then
    adaptiveTubeNormalIntegrand Real.pi (positiveCausticRadius Real.pi n) epsilon u
  else 0

/-- The radial adaptive normal family is a literal instance of the generic
clean-chart interface.  Its profiles, limits, and envelopes are all concrete
functions derived from the actual posterior coordinate calculation; no
summable envelope field is supplied to this structure. -/
def adaptivePositiveNormalFamily :
    IntrinsicCleanChartFamily (X := ℝ) (volume : Measure ℝ) where
  minimumCodimension := 1
  codimension := fun _ => 1
  minimum_le := fun _ => le_rfl
  minimum_attained := ⟨0, rfl⟩
  profile := adaptivePositiveNormalProfile
  limitingProfile := fun n => oneCircleNormalLimitProfile Real.pi
    (positiveCausticRadius Real.pi n)
  envelope := fun n => oneCirclePrelimitMajorant Real.pi
    (positiveCausticRadius Real.pi n)
    (positiveCausticRadius Real.pi n / 2)
  profile_nonneg := by
    intro epsilon n u
    unfold adaptivePositiveNormalProfile
    split_ifs with hwindow
    · unfold adaptiveTubeNormalIntegrand
      by_cases hu : u ∈ adaptiveSquaredRadiusNormalSet
        (positiveCausticRadius Real.pi n) epsilon
      · rw [Set.indicator_of_mem hu]
        exact VPSP.P1RadialCircleBranchLaw.rescaledOneCircleLikelihoodIntegrand_nonneg
          hwindow.1.1 _ 0 u
      · rw [Set.indicator_of_notMem hu]
    · exact le_rfl
  profile_measurable := by
    intro epsilon n
    unfold adaptivePositiveNormalProfile
    split_ifs with hwindow
    · exact ((continuous_rescaledOneCircleLikelihoodIntegrand_of_ne
        (ne_of_gt hwindow.1.1) Real.pi (positiveCausticRadius Real.pi n)).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable.indicator
          (measurableSet_adaptiveSquaredRadiusNormalSet
            (positiveCausticRadius Real.pi n) epsilon)
    · exact aestronglyMeasurable_const
  envelope_integrable := by
    intro n
    exact integrable_oneCirclePrelimitMajorant Real.pi_ne_zero
      (positiveCausticRadius_pos Real.pi_pos n)
  envelope_nonneg := by
    intro n u
    unfold oneCirclePrelimitMajorant
    apply mul_nonneg
    · apply mul_nonneg
      · exact mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le)
          (inv_nonneg.mpr (by positivity))
      · exact mul_nonneg (Real.exp_nonneg _)
          (by positivity [positiveCausticRadius_pos Real.pi_pos n])
    · exact oneCirclePrelimitNormalEnvelope_nonneg _ _ _ _
  profile_le_envelope := by
    intro epsilon hepsilon _ n u
    unfold adaptivePositiveNormalProfile
    split_ifs with hwindow
    · exact norm_adaptiveTubeNormalIntegrand_le_prelimitMajorant
        (by linarith [positiveCausticRadius_ge_two Real.pi_pos n])
        (by
          rw [positiveCausticRadius_sq Real.pi_pos n,
            integerCausticRadiusSq_ofNat])
        hwindow.1 hwindow.2
    · rw [norm_zero]
      unfold oneCirclePrelimitMajorant
      apply mul_nonneg
      · apply mul_nonneg
        · exact mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le)
            (inv_nonneg.mpr (by positivity))
        · exact mul_nonneg (Real.exp_nonneg _)
            (by positivity [positiveCausticRadius_pos Real.pi_pos n])
      · exact oneCirclePrelimitNormalEnvelope_nonneg _ _ _ _
  profile_tendsto := by
    intro n
    filter_upwards with u
    have hr : 0 < positiveCausticRadius Real.pi n :=
      positiveCausticRadius_pos Real.pi_pos n
    have hradius : positiveCausticRadius Real.pi n ^ 2 ∈
        midpointCausticRadiusSqSet Real.pi := by
      rw [positiveCausticRadius_sq Real.pi_pos n]
      exact positiveCausticRadiusSq_mem Real.pi_pos n
    have hbase := adaptiveTubeNormalIntegrand_tendsto hr hradius u
    apply hbase.congr'
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
      midpointAdaptiveSquaredRadiusWidth_tendsto_zero.eventually
        (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with epsilon hepsilon hwidth
    unfold adaptivePositiveNormalProfile
    exact (if_pos (And.intro hepsilon hwidth)).symm
  coefficient_pos := by
    intro n
    rw [integral_oneCircleNormalLimitProfile]
    unfold oneCircleFullNormalCoefficient
    have hr : 0 < positiveCausticRadius Real.pi n :=
      positiveCausticRadius_pos Real.pi_pos n
    positivity

/-- The positive radial tail now satisfies the generic geometric certificate
with no primitive countable envelope hypothesis: the preceding actual
normal-coordinate calculation supplies the branch inequality, and the
factorwise physical tube budget supplies summability. -/
theorem adaptivePositiveNormalCertificate :
    GaussianTubeCertificate adaptivePositiveNormalFamily
      positiveCausticAdaptiveEnvelopeGeometry where
  chart_envelope_le_budget := by
    intro n
    exact integral_oneCirclePrelimitMajorant_le_adaptiveTubeBudget n
  budget_summable :=
    summable_gaussianTubeBudget_positiveCausticAdaptiveEnvelopeGeometry

/-- The derived certificate gives the generic selector its simultaneous
countable chart control for the actual radial adaptive normal profiles. -/
theorem summable_chartEnvelopeMass_adaptivePositiveNormalFamily :
    Summable (VPSP.P1IntrinsicTubeBudget.chartEnvelopeMass
      adaptivePositiveNormalFamily) := by
  exact summable_chartEnvelopeMass_of_gaussianTubeCertificate
    adaptivePositiveNormalFamily positiveCausticAdaptiveEnvelopeGeometry
      adaptivePositiveNormalCertificate

/-- The concrete radial certificate is strong enough to activate the generic
total-variation posterior-law theorem.  This is a theorem about the actual
adaptive normal-coordinate branch contributions on the infinite positive
tail; the finite negative prefix and ambient-plane complement are handled by
the separate radial posterior modules. -/
theorem adaptivePositiveNormal_localizedPosterior_totalVariation_tendsto :
    Tendsto
      (fun epsilon : ℝ => branchTotalVariation
        (posteriorWeight
          (localizedContribution
            (adaptivePositiveNormalFamily.toCountableCleanChartFamily
              positiveCausticAdaptiveEnvelopeGeometry
              adaptivePositiveNormalCertificate)) epsilon)
        (selectedWeight
          (toCountableStratifiedData
            (adaptivePositiveNormalFamily.toCountableCleanChartFamily
              positiveCausticAdaptiveEnvelopeGeometry
              adaptivePositiveNormalCertificate))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  exact localizedPosterior_totalVariation_tendsto_of_gaussianTubeCertificate
    adaptivePositiveNormalFamily positiveCausticAdaptiveEnvelopeGeometry
      adaptivePositiveNormalCertificate

end

end VPSP.P1RadialUniformNormalEnvelope

#print axioms VPSP.P1RadialUniformNormalEnvelope.integrable_universalPositiveNormalEnvelope
#print axioms VPSP.P1RadialUniformNormalEnvelope.oneCirclePrelimitNormalEnvelope_le_universal
#print axioms VPSP.P1RadialUniformNormalEnvelope.norm_adaptiveTubeNormalIntegrand_le_uniform
#print axioms VPSP.P1RadialUniformNormalEnvelope.summable_positiveCausticAdaptiveUniformPrefactor
#print axioms VPSP.P1RadialUniformNormalEnvelope.integral_oneCirclePrelimitMajorant_le_adaptiveTubeBudget
#print axioms VPSP.P1RadialUniformNormalEnvelope.summable_gaussianTubeBudget_positiveCausticAdaptiveEnvelopeGeometry
#print axioms VPSP.P1RadialUniformNormalEnvelope.summable_chartEnvelopeMass_adaptivePositiveNormalFamily
#print axioms VPSP.P1RadialUniformNormalEnvelope.adaptivePositiveNormal_localizedPosterior_totalVariation_tendsto
