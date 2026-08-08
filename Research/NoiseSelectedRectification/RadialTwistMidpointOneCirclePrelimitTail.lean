import Research.NoiseSelectedRectification.RadialTwistMidpointOneCircleFullNormal
import Research.NoiseSelectedRectification.PlanarEnergyNormBridge

/-!
# Prelimit normal-tail control for one midpoint caustic circle

This file transfers the proved two-sided zero-noise normal comparison to the
actual positive-refresh midpoint centre.  The OU contraction error is kept
explicit and is quadratic in `ε`; after division by `ε` it becomes a bounded
shift of the linear normal coordinate.  This is the geometric parent for a
uniformly integrable prelimit normal majorant.
-/

namespace VPSP.RadialTwistMidpointOneCirclePrelimitTail

open Filter Topology Set MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCoreJacobian
open VPSP.RadialTwistDissipation
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistMidpointPosteriorVelocity
open VPSP.RadialTwistMidpointCausticLinearization
open VPSP.RadialTwistMidpointCausticCircleNormalRemainder
open VPSP.RadialTwistMidpointCausticTubeCoordinates
open VPSP.RadialTwistMidpointOneCircleGaussianScaling
open VPSP.RadialTwistMidpointOneCircleFullNormal
open VPSP.PlanarEnergyNormBridge

noncomputable section

theorem abs_sqrt_one_sub_sq_sub_one_le_sq
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    |Real.sqrt (1 - ε ^ 2) - 1| ≤ ε ^ 2 := by
  have hnonneg : 0 ≤ 1 - ε ^ 2 := by
    have hfactor : 0 ≤ (1 - ε) * (1 + ε) :=
      mul_nonneg (sub_nonneg.mpr hε.2)
        (add_nonneg zero_le_one (le_of_lt hε.1))
    nlinarith
  have hsqrtSq := Real.sq_sqrt hnonneg
  have hsqrtNonneg := Real.sqrt_nonneg (1 - ε ^ 2)
  have hsqrtLe : Real.sqrt (1 - ε ^ 2) ≤ 1 := by
    exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ε])
  rw [abs_of_nonpos (sub_nonpos.mpr hsqrtLe)]
  nlinarith [mul_nonneg hsqrtNonneg (sub_nonneg.mpr hsqrtLe)]

/-- The actual positive-refresh rescaled centre retains a linear normal lower
bound, up to one fixed additive shift.  The constants are uniform in the
angular coordinate and in all physical tube points `|εu|≤δ`. -/
theorem exists_actual_rescaledCentre_normal_lower
    {κ r : ℝ} (hκ : κ ≠ 0) (hr : 0 < r)
    (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ) :
    ∃ δ > 0, δ ≤ r / 2 ∧
      δ ≤ Real.pi / (4 * |κ| * r) ∧
      ∀ {ε : ℝ}, ε ∈ Ioc (0 : ℝ) 1 →
        ∀ φ u : ℝ, |ε * u| ≤ δ →
          (|κ| * r ^ 2 / 4) * |u| - (r + δ) ≤
            ‖rescaledActualMidpointTubeCentre κ r ε φ u‖ := by
  obtain ⟨ρ, hρ, hlinear⟩ :=
    exists_circleUniform_midpointOutput_linear_normal_comparison
      hκ hr hradius
  let δ := min ρ (min (r / 2) (Real.pi / (4 * |κ| * r)))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro ε hε φ u hu
  let x : ℝ × ℝ := rotate φ (r, 0)
  let y : ℝ × ℝ := causticTubeCoordinate r (φ, ε * u)
  have hx : radiusSquared x = r ^ 2 := by
    unfold x
    rw [radiusSquared_rotate]
    simp [radiusSquared]
  have hy : y = ((r + ε * u) / r) • x := by
    unfold y x causticTubeCoordinate
    ext <;> simp [rotate, smul_eq_mul] <;>
      field_simp [ne_of_gt hr]
  have huρ : |ε * u| ≤ ρ := hu.trans (min_le_left _ _)
  have huHalf : |ε * u| ≤ r / 2 :=
    hu.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hradiusPos : 0 < r + ε * u := by
    have hneg : -(r / 2) ≤ ε * u := neg_le_of_abs_le huHalf
    linarith
  have hmid := (hlinear x hx (ε * u) huρ).1
  rw [← hy] at hmid
  have hyradius : |r + ε * u| ≤ r + δ := by
    calc
      |r + ε * u| ≤ |r| + |ε * u| := abs_add_le _ _
      _ ≤ r + δ := by rw [abs_of_pos hr]; gcongr
  have hynorm : ‖y‖ ≤ 2 * (r + δ) := by
    rw [hy]
    have haxis : ‖((r + ε * u) / r) • (r, (0 : ℝ))‖ =
        |r + ε * u| := by
      simp [Prod.norm_def, Real.norm_eq_abs, abs_of_pos hr,
        abs_of_pos hradiusPos]
      have hcancel : (r + ε * u) / r * r = r + ε * u := by
        field_simp [ne_of_gt hr]
      rw [hcancel, max_eq_left (le_of_lt hradiusPos)]
    calc
      ‖((r + ε * u) / r) • rotate φ (r, 0)‖ =
          ‖rotate φ (((r + ε * u) / r) • (r, 0))‖ := by
            rw [rotate_smul]
      _ ≤ 2 * ‖((r + ε * u) / r) • (r, 0)‖ :=
        norm_rotate_le_two_mul_norm _ _
      _ ≤ 2 * (r + δ) := by rw [haxis]; gcongr
  let correction : ℝ × ℝ :=
    ((1 / 2 : ℝ) * (Real.sqrt (1 - ε ^ 2) - 1)) • y
  have hcorrection : ‖correction‖ ≤ ε ^ 2 * (r + δ) := by
    unfold correction
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have hsqrt := abs_sqrt_one_sub_sq_sub_one_le_sq hε
    have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [hhalf]
    calc
      (1 / 2) * |Real.sqrt (1 - ε ^ 2) - 1| * ‖y‖
          ≤ (1 / 2) * (ε ^ 2) * (2 * (r + δ)) := by gcongr
      _ = ε ^ 2 * (r + δ) := by ring
  have hdecomp : actualMidpointTubeCentre κ r ε φ u =
      midpointInterpolation κ y + correction := by
    have hsub :=
      ouContractedInterpolation_sub_straightInterpolation
        κ (ε ^ 2) (1 / 2 : ℝ) y
    rw [← midpointInterpolation_eq_straightInterpolation] at hsub
    have heq := sub_eq_iff_eq_add.mp hsub
    unfold actualMidpointTubeCentre
    change ouContractedInterpolation κ (ε ^ 2) (1 / 2 : ℝ) y = _
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] at heq
    simpa [correction, ouRetainedScale, add_comm] using heq
  have hlower : ‖midpointInterpolation κ y‖ - ‖correction‖ ≤
      ‖actualMidpointTubeCentre κ r ε φ u‖ := by
    rw [hdecomp]
    have htri : ‖midpointInterpolation κ y‖ ≤
        ‖midpointInterpolation κ y + correction‖ + ‖correction‖ := by
      calc
        ‖midpointInterpolation κ y‖ =
            ‖(midpointInterpolation κ y + correction) - correction‖ := by
              congr 1
              abel
        _ ≤ ‖midpointInterpolation κ y + correction‖ + ‖correction‖ :=
          norm_sub_le _ _
    linarith
  have hactual :
      (|κ| * r ^ 2 / 4) * |ε * u| - ε ^ 2 * (r + δ) ≤
        ‖actualMidpointTubeCentre κ r ε φ u‖ := by
    linarith
  have hscale : ‖rescaledActualMidpointTubeCentre κ r ε φ u‖ =
      ε⁻¹ * ‖actualMidpointTubeCentre κ r ε φ u‖ := by
    unfold rescaledActualMidpointTubeCentre
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε.1)]
  have hεinv : 0 ≤ ε⁻¹ := (inv_pos.mpr hε.1).le
  have hscaled := mul_le_mul_of_nonneg_left hactual hεinv
  have hεabs : |ε * u| = ε * |u| := by
    rw [abs_mul, abs_of_pos hε.1]
  rw [hεabs] at hscaled
  have hleft :
      ε⁻¹ * ((|κ| * r ^ 2 / 4) * (ε * |u|) - ε ^ 2 * (r + δ)) =
        (|κ| * r ^ 2 / 4) * |u| - ε * (r + δ) := by
    field_simp [ne_of_gt hε.1]
  rw [hleft, ← hscale] at hscaled
  have hεB : ε * (r + δ) ≤ r + δ := by
    apply mul_le_of_le_one_left
    · linarith
    · exact hε.2
  linarith

/-- Slope of the one-circle normal lower comparison.  It is strictly positive
for every genuine positive-radius caustic circle. -/
def oneCircleNormalSlope (κ r : ℝ) : ℝ := |κ| * r ^ 2 / 4

/-- Integrable normal envelope used before removing the physical tube.  The
compact summand controls the bounded central normal region, while the
Gaussian summand controls its complement. -/
def oneCirclePrelimitNormalEnvelope (κ r δ u : ℝ) : ℝ :=
  let A := oneCircleNormalSlope κ r
  let B := r + δ
  (Icc (-(2 * B / A)) (2 * B / A)).indicator (fun _ : ℝ => 1) u +
    Real.exp (-(A ^ 2 / 2) * u ^ 2)

/-- Full source/kernel prefactor multiplying the normal envelope. -/
def oneCirclePrelimitMajorant (κ r δ u : ℝ) : ℝ :=
  ((2 / Real.pi) * (2 * Real.pi)⁻¹ *
    (Real.exp (-(r ^ 2) / 8) * (3 * r / 2))) *
    oneCirclePrelimitNormalEnvelope κ r δ u

theorem oneCircleNormalSlope_pos
    {κ r : ℝ} (hκ : κ ≠ 0) (hr : 0 < r) :
    0 < oneCircleNormalSlope κ r := by
  unfold oneCircleNormalSlope
  positivity

theorem oneCirclePrelimitNormalEnvelope_nonneg
    (κ r δ u : ℝ) :
    0 ≤ oneCirclePrelimitNormalEnvelope κ r δ u := by
  unfold oneCirclePrelimitNormalEnvelope
  exact add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (Real.exp_nonneg _)

theorem integrable_oneCirclePrelimitNormalEnvelope
    {κ r δ : ℝ} (hκ : κ ≠ 0) (hr : 0 < r) :
    Integrable (oneCirclePrelimitNormalEnvelope κ r δ) volume := by
  let A := oneCircleNormalSlope κ r
  let B := r + δ
  have hA : 0 < A := oneCircleNormalSlope_pos hκ hr
  have hcompact : Integrable
      ((Icc (-(2 * B / A)) (2 * B / A)).indicator
        (fun _ : ℝ => (1 : ℝ))) volume := by
    exact (integrableOn_const (s := Icc (-(2 * B / A)) (2 * B / A))
      measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hgaussian : Integrable
      (fun u : ℝ => Real.exp (-(A ^ 2 / 2) * u ^ 2)) volume := by
    simpa only using
      (integrable_exp_neg_mul_sq (b := A ^ 2 / 2) (by positivity))
  change Integrable (fun u : ℝ =>
    (Icc (-(2 * B / A)) (2 * B / A)).indicator
        (fun _ : ℝ => 1) u +
      Real.exp (-(A ^ 2 / 2) * u ^ 2)) volume
  exact hcompact.add hgaussian

theorem integrable_oneCirclePrelimitMajorant
    {κ r δ : ℝ} (hκ : κ ≠ 0) (hr : 0 < r) :
    Integrable (oneCirclePrelimitMajorant κ r δ) volume := by
  exact (integrable_oneCirclePrelimitNormalEnvelope
    (δ := δ) hκ hr).const_mul _

theorem integral_indicator_one_Icc
    {L : ℝ} (hL : 0 ≤ L) :
    (∫ u : ℝ, (Icc (-L) L).indicator
      (fun _ : ℝ => 1) u ∂volume) = 2 * L := by
  rw [MeasureTheory.integral_indicator measurableSet_Icc]
  rw [MeasureTheory.integral_const]
  have hvolume :
      (volume.restrict (Icc (-L) L)).real Set.univ = 2 * L := by
    rw [Measure.real, Measure.restrict_apply_univ (Icc (-L) L),
      Real.volume_Icc]
    have hdiff : L - -L = 2 * L := by ring
    rw [hdiff, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * L)]
  rw [hvolume]
  simp [smul_eq_mul]

/-- Exact mass of the compact-plus-Gaussian normal envelope. -/
theorem integral_oneCirclePrelimitNormalEnvelope
    {κ r δ : ℝ} (hκ : κ ≠ 0) (hr : 0 < r) (hδ : 0 ≤ δ) :
    (∫ u : ℝ, oneCirclePrelimitNormalEnvelope κ r δ u ∂volume) =
      4 * (r + δ) / oneCircleNormalSlope κ r +
        Real.sqrt (Real.pi /
          (oneCircleNormalSlope κ r ^ 2 / 2)) := by
  let A := oneCircleNormalSlope κ r
  let B := r + δ
  have hA : 0 < A := oneCircleNormalSlope_pos hκ hr
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hcompact :
      (∫ u : ℝ, (Icc (-(2 * B / A)) (2 * B / A)).indicator
        (fun _ : ℝ => 1) u ∂volume) = 4 * B / A := by
    have hL : 0 ≤ 2 * B / A := by positivity
    rw [show (4 * B / A) = 2 * (2 * B / A) by ring]
    exact integral_indicator_one_Icc hL
  rw [show oneCirclePrelimitNormalEnvelope κ r δ = fun u : ℝ =>
      (Icc (-(2 * B / A)) (2 * B / A)).indicator
          (fun _ : ℝ => 1) u +
        Real.exp (-(A ^ 2 / 2) * u ^ 2) by
    funext u
    rfl]
  rw [integral_add
    ((integrableOn_const (s := Icc (-(2 * B / A)) (2 * B / A))
      measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (integrable_exp_neg_mul_sq (by positivity : 0 < A ^ 2 / 2))]
  rw [hcompact, integral_gaussian]

theorem sqrt_oneCircleNormalSlope_width
    {κ r : ℝ} (hκ : κ ≠ 0) (hr : 0 < r) :
    Real.sqrt (Real.pi / (oneCircleNormalSlope κ r ^ 2 / 2)) =
      4 * Real.sqrt (2 * Real.pi) / (|κ| * r ^ 2) := by
  have hkabs : 0 < |κ| := abs_pos.mpr hκ
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (div_nonneg Real.pi_pos.le (by positivity))]
  have hsqrt := Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)
  have hsqrt' : Real.sqrt (Real.pi * 2) ^ 2 = Real.pi * 2 := by
    convert hsqrt using 1 <;> ring_nf
  unfold oneCircleNormalSlope
  field_simp [ne_of_gt hkabs, ne_of_gt hr, Real.pi_ne_zero]
  nlinarith [hsqrt', sq_abs κ]

/-- A phase-uniform algebraic width bound once a physical caustic radius is
at least two.  Combined with the retained `exp(-r²/8)` source factor, this is
the quantitative input needed for a summable circle-series envelope. -/
theorem integral_oneCirclePrelimitNormalEnvelope_le
    {κ r δ : ℝ} (hκ : κ ≠ 0) (hr : 0 < r) (hr2 : 2 ≤ r)
    (hδ0 : 0 ≤ δ) (hδHalf : δ ≤ r / 2) :
    (∫ u : ℝ, oneCirclePrelimitNormalEnvelope κ r δ u ∂volume) ≤
      (24 + 2 * Real.sqrt (2 * Real.pi)) / (|κ| * r) := by
  rw [integral_oneCirclePrelimitNormalEnvelope hκ hr hδ0,
    sqrt_oneCircleNormalSlope_width hκ hr]
  have hkabs : 0 < |κ| := abs_pos.mpr hκ
  have hsqrt : 0 ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_nonneg _
  unfold oneCircleNormalSlope
  field_simp [ne_of_gt hkabs, ne_of_gt hr]
  nlinarith

/-- Radius-only bound for the normal fibre after integrating the prelimit
envelope.  It retains the Gaussian source decay required by the phase sum. -/
def oneCircleNormalPhaseMajorant (κ r : ℝ) : ℝ :=
  ((2 / Real.pi) * (2 * Real.pi)⁻¹ *
    ((3 / 2 : ℝ) * (24 + 2 * Real.sqrt (2 * Real.pi))) / |κ|) *
      Real.exp (-(r ^ 2) / 8)

def oneCircleFullPhaseMajorant (κ r : ℝ) : ℝ :=
  (2 * Real.pi) * oneCircleNormalPhaseMajorant κ r

theorem integral_oneCirclePrelimitMajorant_le
    {κ r δ : ℝ} (hκ : κ ≠ 0) (hr : 0 < r) (hr2 : 2 ≤ r)
    (hδ0 : 0 ≤ δ) (hδHalf : δ ≤ r / 2) :
    (∫ u : ℝ, oneCirclePrelimitMajorant κ r δ u ∂volume) ≤
      oneCircleNormalPhaseMajorant κ r := by
  let P := (2 / Real.pi) * (2 * Real.pi)⁻¹ *
    (Real.exp (-(r ^ 2) / 8) * (3 * r / 2))
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have henvelope := integral_oneCirclePrelimitNormalEnvelope_le
    hκ hr hr2 hδ0 hδHalf
  rw [show oneCirclePrelimitMajorant κ r δ = fun u : ℝ =>
      P * oneCirclePrelimitNormalEnvelope κ r δ u by
    funext u
    rfl]
  rw [integral_const_mul]
  calc
    P * (∫ u : ℝ, oneCirclePrelimitNormalEnvelope κ r δ u ∂volume)
        ≤ P * ((24 + 2 * Real.sqrt (2 * Real.pi)) / (|κ| * r)) :=
      mul_le_mul_of_nonneg_left henvelope hP
    _ = oneCircleNormalPhaseMajorant κ r := by
      unfold P oneCircleNormalPhaseMajorant
      field_simp [hκ, ne_of_gt hr, Real.pi_ne_zero]

/-- On a physical tube, the source Gaussian density times the exact polar
Jacobian has a bound independent of the refresh scale. -/
theorem sourceGaussianTubeFactor_le_on_physicalTube
    {r δ h : ℝ} (hr : 0 < r) (_hδ : 0 ≤ δ) (hh : |h| ≤ δ) :
    sourceGaussianTubeFactor r h ≤ (2 * Real.pi)⁻¹ * (r + δ) := by
  have hradius : |r + h| ≤ r + δ := by
    calc
      |r + h| ≤ |r| + |h| := abs_add_le _ _
      _ ≤ r + δ := by rw [abs_of_pos hr]; gcongr
  have hexp : Real.exp (-((r + h) ^ 2) / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg (r + h))) (by norm_num)
  unfold sourceGaussianTubeFactor
  calc
    (2 * Real.pi)⁻¹ * Real.exp (-((r + h) ^ 2) / 2) * |r + h|
        ≤ (2 * Real.pi)⁻¹ * 1 * |r + h| := by gcongr
    _ ≤ (2 * Real.pi)⁻¹ * (r + δ) := by
      have hc : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
      simpa using mul_le_mul_of_nonneg_left hradius hc

/-- On a half-radius tube the source factor retains Gaussian decay in the
circle radius.  This is essential for any later summation over caustic
circles; replacing the exponential by `1` would destroy the summable tail. -/
theorem sourceGaussianTubeFactor_le_on_halfRadiusTube
    {r δ h : ℝ} (hr : 0 < r) (hδ : δ ≤ r / 2) (hh : |h| ≤ δ) :
    sourceGaussianTubeFactor r h ≤
      (2 * Real.pi)⁻¹ *
        (Real.exp (-(r ^ 2) / 8) * (3 * r / 2)) := by
  rcases abs_le.mp hh with ⟨hhLower, hhUpper⟩
  have hrhLower : r / 2 ≤ r + h := by linarith
  have hrhUpper : r + h ≤ 3 * r / 2 := by linarith
  have hrh0 : 0 ≤ r + h := by linarith
  have hsquare : r ^ 2 / 4 ≤ (r + h) ^ 2 := by
    nlinarith [sq_nonneg (r + h - r / 2)]
  have hexponent : -((r + h) ^ 2) / 2 ≤ -(r ^ 2) / 8 := by
    linarith
  have hexp : Real.exp (-((r + h) ^ 2) / 2) ≤
      Real.exp (-(r ^ 2) / 8) := Real.exp_le_exp.mpr hexponent
  unfold sourceGaussianTubeFactor
  rw [abs_of_nonneg hrh0]
  have hc : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  have he0 : 0 ≤ Real.exp (-(r ^ 2) / 8) := Real.exp_nonneg _
  calc
    (2 * Real.pi)⁻¹ * Real.exp (-((r + h) ^ 2) / 2) * (r + h)
        ≤ (2 * Real.pi)⁻¹ * Real.exp (-(r ^ 2) / 8) * (r + h) := by
          gcongr
    _ ≤ (2 * Real.pi)⁻¹ *
          (Real.exp (-(r ^ 2) / 8) * (3 * r / 2)) := by
      calc
        (2 * Real.pi)⁻¹ * Real.exp (-(r ^ 2) / 8) * (r + h)
            ≤ (2 * Real.pi)⁻¹ * Real.exp (-(r ^ 2) / 8) *
                (3 * r / 2) := by gcongr
        _ = (2 * Real.pi)⁻¹ *
              (Real.exp (-(r ^ 2) / 8) * (3 * r / 2)) := by ring

/-- The actual positive-refresh likelihood on one physical tube is dominated
by one `ε`-independent integrable normal envelope.  The proof uses the actual
contracted centre, not the zero-noise centre: the compact part absorbs the OU
shift and the tail part comes from the two-sided caustic normal comparison. -/
theorem exists_integrable_prelimit_normal_majorant
    {κ r : ℝ} (hκ : κ ≠ 0) (hr : 0 < r)
    (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ) :
    ∃ δ > 0,
      δ ≤ r / 2 ∧
      δ ≤ Real.pi / (4 * |κ| * r) ∧
      Integrable (oneCirclePrelimitMajorant κ r δ) volume ∧
      ∀ {ε : ℝ}, ε ∈ Ioc (0 : ℝ) 1 →
        ∀ φ u : ℝ, |ε * u| ≤ δ →
          ‖rescaledOneCircleLikelihoodIntegrand κ r ε (φ, u)‖ ≤
            oneCirclePrelimitMajorant κ r δ u := by
  obtain ⟨δ, hδ, hδHalf, hδLattice, hlower⟩ :=
    exists_actual_rescaledCentre_normal_lower hκ hr hradius
  refine ⟨δ, hδ, hδHalf, hδLattice,
    integrable_oneCirclePrelimitMajorant hκ hr, ?_⟩
  intro ε hε φ u hutube
  let A := oneCircleNormalSlope κ r
  let B := r + δ
  let z := rescaledActualMidpointTubeCentre κ r ε φ u
  have hA : 0 < A := oneCircleNormalSlope_pos hκ hr
  have hB : 0 < B := by dsimp [B]; linarith
  have hzlower : A * |u| - B ≤ ‖z‖ := by
    simpa [A, B, oneCircleNormalSlope, z] using
      hlower hε φ u hutube
  have hsource := sourceGaussianTubeFactor_le_on_halfRadiusTube
    hr hδHalf hutube
  have hsource0 := sourceGaussianTubeFactor_nonneg r (ε * u)
  have hexp0 : 0 ≤ Real.exp (-2 * radiusSquared z) := Real.exp_nonneg _
  have hexpEnvelope :
      Real.exp (-2 * radiusSquared z) ≤
        oneCirclePrelimitNormalEnvelope κ r δ u := by
    by_cases hcentral : u ∈ Icc (-(2 * B / A)) (2 * B / A)
    · have hexpLeOne : Real.exp (-2 * radiusSquared z) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
          (by unfold radiusSquared; positivity)
      unfold oneCirclePrelimitNormalEnvelope
      dsimp only [A, B]
      rw [Set.indicator_of_mem hcentral]
      linarith [Real.exp_nonneg (-(A ^ 2 / 2) * u ^ 2)]
    · have hK0 : 0 ≤ 2 * B / A := by positivity
      have huabs : 2 * B / A < |u| := by
        apply lt_of_not_ge
        intro habs
        exact hcentral (abs_le.mp habs)
      have hBhalf : B ≤ A * |u| / 2 := by
        have hmul := mul_lt_mul_of_pos_right huabs hA
        field_simp [ne_of_gt hA] at hmul
        linarith
      have hnormLower : A * |u| / 2 ≤ ‖z‖ := by
        linarith
      have hleft0 : 0 ≤ A * |u| / 2 := by positivity
      have hsquare : (A * |u| / 2) ^ 2 ≤ ‖z‖ ^ 2 :=
        (sq_le_sq₀ hleft0 (norm_nonneg z)).2 hnormLower
      have henergy : (A * |u| / 2) ^ 2 ≤ radiusSquared z :=
        hsquare.trans (productNormSq_le_radiusSquared z)
      have hexponent :
          -2 * radiusSquared z ≤ -(A ^ 2 / 2) * u ^ 2 := by
        nlinarith [sq_abs u]
      have hexpTail : Real.exp (-2 * radiusSquared z) ≤
          Real.exp (-(A ^ 2 / 2) * u ^ 2) :=
        Real.exp_le_exp.mpr hexponent
      unfold oneCirclePrelimitNormalEnvelope
      dsimp only [A, B]
      rw [Set.indicator_of_notMem hcentral]
      simpa using hexpTail
  rw [rescaledOneCircleLikelihoodIntegrand_eq_profile
    (ne_of_gt hε.1)]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hsource0)]
  unfold oneCirclePrelimitMajorant
  calc
    (2 / Real.pi) * Real.exp (-2 * radiusSquared z) *
          sourceGaussianTubeFactor r (ε * u)
        ≤ (2 / Real.pi) * Real.exp (-2 * radiusSquared z) *
            ((2 * Real.pi)⁻¹ *
              (Real.exp (-(r ^ 2) / 8) * (3 * r / 2))) := by
          gcongr
    _ ≤ ((2 / Real.pi) * (2 * Real.pi)⁻¹ *
          (Real.exp (-(r ^ 2) / 8) * (3 * r / 2))) *
          oneCirclePrelimitNormalEnvelope κ r δ u := by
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
        _ ≤ ((2 / Real.pi) * (2 * Real.pi)⁻¹ *
              (Real.exp (-(r ^ 2) / 8) * (3 * r / 2))) *
              oneCirclePrelimitNormalEnvelope κ r δ u :=
          mul_le_mul_of_nonneg_left hexpEnvelope hprefactor

/-- Rescaled normal coordinates that remain inside the fixed physical tube. -/
def physicalRescaledNormalSet (δ ε : ℝ) : Set ℝ :=
  {u : ℝ | |ε * u| ≤ δ}

/-- One angular fibre of the actual likelihood, truncated only by the fixed
physical tube in the unscaled normal coordinate. -/
def physicalTubeNormalIntegrand
    (κ r δ φ ε u : ℝ) : ℝ :=
  (physicalRescaledNormalSet δ ε).indicator
    (fun v : ℝ => rescaledOneCircleLikelihoodIntegrand κ r ε (φ, v)) u

def physicalTubeNormalContribution
    (κ r δ φ ε : ℝ) : ℝ :=
  ∫ u : ℝ, physicalTubeNormalIntegrand κ r δ φ ε u ∂volume

theorem measurableSet_physicalRescaledNormalSet (δ ε : ℝ) :
    MeasurableSet (physicalRescaledNormalSet δ ε) := by
  unfold physicalRescaledNormalSet
  exact measurableSet_le (by fun_prop) measurable_const

/-- Continuity of the exact rescaled likelihood at every nonzero scale.  This
is stated separately so the DCT proof does not hide measurability behind the
fixed-window theorem. -/
theorem continuous_rescaledOneCircleLikelihoodIntegrand_of_ne
    {ε : ℝ} (hε : ε ≠ 0) (κ r : ℝ) :
    Continuous (rescaledOneCircleLikelihoodIntegrand κ r ε) := by
  rw [show rescaledOneCircleLikelihoodIntegrand κ r ε = fun p =>
      ((2 / Real.pi) * Real.exp
        (-2 * radiusSquared
          (rescaledActualMidpointTubeCentre κ r ε p.1 p.2))) *
        sourceGaussianTubeFactor r (ε * p.2) by
    funext p
    exact rescaledOneCircleLikelihoodIntegrand_eq_profile hε κ r p]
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
  exact ((continuous_const.mul
    (Real.continuous_exp.comp
      (continuous_const.mul hradiusContinuous))).mul hsourceContinuous)

theorem physicalTubeNormalIntegrand_tendsto
    {κ r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ)
    (φ u : ℝ) :
    Tendsto (fun ε : ℝ => physicalTubeNormalIntegrand κ r δ φ ε u)
      (𝓝[>] 0) (𝓝 (oneCircleNormalLimitProfile κ r u)) := by
  have hinside : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      u ∈ physicalRescaledNormalSet δ ε := by
    have hzero : Tendsto (fun ε : ℝ => |ε * u|)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcontinuous : ContinuousAt (fun ε : ℝ => |ε * u|) 0 := by
        fun_prop
      simpa using hcontinuous.tendsto.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)
    have hevent := hzero.eventually (Iio_mem_nhds hδ)
    filter_upwards [hevent] with ε hε
    exact le_of_lt hε
  have hbase := rescaledOneCircleLikelihoodIntegrand_tendsto
    hr hradius (φ, u)
  apply hbase.congr'
  filter_upwards [hinside] with ε hε
  simp [physicalTubeNormalIntegrand, hε]

theorem physicalTubeNormalContribution_tendsto_of_majorant
    {κ r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ)
    (hmajorantIntegrable :
      Integrable (oneCirclePrelimitMajorant κ r δ) volume)
    (hmajorant : ∀ {ε : ℝ}, ε ∈ Ioc (0 : ℝ) 1 →
      ∀ φ u : ℝ, |ε * u| ≤ δ →
        ‖rescaledOneCircleLikelihoodIntegrand κ r ε (φ, u)‖ ≤
          oneCirclePrelimitMajorant κ r δ u) :
    ∀ φ : ℝ,
      Tendsto (fun ε : ℝ =>
        physicalTubeNormalContribution κ r δ φ ε)
        (𝓝[>] 0) (𝓝 (oneCircleFullNormalCoefficient κ r)) := by
  intro φ
  have hmeas : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable
        (physicalTubeNormalIntegrand κ r δ φ ε) volume := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ((continuous_rescaledOneCircleLikelihoodIntegrand_of_ne
      (ne_of_gt hε) κ r).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable.indicator
          (measurableSet_physicalRescaledNormalSet δ ε)
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ u ∂volume,
        ‖physicalTubeNormalIntegrand κ r δ φ ε u‖ ≤
          oneCirclePrelimitMajorant κ r δ u := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    exact Filter.Eventually.of_forall fun u => by
      by_cases hu : u ∈ physicalRescaledNormalSet δ ε
      · rw [physicalTubeNormalIntegrand, Set.indicator_of_mem hu]
        exact hmajorant hε φ u hu
      · rw [physicalTubeNormalIntegrand, Set.indicator_of_notMem hu, norm_zero]
        unfold oneCirclePrelimitMajorant
        exact mul_nonneg (by positivity)
          (oneCirclePrelimitNormalEnvelope_nonneg κ r δ u)
  have hpointwise : ∀ᵐ u ∂volume,
      Tendsto (fun ε : ℝ => physicalTubeNormalIntegrand κ r δ φ ε u)
        (𝓝[>] 0) (𝓝 (oneCircleNormalLimitProfile κ r u)) :=
    Filter.Eventually.of_forall
      (physicalTubeNormalIntegrand_tendsto hr hδ hradius φ)
  have hdom := tendsto_integral_filter_of_dominated_convergence
    (oneCirclePrelimitMajorant κ r δ) hmeas hbound
      hmajorantIntegrable hpointwise
  rw [integral_oneCircleNormalLimitProfile] at hdom
  simpa [physicalTubeNormalContribution] using hdom

/-- Joint removal of the rescaled cutoff and the refresh limit for one
angular fibre.  This is the missing single-circle `U→∞`/`ε→0` exchange: the
physical cutoff is `|u|≤δ/ε`, while the dominating function is independent
of `ε` and integrable on the whole normal line. -/
theorem exists_physicalTubeNormalContribution_tendsto
    {κ r : ℝ} (hκ : κ ≠ 0) (hr : 0 < r)
    (hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ) :
    ∃ δ > 0, ∀ φ : ℝ,
      Tendsto (fun ε : ℝ =>
        physicalTubeNormalContribution κ r δ φ ε)
        (𝓝[>] 0) (𝓝 (oneCircleFullNormalCoefficient κ r)) := by
  obtain ⟨δ, hδ, _hδHalf, _hδLattice, hmajorantIntegrable, hmajorant⟩ :=
    exists_integrable_prelimit_normal_majorant hκ hr hradius
  exact ⟨δ, hδ,
    physicalTubeNormalContribution_tendsto_of_majorant
      hr hδ hradius hmajorantIntegrable hmajorant⟩

end

end VPSP.RadialTwistMidpointOneCirclePrelimitTail

#print axioms VPSP.RadialTwistMidpointOneCirclePrelimitTail.abs_sqrt_one_sub_sq_sub_one_le_sq
#print axioms VPSP.RadialTwistMidpointOneCirclePrelimitTail.exists_actual_rescaledCentre_normal_lower
#print axioms VPSP.RadialTwistMidpointOneCirclePrelimitTail.exists_integrable_prelimit_normal_majorant
#print axioms VPSP.RadialTwistMidpointOneCirclePrelimitTail.exists_physicalTubeNormalContribution_tendsto
