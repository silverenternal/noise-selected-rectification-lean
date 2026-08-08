import Research.NoiseSelectedRectification.P1RadialFixedAtlasQuantitativeRemainder
import Research.NoiseSelectedRectification.P1QuadraticNormalEnvelope
import Research.NoiseSelectedRectification.P1GaussianNormalProfile
import Research.NoiseSelectedRectification.P1OneDimensionalNormalMass
import Research.NoiseSelectedRectification.RadialTwistMidpointOneCircleGaussianScaling
import Research.NoiseSelectedRectification.RadialTwistPositiveNoiseNumerator
import Research.NoiseSelectedRectification.RadialTwistMidpointOneCirclePrelimitTail

/-!
# Actual Gaussian likelihood envelope on the radial fixed atlas

This module instantiates the reusable quadratic-normal-envelope theorem on
the concrete radial witness.  It is deliberately an estimate on the *actual*
midpoint residual, not a replacement of the nonlinear map by its derivative.
The resulting chart radius is explicit and noise-independent.

It still stops before polar-coordinate/Jacobian integration.  That separation
is intentional: this proves the local analytic implication needed for P1,
while keeping the remaining measurable chart-assembly problem visible.
-/

namespace VPSP.P1RadialFixedAtlasLikelihoodEnvelope

open VPSP.P1RadialFixedAtlasGeometry
open VPSP.P1RadialFixedAtlasQuantitativeRemainder
open VPSP.P1RadialIntrinsicGeometry
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.GaussianRadialTwist
open VPSP.RadialTwistDissipation
open VPSP.RadialTwistMidpointPosteriorVelocity
open VPSP.RadialTwistMidpointCausticLinearization
open VPSP.RadialTwistMidpointCausticTubeCoordinates
open VPSP.P1QuadraticNormalEnvelope
open VPSP.P1GaussianNormalProfile
open VPSP.P1OneDimensionalNormalMass
open VPSP.RadialTwistMidpointOneCircleGaussianScaling
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistMidpointOneCirclePrelimitTail
open VPSP.PlanarEnergyNormBridge
open MeasureTheory

noncomputable section

/-- The lower linear normal scale in the actual product norm.  It is the
uniform lower half of the exact caustic linearization, not an inferred scalar
Jacobian. -/
def positiveCausticFixedAtlasLinearScale (n : ℕ) : ℝ :=
  Real.pi * positiveCausticRadius Real.pi n ^ 2 / 2

theorem positiveCausticFixedAtlasLinearScale_pos (n : ℕ) :
    0 < positiveCausticFixedAtlasLinearScale n := by
  unfold positiveCausticFixedAtlasLinearScale
  exact div_pos
    (mul_pos Real.pi_pos
      (sq_pos_of_pos (positiveCausticRadius_pos Real.pi_pos n)))
    (by norm_num)

/-- The explicit normal window on which the nonlinear quadratic remainder
cannot cancel more than half of the real linear scale.  The first component
preserves the fixed-atlas geometry; the second is supplied by the actual
remainder field. -/
def positiveCausticFixedAtlasLikelihoodRadius (n : ℕ) : ℝ :=
  effectiveNormalRadius (positiveCausticFixedAtlasNormalRadius n)
    (positiveCausticFixedAtlasLinearScale n)
    (positiveCausticFixedAtlasRemainderConstant n)

theorem positiveCausticFixedAtlasLikelihoodRadius_pos (n : ℕ) :
    0 < positiveCausticFixedAtlasLikelihoodRadius n := by
  apply effectiveNormalRadius_pos
  · exact positiveCausticFixedAtlasNormalRadius_pos n
  · exact positiveCausticFixedAtlasLinearScale_pos n
  · exact positiveCausticFixedAtlasRemainderConstant_nonneg n

/-- On the fixed radial atlas, the exact source Gaussian factor retains the
full `exp (-r_n^2 / 2)` tail, up to a chart-independent constant.  This is
strictly sharper than the adaptive half-radius estimate used for the earlier
Tannery envelope.  Its proof uses the literal window `|h| <= 1/(8 r_n)` and
does not replace the source density by a formal branch coefficient. -/
theorem sourceGaussianTubeFactor_le_on_positiveCaustic_fixedAtlas
    (n : ℕ) {h : ℝ}
    (hh : |h| ≤ positiveCausticFixedAtlasLikelihoodRadius n) :
    sourceGaussianTubeFactor (positiveCausticRadius Real.pi n) h ≤
      (17 * Real.exp (1 / 8 : ℝ) / (32 * Real.pi)) *
        positiveCausticRadius Real.pi n *
          Real.exp (-(positiveCausticRadius Real.pi n ^ 2) / 2) := by
  let r := positiveCausticRadius Real.pi n
  have hr : 2 ≤ r := by
    simpa [r] using positiveCausticRadius_ge_two Real.pi_pos n
  have hrpos : 0 < r := by linarith
  have hwindow : |h| ≤ 1 / (8 * r) := by
    calc
      |h| ≤ positiveCausticFixedAtlasLikelihoodRadius n := hh
      _ ≤ positiveCausticFixedAtlasNormalRadius n := by
        exact effectiveNormalRadius_le_geometricRadius _ _ _
      _ = 1 / (8 * r) := by rfl
  have hsmall : 1 / (8 * r) ≤ r / 16 := by
    field_simp [ne_of_gt hrpos]
    nlinarith
  have hlower : -(1 / (8 * r)) ≤ h := by
    linarith [((abs_le.mp hwindow).1)]
  have hupper : h ≤ 1 / (8 * r) := (abs_le.mp hwindow).2
  have hq_nonneg : 0 ≤ r + h := by
    have : 0 ≤ r - 1 / (8 * r) := by
      nlinarith [show 0 ≤ 1 / (8 * r) by positivity,
        show 1 / (8 * r) ≤ r / 16 by exact hsmall]
    linarith
  have hq_upper : r + h ≤ 17 * r / 16 := by
    nlinarith [hsmall]
  have hlinear : -(1 / 4 : ℝ) ≤ 2 * r * h := by
    calc
      -(1 / 4 : ℝ) = 2 * r * (-(1 / (8 * r))) := by
        field_simp [ne_of_gt hrpos]
        ring
      _ ≤ 2 * r * h := by
        exact mul_le_mul_of_nonneg_left hlower (by positivity)
  have hsq : r ^ 2 - 1 / 4 ≤ (r + h) ^ 2 := by
    nlinarith [sq_nonneg h]
  have hexponent : -((r + h) ^ 2) / 2 ≤
      (1 / 8 : ℝ) + -(r ^ 2) / 2 := by
    linarith
  have hexp : Real.exp (-((r + h) ^ 2) / 2) ≤
      Real.exp (1 / 8 : ℝ) * Real.exp (-(r ^ 2) / 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hexponent
  unfold sourceGaussianTubeFactor
  rw [abs_of_nonneg hq_nonneg]
  have hprefactor : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  have htail_nonneg : 0 ≤ Real.exp (1 / 8 : ℝ) * Real.exp (-(r ^ 2) / 2) :=
    mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  calc
    (2 * Real.pi)⁻¹ * Real.exp (-((r + h) ^ 2) / 2) * (r + h) ≤
        (2 * Real.pi)⁻¹ *
          (Real.exp (1 / 8 : ℝ) * Real.exp (-(r ^ 2) / 2)) *
            (17 * r / 16) := by
      gcongr
    _ = (17 * Real.exp (1 / 8 : ℝ) / (32 * Real.pi)) * r *
        Real.exp (-(r ^ 2) / 2) := by
      field_simp [Real.pi_ne_zero]
      ring

/-- Quadratic coefficient of the certified Gaussian normal profile for a
positive-noise fixed radial chart. -/
def positiveCausticFixedAtlasGaussianCoefficient (n : ℕ) (epsilon : ℝ) : ℝ :=
  (positiveCausticFixedAtlasLinearScale n / 2) ^ 2 / (2 * epsilon ^ 2)

theorem positiveCausticFixedAtlasGaussianCoefficient_pos
    (n : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    0 < positiveCausticFixedAtlasGaussianCoefficient n epsilon := by
  unfold positiveCausticFixedAtlasGaussianCoefficient
  apply div_pos
  · exact sq_pos_of_pos (div_pos (positiveCausticFixedAtlasLinearScale_pos n) (by norm_num))
  · positivity

/-- The actual nonlinear midpoint residual has a uniform half-linear lower
bound on the explicit fixed likelihood window. -/
theorem positiveCaustic_fixedAtlas_actual_residual_lower
    (n : ℕ) (x : ℝ × ℝ)
    (hx : radiusSquared x = positiveCausticRadius Real.pi n ^ 2)
    (h : ℝ) (hh : |h| ≤ positiveCausticFixedAtlasLikelihoodRadius n) :
    (positiveCausticFixedAtlasLinearScale n / 2) * |h| ≤
      ‖midpointInterpolation Real.pi
        (((positiveCausticRadius Real.pi n + h) /
          positiveCausticRadius Real.pi n) • x)‖ := by
  let r := positiveCausticRadius Real.pi n
  let a := positiveCausticFixedAtlasLinearScale n
  let L := positiveCausticFixedAtlasRemainderConstant n
  let f : ℝ → ℝ × ℝ := fun u ↦ midpointInterpolation Real.pi (((r + u) / r) • x)
  let ell : ℝ → ℝ × ℝ := fun u ↦ causticLinearization Real.pi x ((u / r) • x)
  have hr : 0 < r := by simpa [r] using positiveCausticRadius_pos Real.pi_pos n
  have ha : 0 < a := by simpa [a] using positiveCausticFixedAtlasLinearScale_pos n
  have hL : 0 ≤ L := by
    simpa [L] using positiveCausticFixedAtlasRemainderConstant_nonneg n
  have hfixed : |h| ≤ positiveCausticFixedAtlasNormalRadius n :=
    hh.trans (effectiveNormalRadius_le_geometricRadius _ _ _)
  have hanalytic : |h| ≤ a / (2 * (L + 1)) := by
    simpa [positiveCausticFixedAtlasLikelihoodRadius, a, L] using
      hh.trans (effectiveNormalRadius_le_quadraticScale _ _ _)
  have hcollapse : midpointInterpolation Real.pi x = 0 := by
    apply midpointInterpolation_eq_zero_of_radiusSq_mem
      (positiveCausticRadiusSq_mem Real.pi_pos n)
    calc
      radiusSquared x = r ^ 2 := by simpa [r] using hx
      _ = positiveCausticRadiusSq Real.pi n := by
        simpa [r] using positiveCausticRadius_sq Real.pi_pos n
  have hrem : ‖f h - ell h‖ ≤ L * ‖h‖ ^ 2 := by
    have h := positiveCaustic_fixedAtlas_quadratic_remainder n x hx h hfixed
    rw [hcollapse] at h
    simpa only [f, ell, r, L, positiveCausticFixedAtlasRemainderConstant,
      Real.norm_eq_abs, sub_zero] using h
  have hlinear : a * ‖h‖ ≤ ‖ell h‖ := by
    have hbounds := norm_causticLinearization_intrinsicNormal_bounds
      (κ := Real.pi) (r := r) (h := h) hr x (by simpa [r] using hx)
    change a * |h| ≤ ‖causticLinearization Real.pi x ((h / r) • x)‖
    calc
      a * |h| = Real.pi * r ^ 2 * |h| / 2 := by
        dsimp [a, r, positiveCausticFixedAtlasLinearScale]
        ring
      _ ≤ ‖causticLinearization Real.pi x ((h / r) • x)‖ := by
        simpa only [abs_of_pos Real.pi_pos] using hbounds.1
  have hgeneric := norm_lower_of_linear_scale_and_quadratic_remainder
    f ell a L h ha hL hlinear hrem (by simpa [Real.norm_eq_abs] using hanalytic)
  simpa [f, a, r, Real.norm_eq_abs] using hgeneric

/-- The real nonlinear Gaussian likelihood on every fixed radial chart is
pointwise dominated by the Gaussian built from the certified half-linear
normal scale. -/
theorem positiveCaustic_fixedAtlas_actual_gaussian_likelihood_envelope
    (n : ℕ) (x : ℝ × ℝ)
    (hx : radiusSquared x = positiveCausticRadius Real.pi n ^ 2)
    (epsilon h : ℝ) (hepsilon : 0 < epsilon)
    (hh : |h| ≤ positiveCausticFixedAtlasLikelihoodRadius n) :
    Real.exp (-‖midpointInterpolation Real.pi
      (((positiveCausticRadius Real.pi n + h) /
        positiveCausticRadius Real.pi n) • x)‖ ^ 2 / (2 * epsilon ^ 2)) ≤
      Real.exp (-((positiveCausticFixedAtlasLinearScale n / 2 * |h|) ^ 2) /
        (2 * epsilon ^ 2)) := by
  let r := positiveCausticRadius Real.pi n
  let a := positiveCausticFixedAtlasLinearScale n
  let L := positiveCausticFixedAtlasRemainderConstant n
  let f : ℝ → ℝ × ℝ := fun u ↦ midpointInterpolation Real.pi (((r + u) / r) • x)
  let ell : ℝ → ℝ × ℝ := fun u ↦ causticLinearization Real.pi x ((u / r) • x)
  have hr : 0 < r := by simpa [r] using positiveCausticRadius_pos Real.pi_pos n
  have ha : 0 < a := by simpa [a] using positiveCausticFixedAtlasLinearScale_pos n
  have hL : 0 ≤ L := by
    simpa [L] using positiveCausticFixedAtlasRemainderConstant_nonneg n
  have hfixed : |h| ≤ positiveCausticFixedAtlasNormalRadius n :=
    hh.trans (effectiveNormalRadius_le_geometricRadius _ _ _)
  have hanalytic : |h| ≤ a / (2 * (L + 1)) := by
    simpa [positiveCausticFixedAtlasLikelihoodRadius, a, L] using
      hh.trans (effectiveNormalRadius_le_quadraticScale _ _ _)
  have hcollapse : midpointInterpolation Real.pi x = 0 := by
    apply midpointInterpolation_eq_zero_of_radiusSq_mem
      (positiveCausticRadiusSq_mem Real.pi_pos n)
    calc
      radiusSquared x = r ^ 2 := by simpa [r] using hx
      _ = positiveCausticRadiusSq Real.pi n := by
        simpa [r] using positiveCausticRadius_sq Real.pi_pos n
  have hrem : ‖f h - ell h‖ ≤ L * ‖h‖ ^ 2 := by
    have h := positiveCaustic_fixedAtlas_quadratic_remainder n x hx h hfixed
    rw [hcollapse] at h
    simpa only [f, ell, r, L, positiveCausticFixedAtlasRemainderConstant,
      Real.norm_eq_abs, sub_zero] using h
  have hlinear : a * ‖h‖ ≤ ‖ell h‖ := by
    have hbounds := norm_causticLinearization_intrinsicNormal_bounds
      (κ := Real.pi) (r := r) (h := h) hr x (by simpa [r] using hx)
    change a * |h| ≤ ‖causticLinearization Real.pi x ((h / r) • x)‖
    calc
      a * |h| = Real.pi * r ^ 2 * |h| / 2 := by
        dsimp [a, r, positiveCausticFixedAtlasLinearScale]
        ring
      _ ≤ ‖causticLinearization Real.pi x ((h / r) • x)‖ := by
        simpa only [abs_of_pos Real.pi_pos] using hbounds.1
  have hgeneric := gaussian_likelihood_le_of_linear_scale_and_quadratic_remainder
    f ell a L epsilon h ha hL hepsilon hlinear hrem
      (by simpa [Real.norm_eq_abs] using hanalytic)
  simpa [f, a, r, Real.norm_eq_abs] using hgeneric

/-- Re-expression of the actual fixed-atlas likelihood envelope in the
standard `exp (-b h^2)` form used by the normal-profile integration bridge. -/
theorem positiveCaustic_fixedAtlas_actual_gaussian_profile_bound
    (n : ℕ) (x : ℝ × ℝ)
    (hx : radiusSquared x = positiveCausticRadius Real.pi n ^ 2)
    (epsilon h : ℝ) (hepsilon : 0 < epsilon)
    (hh : |h| ≤ positiveCausticFixedAtlasLikelihoodRadius n) :
    Real.exp (-‖midpointInterpolation Real.pi
      (((positiveCausticRadius Real.pi n + h) /
        positiveCausticRadius Real.pi n) • x)‖ ^ 2 / (2 * epsilon ^ 2)) ≤
      Real.exp (-positiveCausticFixedAtlasGaussianCoefficient n epsilon * h ^ 2) := by
  have hbound := positiveCaustic_fixedAtlas_actual_gaussian_likelihood_envelope
    n x hx epsilon h hepsilon hh
  convert hbound using 1
  unfold positiveCausticFixedAtlasGaussianCoefficient
  have hsq : (positiveCausticFixedAtlasLinearScale n / 2 * |h|) ^ 2 =
      (positiveCausticFixedAtlasLinearScale n / 2) ^ 2 * h ^ 2 := by
    rw [mul_pow, sq_abs]
  rw [hsq]
  ring_nf

/-- Once a radial chart supplies the genuine integrability and measurable
window facts, its *actual nonlinear* likelihood has the exact Gaussian mass
bound.  Those chart-side premises remain visible rather than being inferred
from a formal normal-coordinate expression. -/
theorem positiveCaustic_fixedAtlas_actual_likelihood_window_mass
    (n : ℕ) (x : ℝ × ℝ)
    (hx : radiusSquared x = positiveCausticRadius Real.pi n ^ 2)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (s : Set ℝ) (hs : MeasurableSet s)
    (hswindow : ∀ h ∈ s, |h| ≤ positiveCausticFixedAtlasLikelihoodRadius n)
    (hintegrable : IntegrableOn (fun h : ℝ =>
      Real.exp (-‖midpointInterpolation Real.pi
        (((positiveCausticRadius Real.pi n + h) /
          positiveCausticRadius Real.pi n) • x)‖ ^ 2 / (2 * epsilon ^ 2))) s volume) :
    ∫ h in s, Real.exp (-‖midpointInterpolation Real.pi
      (((positiveCausticRadius Real.pi n + h) /
        positiveCausticRadius Real.pi n) • x)‖ ^ 2 / (2 * epsilon ^ 2)) ∂volume ≤
      Real.sqrt (Real.pi /
        positiveCausticFixedAtlasGaussianCoefficient n epsilon) := by
  apply setIntegral_le_gaussianMass
    (positiveCausticFixedAtlasGaussianCoefficient_pos n hepsilon) s hs _ hintegrable
  intro h hh
  exact positiveCaustic_fixedAtlas_actual_gaussian_profile_bound n x hx epsilon h hepsilon
    (hswindow h hh)

private theorem continuous_positiveCaustic_fixedAtlas_actual_likelihood
    (n : ℕ) (x : ℝ × ℝ) (epsilon : ℝ) :
    Continuous (fun h : ℝ => Real.exp (-‖midpointInterpolation Real.pi
      (((positiveCausticRadius Real.pi n + h) /
        positiveCausticRadius Real.pi n) • x)‖ ^ 2 / (2 * epsilon ^ 2))) := by
  let r := positiveCausticRadius Real.pi n
  have hsource : Continuous (fun h : ℝ => ((r + h) / r) • x) := by
    fun_prop
  have hmidpoint : Continuous (midpointInterpolation Real.pi) := by
    unfold midpointInterpolation
    exact ((continuous_fst.add ((continuous_affineRadialTwist Real.pi).fst)).div_const _).prodMk
      ((continuous_snd.add ((continuous_affineRadialTwist Real.pi).snd)).div_const _)
  have hresidual : Continuous (fun h : ℝ => midpointInterpolation Real.pi (((r + h) / r) • x)) :=
    hmidpoint.comp hsource
  have henergy : Continuous (fun h : ℝ => -‖midpointInterpolation Real.pi
      (((r + h) / r) • x)‖ ^ 2 / (2 * epsilon ^ 2)) :=
    (hresidual.norm.pow 2).neg.div_const _
  simpa [r, Function.comp_def] using Real.continuous_exp.comp henergy

/-- The radial fixed normal window needs no externally supplied integrability
assumption: its real residual likelihood is continuous on the compact window.
Together with the actual profile bound, this is a complete one-chart normal
mass estimate. -/
theorem positiveCaustic_fixedAtlas_actual_likelihood_fixedWindow_mass
    (n : ℕ) (x : ℝ × ℝ)
    (hx : radiusSquared x = positiveCausticRadius Real.pi n ^ 2)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∫ h in Set.Icc (-positiveCausticFixedAtlasLikelihoodRadius n)
      (positiveCausticFixedAtlasLikelihoodRadius n),
      Real.exp (-‖midpointInterpolation Real.pi
        (((positiveCausticRadius Real.pi n + h) /
          positiveCausticRadius Real.pi n) • x)‖ ^ 2 / (2 * epsilon ^ 2)) ∂volume ≤
      Real.sqrt (Real.pi /
        positiveCausticFixedAtlasGaussianCoefficient n epsilon) := by
  apply positiveCaustic_fixedAtlas_actual_likelihood_window_mass n x hx epsilon hepsilon
    (Set.Icc (-positiveCausticFixedAtlasLikelihoodRadius n)
      (positiveCausticFixedAtlasLikelihoodRadius n)) measurableSet_Icc
  · intro h hh
    exact abs_le.mpr hh
  · exact (continuous_positiveCaustic_fixedAtlas_actual_likelihood n x epsilon).integrableOn_Icc

/-- The preceding fixed-window mass has the explicit small-noise normal
factor `2 sqrt(2 pi) epsilon / a_n`.  This is the quantity that must be
combined with an actual tangential measure and chart Jacobian in a future
two-variable tube theorem. -/
theorem positiveCaustic_fixedAtlas_actual_likelihood_fixedWindow_mass_explicit
    (n : ℕ) (x : ℝ × ℝ)
    (hx : radiusSquared x = positiveCausticRadius Real.pi n ^ 2)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∫ h in Set.Icc (-positiveCausticFixedAtlasLikelihoodRadius n)
      (positiveCausticFixedAtlasLikelihoodRadius n),
      Real.exp (-‖midpointInterpolation Real.pi
        (((positiveCausticRadius Real.pi n + h) /
          positiveCausticRadius Real.pi n) • x)‖ ^ 2 / (2 * epsilon ^ 2)) ∂volume ≤
      (2 * Real.sqrt (2 * Real.pi) * epsilon) /
        positiveCausticFixedAtlasLinearScale n := by
  apply gaussianWindowMass_of_normalLower
    (fun h : ℝ => midpointInterpolation Real.pi
      (((positiveCausticRadius Real.pi n + h) /
        positiveCausticRadius Real.pi n) • x))
    (positiveCausticFixedAtlasLinearScale n) epsilon
    (positiveCausticFixedAtlasLikelihoodRadius n)
    (positiveCausticFixedAtlasLinearScale_pos n) hepsilon
  · exact continuous_positiveCaustic_fixedAtlas_actual_likelihood n x epsilon
  · intro h hh
    exact positiveCaustic_fixedAtlas_actual_residual_lower n x hx h hh

/-- On the literal fixed radial window, the positive-refresh contracted
centre retains the zero-refresh residual lower bound with the **explicit**
OU loss `ε² * 17 r_n / 32`.  The source is the actual radial source point;
the proof keeps the product-norm/Euclidean-radius conversion visible instead
of treating the circle coordinate as an isometry. -/
theorem positiveCaustic_fixedAtlas_ou_residual_lower
    (n : ℕ) (x : ℝ × ℝ)
    (hx : radiusSquared x = positiveCausticRadius Real.pi n ^ 2)
    {epsilon h : ℝ} (hepsilon : epsilon ∈ Set.Ioc (0 : ℝ) 1)
    (hh : |h| ≤ positiveCausticFixedAtlasLikelihoodRadius n) :
    (positiveCausticFixedAtlasLinearScale n / 2) * |h| ≤
      ‖ouContractedInterpolation Real.pi (epsilon ^ 2) (1 / 2 : ℝ)
        (((positiveCausticRadius Real.pi n + h) /
          positiveCausticRadius Real.pi n) • x)‖ +
        epsilon ^ 2 * (17 * positiveCausticRadius Real.pi n / 32) := by
  let r := positiveCausticRadius Real.pi n
  let y : ℝ × ℝ := ((r + h) / r) • x
  let F := midpointInterpolation Real.pi y
  let G := ouContractedInterpolation Real.pi (epsilon ^ 2) (1 / 2 : ℝ) y
  have hr : 0 < r := by
    simpa [r] using positiveCausticRadius_pos Real.pi_pos n
  have hfixed : |h| ≤ positiveCausticFixedAtlasNormalRadius n :=
    hh.trans (effectiveNormalRadius_le_geometricRadius _ _ _)
  have hwindow : |h| ≤ 1 / (8 * r) := by
    simpa [positiveCausticFixedAtlasNormalRadius, r] using hfixed
  have hsmall : 1 / (8 * r) ≤ r / 16 := by
    field_simp [ne_of_gt hr]
    nlinarith [positiveCausticRadius_ge_two Real.pi_pos n]
  have hsource_abs : |r + h| ≤ 17 * r / 16 := by
    calc
      |r + h| ≤ |r| + |h| := abs_add_le _ _
      _ ≤ r + r / 16 := by
        rw [abs_of_pos hr]
        nlinarith [hwindow, hsmall]
      _ = 17 * r / 16 := by ring
  have hy_radius : radiusSquared y = (r + h) ^ 2 := by
    dsimp [y]
    change (((r + h) / r * x.1) ^ 2 + ((r + h) / r * x.2) ^ 2) = (r + h) ^ 2
    calc
      ((r + h) / r * x.1) ^ 2 + ((r + h) / r * x.2) ^ 2 =
          ((r + h) / r) ^ 2 * (x.1 ^ 2 + x.2 ^ 2) := by ring
      _ = ((r + h) / r) ^ 2 * r ^ 2 := by
        rw [show x.1 ^ 2 + x.2 ^ 2 = r ^ 2 by simpa [radiusSquared, r] using hx]
      _ = (r + h) ^ 2 := by
        field_simp [ne_of_gt hr]
  have hy_norm_sq : ‖y‖ ^ 2 ≤ (17 * r / 16) ^ 2 := by
    calc
      ‖y‖ ^ 2 ≤ radiusSquared y := productNormSq_le_radiusSquared y
      _ = (r + h) ^ 2 := hy_radius
      _ = |r + h| ^ 2 := by rw [sq_abs]
      _ ≤ (17 * r / 16) ^ 2 :=
        (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hsource_abs
  have hy_norm : ‖y‖ ≤ 17 * r / 16 := by
    have htarget : 0 ≤ 17 * r / 16 := by positivity
    nlinarith [sq_nonneg (‖y‖ + 17 * r / 16)]
  have hzero :
      (positiveCausticFixedAtlasLinearScale n / 2) * |h| ≤ ‖F‖ := by
    dsimp [F, y]
    simpa [r] using positiveCaustic_fixedAtlas_actual_residual_lower n x hx h hh
  have hdiff : G - F =
      ((1 - (1 / 2 : ℝ)) * (ouRetainedScale (epsilon ^ 2) - 1)) • y := by
    dsimp [G, F]
    have hsub := ouContractedInterpolation_sub_straightInterpolation
      Real.pi (epsilon ^ 2) (1 / 2 : ℝ) y
    rw [← midpointInterpolation_eq_straightInterpolation] at hsub
    exact hsub
  have hsqrt := abs_sqrt_one_sub_sq_sub_one_le_sq hepsilon
  have hdiffnorm : ‖G - F‖ ≤ epsilon ^ 2 * (17 * r / 32) := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_mul]
    have hhalf : |1 - (1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [hhalf]
    calc
      (1 / 2 : ℝ) * |ouRetainedScale (epsilon ^ 2) - 1| * ‖y‖ ≤
          (1 / 2 : ℝ) * epsilon ^ 2 * (17 * r / 16) := by
        unfold ouRetainedScale
        gcongr
      _ = epsilon ^ 2 * (17 * r / 32) := by ring
  have htriangle : ‖F‖ ≤ ‖G‖ + ‖G - F‖ := by
    calc
      ‖F‖ = ‖G - (G - F)‖ := by simp only [sub_sub_cancel]
      _ ≤ ‖G‖ + ‖G - F‖ := norm_sub_le _ _
  dsimp [G, y, r] at hdiffnorm htriangle ⊢
  linarith

private theorem continuous_positiveCaustic_fixedAtlas_ou_likelihood
    (n : ℕ) (x : ℝ × ℝ) (epsilon : ℝ) :
    Continuous (fun h : ℝ => Real.exp (-‖ouContractedInterpolation Real.pi
      (epsilon ^ 2) (1 / 2 : ℝ)
      (((positiveCausticRadius Real.pi n + h) /
        positiveCausticRadius Real.pi n) • x)‖ ^ 2 /
        (2 * epsilon ^ 2))) := by
  let r := positiveCausticRadius Real.pi n
  have hsource : Continuous (fun h : ℝ => ((r + h) / r) • x) := by
    fun_prop
  have hcentre : Continuous (ouContractedInterpolation Real.pi
      (epsilon ^ 2) (1 / 2 : ℝ)) :=
    continuous_ouContractedInterpolation Real.pi (epsilon ^ 2) (1 / 2 : ℝ)
  have hresidual : Continuous (fun h : ℝ => ouContractedInterpolation Real.pi
      (epsilon ^ 2) (1 / 2 : ℝ) (((r + h) / r) • x)) :=
    hcentre.comp hsource
  have henergy : Continuous (fun h : ℝ => -‖ouContractedInterpolation Real.pi
      (epsilon ^ 2) (1 / 2 : ℝ) (((r + h) / r) • x)‖ ^ 2 /
        (2 * epsilon ^ 2)) :=
    (hresidual.norm.pow 2).neg.div_const _
  simpa [r, Function.comp_def] using Real.continuous_exp.comp henergy

/-- The fixed positive radial chart has a genuine positive-refresh normal
mass estimate.  The `ε² r_n/a_n` part is retained explicitly: it records the
contracted-centre displacement and makes clear why a uniform-in-all-branches
fixed-atlas proof needs a two-scale argument rather than a zero-refresh
substitution. -/
theorem positiveCaustic_fixedAtlas_ou_likelihood_fixedWindow_mass
    (n : ℕ) (x : ℝ × ℝ)
    (hx : radiusSquared x = positiveCausticRadius Real.pi n ^ 2)
    {epsilon : ℝ} (hepsilon : epsilon ∈ Set.Ioc (0 : ℝ) 1) :
    ∫ h in Set.Icc (-positiveCausticFixedAtlasLikelihoodRadius n)
      (positiveCausticFixedAtlasLikelihoodRadius n),
      Real.exp (-‖ouContractedInterpolation Real.pi (epsilon ^ 2)
        (1 / 2 : ℝ) (((positiveCausticRadius Real.pi n + h) /
          positiveCausticRadius Real.pi n) • x)‖ ^ 2 /
        (2 * epsilon ^ 2)) ∂volume ≤
      (8 * (epsilon ^ 2 *
          (17 * positiveCausticRadius Real.pi n / 32))) /
        positiveCausticFixedAtlasLinearScale n +
      (4 * Real.sqrt (2 * Real.pi) * epsilon) /
        positiveCausticFixedAtlasLinearScale n := by
  apply gaussianWindowMass_of_offsetNormalLower
    (fun h : ℝ => ouContractedInterpolation Real.pi (epsilon ^ 2)
      (1 / 2 : ℝ) (((positiveCausticRadius Real.pi n + h) /
        positiveCausticRadius Real.pi n) • x))
    (positiveCausticFixedAtlasLinearScale n) epsilon
    (positiveCausticFixedAtlasLikelihoodRadius n)
    (epsilon ^ 2 * (17 * positiveCausticRadius Real.pi n / 32))
    (positiveCausticFixedAtlasLinearScale_pos n) hepsilon.1
    (by
      have hr := positiveCausticRadius_pos Real.pi_pos n
      positivity)
  · exact continuous_positiveCaustic_fixedAtlas_ou_likelihood n x epsilon
  · intro h hh
    exact positiveCaustic_fixedAtlas_ou_residual_lower n x hx hepsilon hh

private theorem continuous_sourceGaussianTubeFactor (r : ℝ) :
    Continuous (sourceGaussianTubeFactor r) := by
  unfold sourceGaussianTubeFactor
  fun_prop

/-- The sharp fixed-atlas source/Jacobian factor and the actual
positive-refresh residual mass live on the same physical `h`-window.  Their
product is therefore integrable and admits an explicit source-weighted
bound.  This is the local bridge needed before angular integration and the
countable two-scale assembly; it is not an adaptive-window substitution. -/
theorem positiveCaustic_fixedAtlas_sourceWeighted_ou_likelihood_mass
    (n : ℕ) (x : ℝ × ℝ)
    (hx : radiusSquared x = positiveCausticRadius Real.pi n ^ 2)
    {epsilon : ℝ} (hepsilon : epsilon ∈ Set.Ioc (0 : ℝ) 1) :
    ∫ h in Set.Icc (-positiveCausticFixedAtlasLikelihoodRadius n)
      (positiveCausticFixedAtlasLikelihoodRadius n),
      sourceGaussianTubeFactor (positiveCausticRadius Real.pi n) h *
        Real.exp (-‖ouContractedInterpolation Real.pi (epsilon ^ 2)
          (1 / 2 : ℝ) (((positiveCausticRadius Real.pi n + h) /
            positiveCausticRadius Real.pi n) • x)‖ ^ 2 /
          (2 * epsilon ^ 2)) ∂volume ≤
      ((17 * Real.exp (1 / 8 : ℝ) / (32 * Real.pi)) *
        positiveCausticRadius Real.pi n *
        Real.exp (-(positiveCausticRadius Real.pi n ^ 2) / 2)) *
      ((8 * (epsilon ^ 2 *
          (17 * positiveCausticRadius Real.pi n / 32))) /
        positiveCausticFixedAtlasLinearScale n +
      (4 * Real.sqrt (2 * Real.pi) * epsilon) /
        positiveCausticFixedAtlasLinearScale n) := by
  let r := positiveCausticRadius Real.pi n
  let window : Set ℝ := Set.Icc (-positiveCausticFixedAtlasLikelihoodRadius n)
    (positiveCausticFixedAtlasLikelihoodRadius n)
  let likelihood : ℝ → ℝ := fun h =>
    Real.exp (-‖ouContractedInterpolation Real.pi (epsilon ^ 2)
      (1 / 2 : ℝ) (((r + h) / r) • x)‖ ^ 2 /
      (2 * epsilon ^ 2))
  let source_bound : ℝ :=
    (17 * Real.exp (1 / 8 : ℝ) / (32 * Real.pi)) * r *
      Real.exp (-(r ^ 2) / 2)
  have hsource_cont : Continuous (sourceGaussianTubeFactor r) :=
    continuous_sourceGaussianTubeFactor r
  have hlikelihood_cont : Continuous likelihood := by
    simpa [likelihood, r] using
      continuous_positiveCaustic_fixedAtlas_ou_likelihood n x epsilon
  have hproduct_integrable : IntegrableOn (fun h : ℝ =>
      sourceGaussianTubeFactor r h * likelihood h) window volume := by
    have hproduct_cont : Continuous (fun h : ℝ =>
        sourceGaussianTubeFactor r h * likelihood h) :=
      hsource_cont.mul hlikelihood_cont
    simpa [window] using hproduct_cont.integrableOn_Icc
  have hscaled_integrable : IntegrableOn (fun h : ℝ =>
      source_bound * likelihood h) window volume := by
    have hscaled_cont : Continuous (fun h : ℝ => source_bound * likelihood h) :=
      continuous_const.mul hlikelihood_cont
    simpa [window] using hscaled_cont.integrableOn_Icc
  have hsource_bound_nonneg : 0 ≤ source_bound := by
    dsimp [source_bound]
    have hr : 0 < r := by
      simpa [r] using positiveCausticRadius_pos Real.pi_pos n
    positivity
  have hmono :
      ∫ h in window, sourceGaussianTubeFactor r h * likelihood h ∂volume ≤
        ∫ h in window, source_bound * likelihood h ∂volume := by
    apply setIntegral_mono_on hproduct_integrable hscaled_integrable measurableSet_Icc
    intro h hh
    have habs : |h| ≤ positiveCausticFixedAtlasLikelihoodRadius n := abs_le.mpr hh
    have hsource := sourceGaussianTubeFactor_le_on_positiveCaustic_fixedAtlas n habs
    have hlikelihood_nonneg : 0 ≤ likelihood h := Real.exp_nonneg _
    exact mul_le_mul_of_nonneg_right (by simpa [r, source_bound] using hsource)
      hlikelihood_nonneg
  have hmass := positiveCaustic_fixedAtlas_ou_likelihood_fixedWindow_mass n x hx hepsilon
  calc
    ∫ h in Set.Icc (-positiveCausticFixedAtlasLikelihoodRadius n)
        (positiveCausticFixedAtlasLikelihoodRadius n),
        sourceGaussianTubeFactor (positiveCausticRadius Real.pi n) h *
          Real.exp (-‖ouContractedInterpolation Real.pi (epsilon ^ 2)
            (1 / 2 : ℝ) (((positiveCausticRadius Real.pi n + h) /
              positiveCausticRadius Real.pi n) • x)‖ ^ 2 /
            (2 * epsilon ^ 2)) ∂volume =
        ∫ h in window, sourceGaussianTubeFactor r h * likelihood h ∂volume := by
          rfl
    _ ≤ ∫ h in window, source_bound * likelihood h ∂volume := hmono
    _ = source_bound * ∫ h in window, likelihood h ∂volume := by
      rw [MeasureTheory.integral_const_mul]
    _ ≤ source_bound *
        ((8 * (epsilon ^ 2 * (17 * r / 32))) /
          positiveCausticFixedAtlasLinearScale n +
        (4 * Real.sqrt (2 * Real.pi) * epsilon) /
          positiveCausticFixedAtlasLinearScale n) := by
      gcongr
    _ = ((17 * Real.exp (1 / 8 : ℝ) / (32 * Real.pi)) *
        positiveCausticRadius Real.pi n *
        Real.exp (-(positiveCausticRadius Real.pi n ^ 2) / 2)) *
      ((8 * (epsilon ^ 2 *
          (17 * positiveCausticRadius Real.pi n / 32))) /
        positiveCausticFixedAtlasLinearScale n +
      (4 * Real.sqrt (2 * Real.pi) * epsilon) /
        positiveCausticFixedAtlasLinearScale n) := by
      rfl

/-- For every fixed nonnegative refresh scale, the source-weighted
positive-refresh fixed-atlas budgets are summable over the actual radial
circles.  The proof compares them to the literal `q = 0` displayed fixed
atlas tail.  Hence the positive-refresh local estimate is not merely
pointwise in the branch index. -/
theorem summable_positiveCaustic_fixedAtlas_ou_weighted_mass_budget
    (epsilon : ℝ) (hepsilon : 0 ≤ epsilon) :
    Summable (fun n : ℕ =>
      ((17 * Real.exp (1 / 8 : ℝ) / (32 * Real.pi)) *
        positiveCausticRadius Real.pi n *
        Real.exp (-(positiveCausticRadius Real.pi n ^ 2) / 2)) *
      ((8 * (epsilon ^ 2 *
          (17 * positiveCausticRadius Real.pi n / 32))) /
        positiveCausticFixedAtlasLinearScale n +
      (4 * Real.sqrt (2 * Real.pi) * epsilon) /
        positiveCausticFixedAtlasLinearScale n)) := by
  let C : ℝ := 17 * Real.exp (1 / 8 : ℝ) / (32 * Real.pi)
  let M : ℝ := (17 / 4 : ℝ) * epsilon ^ 2 +
    4 * Real.sqrt (2 * Real.pi) * epsilon
  let base : ℕ → ℝ := fun n => positiveCausticRadius Real.pi n *
    Real.exp (-(positiveCausticRadiusSq Real.pi n) / 2)
  have hbase : Summable base := by
    apply (summable_positiveCausticFixedAtlasSourceRemainderComplexity 0).congr
    intro n
    simp [base, positiveCausticFixedAtlasSourceRemainderComplexity,
      positiveCausticFixedAtlasRemainderConstant]
  have hmajorant : Summable (fun n : ℕ => (C * M) * base n) :=
    hbase.mul_left (C * M)
  apply hmajorant.of_nonneg_of_le
  · intro n
    have hr := positiveCausticRadius_pos Real.pi_pos n
    have ha := positiveCausticFixedAtlasLinearScale_pos n
    positivity
  · intro n
    let r := positiveCausticRadius Real.pi n
    let a := positiveCausticFixedAtlasLinearScale n
    let E : ℝ := Real.exp (-(r ^ 2) / 2)
    have hr : 2 ≤ r := by
      simpa [r] using positiveCausticRadius_ge_two Real.pi_pos n
    have hrpos : 0 < r := by linarith
    have ha : 0 < a := by
      simpa [a] using positiveCausticFixedAtlasLinearScale_pos n
    have ha_def : a = Real.pi * r ^ 2 / 2 := by
      dsimp [a, r, positiveCausticFixedAtlasLinearScale]
    have hratio : r / a ≤ 1 := by
      apply (div_le_iff₀ ha).2
      rw [ha_def]
      have hrsq : 2 * r ≤ r ^ 2 := by nlinarith
      have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
      have hpimul : r ^ 2 ≤ Real.pi * r ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hpi) (sq_nonneg r)]
      have hbound : r ≤ Real.pi * r ^ 2 / 2 := by
        calc
        r ≤ r ^ 2 / 2 := by linarith
        _ ≤ Real.pi * r ^ 2 / 2 := by linarith
      simpa using hbound
    have hinv : 1 / a ≤ 1 := by
      apply (div_le_iff₀ ha).2
      rw [ha_def]
      have hrsq : 4 ≤ r ^ 2 := by nlinarith
      nlinarith [Real.pi_gt_three]
    have hmass :
        (8 * (epsilon ^ 2 * (17 * r / 32))) / a +
          (4 * Real.sqrt (2 * Real.pi) * epsilon) / a ≤ M := by
      have hfirst : (8 * (epsilon ^ 2 * (17 * r / 32))) / a ≤
          (17 / 4 : ℝ) * epsilon ^ 2 := by
        calc
          (8 * (epsilon ^ 2 * (17 * r / 32))) / a =
              (17 / 4 : ℝ) * epsilon ^ 2 * (r / a) := by
                field_simp [ne_of_gt ha]
                ring
          _ ≤ (17 / 4 : ℝ) * epsilon ^ 2 * 1 := by gcongr
          _ = (17 / 4 : ℝ) * epsilon ^ 2 := by ring
      have hsecond : (4 * Real.sqrt (2 * Real.pi) * epsilon) / a ≤
          4 * Real.sqrt (2 * Real.pi) * epsilon := by
        calc
          (4 * Real.sqrt (2 * Real.pi) * epsilon) / a =
              (4 * Real.sqrt (2 * Real.pi) * epsilon) * (1 / a) := by
                field_simp [ne_of_gt ha]
          _ ≤ (4 * Real.sqrt (2 * Real.pi) * epsilon) * 1 := by gcongr
          _ = 4 * Real.sqrt (2 * Real.pi) * epsilon := by ring
      dsimp [M]
      linarith
    have hsource_nonneg : 0 ≤ C * r * E := by
      dsimp [C, E]
      positivity
    have hdesired : (C * r * E) *
      ((8 * (epsilon ^ 2 * (17 * r / 32))) / a +
        (4 * Real.sqrt (2 * Real.pi) * epsilon) / a) ≤
      (C * M) * (r * E) := by
      calc
        (C * r * E) *
          ((8 * (epsilon ^ 2 * (17 * r / 32))) / a +
            (4 * Real.sqrt (2 * Real.pi) * epsilon) / a) ≤
          (C * r * E) * M :=
        mul_le_mul_of_nonneg_left hmass hsource_nonneg
      _ = (C * M) * (r * E) := by ring
    simpa [C, M, base, r, E, a,
      positiveCausticRadius_sq Real.pi_pos n] using hdesired

end

end VPSP.P1RadialFixedAtlasLikelihoodEnvelope

#print axioms VPSP.P1RadialFixedAtlasLikelihoodEnvelope.positiveCaustic_fixedAtlas_actual_residual_lower
#print axioms VPSP.P1RadialFixedAtlasLikelihoodEnvelope.sourceGaussianTubeFactor_le_on_positiveCaustic_fixedAtlas
#print axioms VPSP.P1RadialFixedAtlasLikelihoodEnvelope.positiveCaustic_fixedAtlas_actual_gaussian_likelihood_envelope
#print axioms VPSP.P1RadialFixedAtlasLikelihoodEnvelope.positiveCaustic_fixedAtlas_actual_likelihood_window_mass
#print axioms VPSP.P1RadialFixedAtlasLikelihoodEnvelope.positiveCaustic_fixedAtlas_actual_likelihood_fixedWindow_mass
#print axioms VPSP.P1RadialFixedAtlasLikelihoodEnvelope.positiveCaustic_fixedAtlas_actual_likelihood_fixedWindow_mass_explicit
#print axioms VPSP.P1RadialFixedAtlasLikelihoodEnvelope.positiveCaustic_fixedAtlas_ou_residual_lower
#print axioms VPSP.P1RadialFixedAtlasLikelihoodEnvelope.positiveCaustic_fixedAtlas_ou_likelihood_fixedWindow_mass
#print axioms VPSP.P1RadialFixedAtlasLikelihoodEnvelope.positiveCaustic_fixedAtlas_sourceWeighted_ou_likelihood_mass
#print axioms VPSP.P1RadialFixedAtlasLikelihoodEnvelope.summable_positiveCaustic_fixedAtlas_ou_weighted_mass_budget
