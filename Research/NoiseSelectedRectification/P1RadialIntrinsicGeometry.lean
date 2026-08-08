import Research.NoiseSelectedRectification.RadialTwistCausticRadiusSummability
import Research.NoiseSelectedRectification.RadialTwistMidpointCausticTubeCoordinates

/-!
# Intrinsic annular geometry of the radial P1 witness

This module records geometric facts about the *actual* countable circle
family before any posterior majorant is used.  In particular, neighbouring
circle radii have an explicit inverse-radius separation.  That separation is
the geometric source of a disjoint annular tubular scale; it is not obtained
from the already-summable posterior coefficients.
-/

namespace VPSP.P1RadialIntrinsicGeometry

open VPSP.RadialTwistCausticRadiusSummability
open VPSP.GaussianRadialTwist
open VPSP.RadialTwistDissipation
open VPSP.RadialTwistMidpointPosteriorVelocity
open VPSP.RadialTwistMidpointCausticTubeCoordinates

noncomputable section

/-- Radius of the `n`th circle in the explicit positive midpoint-caustic
tail. -/
def positiveCausticRadius (κ : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (positiveCausticRadiusSq κ n)

theorem positiveCausticRadius_pos {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    0 < positiveCausticRadius κ n := by
  unfold positiveCausticRadius
  apply Real.sqrt_pos.2
  linarith [positiveCausticRadiusSq_ge_four hκ n]

theorem positiveCausticRadius_sq {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    positiveCausticRadius κ n ^ 2 = positiveCausticRadiusSq κ n := by
  unfold positiveCausticRadius
  exact Real.sq_sqrt (by linarith [positiveCausticRadiusSq_ge_four hκ n])

theorem positiveCausticRadius_le_succ {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    positiveCausticRadius κ n ≤ positiveCausticRadius κ (n + 1) := by
  unfold positiveCausticRadius
  apply Real.sqrt_le_sqrt
  exact (strictMono_positiveCausticRadiusSq hκ).monotone (Nat.le_succ n)

/-- Exact radial separation of successive physical circles.  The numerator
is the squared-radius lattice gap, while the denominator is the genuine
geometric sum of radii. -/
theorem positiveCausticRadius_succ_sub {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    positiveCausticRadius κ (n + 1) - positiveCausticRadius κ n =
      (2 * Real.pi / κ) /
        (positiveCausticRadius κ (n + 1) + positiveCausticRadius κ n) := by
  let r := positiveCausticRadius κ n
  let r' := positiveCausticRadius κ (n + 1)
  have hr : 0 < r := by simpa [r] using positiveCausticRadius_pos hκ n
  have hr' : 0 < r' := by simpa [r'] using positiveCausticRadius_pos hκ (n + 1)
  have hsum : r' + r ≠ 0 := ne_of_gt (add_pos hr' hr)
  have hsquare : r' ^ 2 - r ^ 2 = 2 * Real.pi / κ := by
    rw [positiveCausticRadius_sq hκ (n + 1), positiveCausticRadius_sq hκ n]
    exact positiveCausticRadiusSq_succ_sub (ne_of_gt hκ) n
  change r' - r = (2 * Real.pi / κ) / (r' + r)
  apply (eq_div_iff hsum).2
  calc
    (r' - r) * (r' + r) = r' ^ 2 - r ^ 2 := by ring
    _ = 2 * Real.pi / κ := hsquare

/-- The annular separation has a uniform inverse-radius lower bound.  This
is the first factor needed to derive the `rho^(-q)` part of the intrinsic
tube complexity from geometry rather than from a summable coefficient list. -/
theorem positiveCausticRadius_succ_sub_ge_inverse_radius
    {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    Real.pi / (κ * positiveCausticRadius κ (n + 1)) ≤
      positiveCausticRadius κ (n + 1) - positiveCausticRadius κ n := by
  let r := positiveCausticRadius κ n
  let r' := positiveCausticRadius κ (n + 1)
  have hr : 0 < r := by simpa [r] using positiveCausticRadius_pos hκ n
  have hr' : 0 < r' := by simpa [r'] using positiveCausticRadius_pos hκ (n + 1)
  have hsum_pos : 0 < r' + r := add_pos hr' hr
  have hsum_le : r' + r ≤ 2 * r' := by
    have hle : r ≤ r' := by simpa [r, r'] using positiveCausticRadius_le_succ hκ n
    linarith
  have hnum : 0 ≤ 2 * Real.pi / κ := by positivity
  have hdiv : (2 * Real.pi / κ) / (2 * r') ≤
      (2 * Real.pi / κ) / (r' + r) :=
    div_le_div_of_nonneg_left hnum hsum_pos hsum_le
  rw [positiveCausticRadius_succ_sub hκ n]
  calc
    Real.pi / (κ * r') = (2 * Real.pi / κ) / (2 * r') := by
      field_simp [ne_of_gt hκ, ne_of_gt hr']
    _ ≤ (2 * Real.pi / κ) / (r' + r) := hdiv

/-- A canonical geometry-only annular tube radius.  It is one quarter of the
inverse-radius gap scale, independent of the subsequently chosen analytic
normal-majorant width. -/
def positiveCausticGeometricTubeRadius (κ : ℝ) (n : ℕ) : ℝ :=
  Real.pi / (4 * κ * positiveCausticRadius κ (n + 1))

/-- The lower normal scale supplied by the actual midpoint derivative in the
product norm.  This is the coefficient in the proved local estimate
`|κ| r² |h| / 4 ≤ ‖midpointInterpolation …‖`; for the positive radial family
we may write it without an absolute value. -/
def positiveCausticNormalScale (κ : ℝ) (n : ℕ) : ℝ :=
  κ * positiveCausticRadius κ n ^ 2 / 4

theorem positiveCausticRadius_ge_two {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    2 ≤ positiveCausticRadius κ n := by
  unfold positiveCausticRadius
  apply Real.le_sqrt_of_sq_le
  linarith [positiveCausticRadiusSq_ge_four hκ n]

theorem positiveCausticNormalScale_pos {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    0 < positiveCausticNormalScale κ n := by
  unfold positiveCausticNormalScale
  have hr : 0 < positiveCausticRadius κ n := positiveCausticRadius_pos hκ n
  have hrsq : 0 < positiveCausticRadius κ n ^ 2 := sq_pos_of_pos hr
  positivity

theorem positiveCausticGeometricTubeRadius_pos {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    0 < positiveCausticGeometricTubeRadius κ n := by
  unfold positiveCausticGeometricTubeRadius
  apply div_pos Real.pi_pos
  exact mul_pos (mul_pos (by norm_num) hκ)
    (positiveCausticRadius_pos hκ (n + 1))

theorem two_mul_positiveCausticGeometricTubeRadius_le_gap
    {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    2 * positiveCausticGeometricTubeRadius κ n ≤
      positiveCausticRadius κ (n + 1) - positiveCausticRadius κ n := by
  unfold positiveCausticGeometricTubeRadius
  have hgap := positiveCausticRadius_succ_sub_ge_inverse_radius hκ n
  calc
    2 * (Real.pi / (4 * κ * positiveCausticRadius κ (n + 1))) =
        (1 / 2 : ℝ) *
          (Real.pi / (κ * positiveCausticRadius κ (n + 1))) := by
      field_simp [ne_of_gt hκ, ne_of_gt (positiveCausticRadius_pos hκ (n + 1))]
      ring
    _ ≤ Real.pi / (κ * positiveCausticRadius κ (n + 1)) := by
      have hden : 0 < κ * positiveCausticRadius κ (n + 1) :=
        mul_pos hκ (positiveCausticRadius_pos hκ (n + 1))
      have hnonneg : 0 ≤ Real.pi / (κ * positiveCausticRadius κ (n + 1)) :=
        div_nonneg Real.pi_pos.le hden.le
      linarith
    _ ≤ positiveCausticRadius κ (n + 1) - positiveCausticRadius κ n := hgap

/-- The successive radius increment is at most a fixed multiple of the
inverse twist.  Together with the exact gap identity this gives an explicit
comparison between two adjacent *physical* circles, not merely between their
squared-radius labels. -/
theorem positiveCausticRadius_succ_sub_le_inverse_twist
    {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    positiveCausticRadius κ (n + 1) - positiveCausticRadius κ n ≤
      Real.pi / (2 * κ) := by
  let r := positiveCausticRadius κ n
  let r' := positiveCausticRadius κ (n + 1)
  have hr : 2 ≤ r := by simpa [r] using positiveCausticRadius_ge_two hκ n
  have hr' : 2 ≤ r' := by
    simpa [r'] using positiveCausticRadius_ge_two hκ (n + 1)
  have hsum : 4 ≤ r' + r := by linarith
  have hnum : 0 ≤ 2 * Real.pi / κ := by positivity
  have hdiv : (2 * Real.pi / κ) / (r' + r) ≤ (2 * Real.pi / κ) / 4 := by
    exact div_le_div_of_nonneg_left hnum (by norm_num) hsum
  rw [positiveCausticRadius_succ_sub hκ n]
  calc
    (2 * Real.pi / κ) / (r' + r) ≤ (2 * Real.pi / κ) / 4 := hdiv
    _ = Real.pi / (2 * κ) := by field_simp [ne_of_gt hκ]; ring

/-- The annular tube radius and the actual normal linear scale have a
uniformly positive product on the entire countable radial fibre.  This is the
geometric nondegeneracy factor required by a Gaussian tube budget: shrinking
tube width is compensated by the increasing normal derivative. -/
theorem positiveCausticTubeRadius_mul_normalScale_ge
    {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    Real.pi / (8 * (1 + Real.pi / (4 * κ))) ≤
      positiveCausticGeometricTubeRadius κ n *
        positiveCausticNormalScale κ n := by
  let r := positiveCausticRadius κ n
  let r' := positiveCausticRadius κ (n + 1)
  let a : ℝ := 1 + Real.pi / (4 * κ)
  have hr_pos : 0 < r := by simpa [r] using positiveCausticRadius_pos hκ n
  have hr_ge : 2 ≤ r := by simpa [r] using positiveCausticRadius_ge_two hκ n
  have hr'_pos : 0 < r' := by simpa [r'] using positiveCausticRadius_pos hκ (n + 1)
  have ha_pos : 0 < a := by
    dsimp [a]
    positivity
  have hgap := positiveCausticRadius_succ_sub_le_inverse_twist hκ n
  have hsucc_linear : r' ≤ r + Real.pi / (2 * κ) := by
    change r' - r ≤ Real.pi / (2 * κ) at hgap
    linarith
  have hlinear_scaled : r + Real.pi / (2 * κ) ≤ r * a := by
    dsimp [a]
    have hfactor : 0 ≤ Real.pi / (4 * κ) := by positivity
    have hterm : Real.pi / (2 * κ) ≤ r * (Real.pi / (4 * κ)) := by
      rw [show Real.pi / (2 * κ) = 2 * (Real.pi / (4 * κ)) by
        field_simp [ne_of_gt hκ]
        ring]
      exact mul_le_mul_of_nonneg_right hr_ge hfactor
    nlinarith
  have hsucc_scaled : r' ≤ r * a := hsucc_linear.trans hlinear_scaled
  have htwo_r : 2 * r ≤ r ^ 2 := by nlinarith
  have hscale : 2 * r' ≤ a * r ^ 2 := by
    calc
      2 * r' ≤ 2 * (r * a) := by gcongr
      _ = a * (2 * r) := by ring
      _ ≤ a * r ^ 2 := by gcongr
  have hidentity :
      positiveCausticGeometricTubeRadius κ n *
          positiveCausticNormalScale κ n =
        Real.pi * r ^ 2 / (16 * r') := by
    unfold positiveCausticGeometricTubeRadius positiveCausticNormalScale
    change (Real.pi / (4 * κ * r')) * (κ * r ^ 2 / 4) =
      Real.pi * r ^ 2 / (16 * r')
    field_simp [ne_of_gt hκ, ne_of_gt hr'_pos]
    ring
  rw [hidentity]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [hscale, Real.pi_pos]

/-- The geometric normal scale is not a formal label: on every positive
caustic circle it is realized by a genuine small normal window of the
nonlinear midpoint map.  The window may still depend on the circle through
the Taylor remainder; this theorem deliberately does not promote that local
fact to an unproved global chart envelope. -/
theorem exists_positiveCaustic_actual_normal_window
    {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    ∃ ρ > 0, ∀ (x : ℝ × ℝ),
      radiusSquared x = positiveCausticRadius κ n ^ 2 →
      ∀ h : ℝ, |h| ≤ ρ →
        positiveCausticNormalScale κ n * |h| ≤
          ‖midpointInterpolation κ
            (((positiveCausticRadius κ n + h) / positiveCausticRadius κ n) • x)‖ ∧
        ‖midpointInterpolation κ
          (((positiveCausticRadius κ n + h) / positiveCausticRadius κ n) • x)‖ ≤
          8 * (positiveCausticNormalScale κ n * |h|) := by
  let r := positiveCausticRadius κ n
  have hr : 0 < r := by simpa [r] using positiveCausticRadius_pos hκ n
  have hradius : r ^ 2 ∈ midpointCausticRadiusSqSet κ := by
    rw [positiveCausticRadius_sq hκ n]
    exact positiveCausticRadiusSq_mem hκ n
  obtain ⟨ρ, hρ, hcomparison⟩ :=
    exists_circleUniform_midpointOutput_linear_normal_comparison
      (ne_of_gt hκ) hr hradius
  refine ⟨ρ, hρ, ?_⟩
  intro x hx h hh
  obtain ⟨hlower, hupper⟩ := hcomparison x (by simpa [r] using hx) h hh
  have hlower' : κ * r ^ 2 * |h| / 4 ≤
      ‖midpointInterpolation κ (((r + h) / r) • x)‖ := by
    simpa [abs_of_pos hκ] using hlower
  have hupper' : ‖midpointInterpolation κ (((r + h) / r) • x)‖ ≤
      2 * (κ * r ^ 2 * |h|) := by
    simpa [abs_of_pos hκ] using hupper
  constructor
  · unfold positiveCausticNormalScale
    change (κ * r ^ 2 / 4) * |h| ≤ ‖midpointInterpolation κ (((r + h) / r) • x)‖
    calc
      (κ * r ^ 2 / 4) * |h| = κ * r ^ 2 * |h| / 4 := by ring
      _ ≤ ‖midpointInterpolation κ (((r + h) / r) • x)‖ := hlower'
  · unfold positiveCausticNormalScale
    change ‖midpointInterpolation κ (((r + h) / r) • x)‖ ≤
      8 * ((κ * r ^ 2 / 4) * |h|)
    calc
      ‖midpointInterpolation κ (((r + h) / r) • x)‖ ≤ 2 * (κ * r ^ 2 * |h|) := hupper'
      _ = 8 * ((κ * r ^ 2 / 4) * |h|) := by ring

/-- The part of the intrinsic tube complexity controlled solely by the
actual Gaussian radial weight, canonical geometric tube width, and normal
linear scale.  Unlike the earlier posterior-coefficient majorant, this
definition is assembled from geometric factors before any likelihood-series
coefficient is invoked. -/
def positiveCausticIntrinsicKernelBudget (κ : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(positiveCausticRadiusSq κ n) / 2) /
    (positiveCausticGeometricTubeRadius κ n * positiveCausticNormalScale κ n)

theorem positiveCausticIntrinsicKernelBudget_nonneg
    {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    0 ≤ positiveCausticIntrinsicKernelBudget κ n := by
  unfold positiveCausticIntrinsicKernelBudget
  exact div_nonneg (Real.exp_nonneg _)
    (mul_pos (positiveCausticGeometricTubeRadius_pos hκ n)
      (positiveCausticNormalScale_pos hκ n)).le

/-- The radial Gaussian factor remains summable after paying for both the
shrinking geometric tube radius and the increasing normal derivative.  This
is a non-tautological `G_q` precursor: it proves the Gaussian/nondegeneracy
part directly from physical radii, but intentionally does not assert the
still-open polynomial remainder and chart-cover factors. -/
theorem norm_positiveCausticIntrinsicKernelBudget_le
    {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    ‖positiveCausticIntrinsicKernelBudget κ n‖ ≤
      Real.exp (-(positiveCausticRadiusSq κ n) / 2) /
        (Real.pi / (8 * (1 + Real.pi / (4 * κ)))) := by
  let C : ℝ := Real.pi / (8 * (1 + Real.pi / (4 * κ)))
  let D : ℝ := positiveCausticGeometricTubeRadius κ n * positiveCausticNormalScale κ n
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hD : 0 < D := by
    dsimp [D]
    exact mul_pos (positiveCausticGeometricTubeRadius_pos hκ n)
      (positiveCausticNormalScale_pos hκ n)
  have hCD : C ≤ D := by
    simpa [C, D] using positiveCausticTubeRadius_mul_normalScale_ge hκ n
  have hbound :
      Real.exp (-(positiveCausticRadiusSq κ n) / 2) / D ≤
        Real.exp (-(positiveCausticRadiusSq κ n) / 2) / C :=
    div_le_div_of_nonneg_left (Real.exp_nonneg _) hC hCD
  rw [show ‖positiveCausticIntrinsicKernelBudget κ n‖ =
      positiveCausticIntrinsicKernelBudget κ n by
        exact Real.norm_of_nonneg (positiveCausticIntrinsicKernelBudget_nonneg hκ n)]
  simpa [positiveCausticIntrinsicKernelBudget, C, D] using hbound

theorem summable_positiveCausticIntrinsicKernelBudget
    {κ : ℝ} (hκ : 0 < κ) :
    Summable (positiveCausticIntrinsicKernelBudget κ) := by
  let C : ℝ := Real.pi / (8 * (1 + Real.pi / (4 * κ)))
  have hmajorant : Summable (fun n : ℕ =>
      Real.exp (-(positiveCausticRadiusSq κ n) / 2) / C) := by
    exact (summable_exp_neg_positiveCausticRadiusSq_half hκ).div_const C
  apply hmajorant.of_norm_bounded
  intro n
  simpa [C] using norm_positiveCausticIntrinsicKernelBudget_le hκ n

end

end VPSP.P1RadialIntrinsicGeometry

#print axioms VPSP.P1RadialIntrinsicGeometry.positiveCausticRadius_succ_sub
#print axioms VPSP.P1RadialIntrinsicGeometry.positiveCausticRadius_succ_sub_ge_inverse_radius
#print axioms VPSP.P1RadialIntrinsicGeometry.two_mul_positiveCausticGeometricTubeRadius_le_gap
#print axioms VPSP.P1RadialIntrinsicGeometry.positiveCausticTubeRadius_mul_normalScale_ge
#print axioms VPSP.P1RadialIntrinsicGeometry.exists_positiveCaustic_actual_normal_window
#print axioms VPSP.P1RadialIntrinsicGeometry.summable_positiveCausticIntrinsicKernelBudget
