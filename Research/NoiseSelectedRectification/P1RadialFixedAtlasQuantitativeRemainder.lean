import Research.NoiseSelectedRectification.P1RadialFixedAtlasGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Explicit fixed-atlas remainder bounds for the radial P1 witness

The earlier radial fixed-atlas module deliberately kept the local quadratic
remainder constant existential.  That is insufficient for the displayed P1
complexity condition: a pointwise `C_n` obtained separately on each circle
need not have any summable growth.  This module starts to close that gap by
using the exact radial formula.  On the fixed spacing window
`|h| <= 1 / (8 r_n)`, the normal-form remainder is bounded by an explicit
polynomial, `200 r_n^3 |h|^2`, uniformly around the whole circle.

The constant is intentionally coarse.  Its role is not optimal asymptotics;
it is a transparent polynomial bound which is strong enough to be paid for by
the literal Gaussian circle tail.  No local compactness choice is hidden in
the statement.
-/

namespace VPSP.P1RadialFixedAtlasQuantitativeRemainder

open VPSP.P1RadialFixedAtlasGeometry
open VPSP.P1RadialIntrinsicGeometry
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistDissipation
open VPSP.RadialTwistMidpointPosteriorVelocity
open VPSP.RadialTwistMidpointCausticLinearization
open VPSP.RadialTwistMidpointCausticRadialRemainder
open VPSP.RadialTwistMidpointCausticCircleNormalRemainder
open VPSP.RadialTwistOUContractedSurjectivity

noncomputable section

private theorem one_sub_cos_nonneg (u : ℝ) : 0 ≤ 1 - Real.cos u := by
  linarith [Real.cos_le_one u]

/-- Elementary second-order cosine control, stated here explicitly so the
normal-form proof records where its quadratic order comes from. -/
private theorem one_sub_cos_le_half_sq (u : ℝ) :
    1 - Real.cos u ≤ u ^ 2 / 2 := by
  have habs : |Real.sin (u / 2)| ≤ |u / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
    rw [show Real.sin (u / 2) ^ 2 = |Real.sin (u / 2)| ^ 2 by rw [sq_abs],
      show (u / 2) ^ 2 = |u / 2| ^ 2 by rw [sq_abs]]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have htrig := Real.sin_sq_eq_half_sub (u / 2)
  rw [show 2 * (u / 2) = u by ring] at htrig
  nlinarith

private theorem fixed_window_abs_le_radius (r h : ℝ)
    (hr : 2 ≤ r) (hh : |h| ≤ 1 / (8 * r)) : |h| ≤ r := by
  have hrp : 0 < r := by linarith
  have hfrac : 1 / (8 * r) ≤ r := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * r)).2
    nlinarith
  exact hh.trans hfrac

/-- The phase increment in the fixed normal window is linear in `r |h|`.
This is the only point at which the fixed radius enters the trigonometric
part of the estimate. -/
private theorem fixed_window_phase_bound (r h : ℝ)
    (hr : 2 ≤ r) (hh : |h| ≤ 1 / (8 * r)) :
    |Real.pi * (2 * r * h + h ^ 2)| ≤ 12 * r * |h| := by
  have hrp : 0 < r := by linarith
  have habs : |h| ≤ r := fixed_window_abs_le_radius r h hr hh
  have hq : |h ^ 2| ≤ r * |h| := by
    rw [abs_of_nonneg (sq_nonneg h), show h ^ 2 = |h| ^ 2 by rw [sq_abs]]
    nlinarith [mul_nonneg (sub_nonneg.mpr habs) (abs_nonneg h)]
  have hinside : |2 * r * h + h ^ 2| ≤ 3 * r * |h| := by
    calc
      |2 * r * h + h ^ 2| ≤ |2 * r * h| + |h ^ 2| := abs_add_le _ _
      _ = 2 * r * |h| + |h ^ 2| := by simp [abs_of_pos hrp]
      _ ≤ 2 * r * |h| + r * |h| := by gcongr
      _ = 3 * r * |h| := by ring
  calc
    |Real.pi * (2 * r * h + h ^ 2)| = Real.pi * |2 * r * h + h ^ 2| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
    _ ≤ 4 * (3 * r * |h|) :=
      mul_le_mul Real.pi_le_four hinside (abs_nonneg _) (by norm_num)
    _ = 12 * r * |h| := by ring

private theorem fixed_window_radius_abs_product (r h : ℝ)
    (hr : 2 ≤ r) (hh : |h| ≤ 1 / (8 * r)) :
    r * |h| ≤ 1 / 8 := by
  have hrp : 0 < r := by linarith
  calc
    r * |h| ≤ r * (1 / (8 * r)) := by gcongr
    _ = 1 / 8 := by field_simp [ne_of_gt hrp]

private theorem midpointAxisMap_formula (s : ℝ) :
    midpointAxisMap Real.pi s =
      (s * (1 + Real.cos (affineProfile Real.pi (s ^ 2))) / 2,
        s * Real.sin (affineProfile Real.pi (s ^ 2)) / 2) := by
  ext <;>
    simp [midpointAxisMap, midpointInterpolation, affineRadialTwist, radialTwist,
      rotate, radiusSquared] <;>
    ring

private theorem positive_caustic_phase (n : ℕ) :
    affineProfile Real.pi (positiveCausticRadius Real.pi n ^ 2) =
      ((n : ℤ) : ℝ) * (2 * Real.pi) + Real.pi := by
  rw [positiveCausticRadius_sq Real.pi_pos]
  unfold positiveCausticRadiusSq affineProfile
  push_cast
  field_simp [Real.pi_ne_zero]
  ring

private theorem sin_at_positive_caustic_increment (n : ℕ) (h : ℝ) :
    Real.sin (affineProfile Real.pi ((positiveCausticRadius Real.pi n + h) ^ 2)) =
      -Real.sin (Real.pi *
        ((positiveCausticRadius Real.pi n + h) ^ 2 - positiveCausticRadius Real.pi n ^ 2)) := by
  have hshift :
      affineProfile Real.pi ((positiveCausticRadius Real.pi n + h) ^ 2) =
        affineProfile Real.pi (positiveCausticRadius Real.pi n ^ 2) +
          Real.pi * ((positiveCausticRadius Real.pi n + h) ^ 2 -
            positiveCausticRadius Real.pi n ^ 2) := by
    unfold affineProfile
    ring
  rw [hshift, positive_caustic_phase]
  rw [show ((n : ℤ) : ℝ) * (2 * Real.pi) + Real.pi +
      Real.pi * ((positiveCausticRadius Real.pi n + h) ^ 2 -
        positiveCausticRadius Real.pi n ^ 2) =
        (Real.pi + Real.pi * ((positiveCausticRadius Real.pi n + h) ^ 2 -
          positiveCausticRadius Real.pi n ^ 2)) + ((n : ℤ) : ℝ) * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi, Real.sin_add, Real.sin_pi, Real.cos_pi]
  ring

private theorem cos_at_positive_caustic_increment (n : ℕ) (h : ℝ) :
    Real.cos (affineProfile Real.pi ((positiveCausticRadius Real.pi n + h) ^ 2)) =
      -Real.cos (Real.pi *
        ((positiveCausticRadius Real.pi n + h) ^ 2 - positiveCausticRadius Real.pi n ^ 2)) := by
  have hshift :
      affineProfile Real.pi ((positiveCausticRadius Real.pi n + h) ^ 2) =
        affineProfile Real.pi (positiveCausticRadius Real.pi n ^ 2) +
          Real.pi * ((positiveCausticRadius Real.pi n + h) ^ 2 -
            positiveCausticRadius Real.pi n ^ 2) := by
    unfold affineProfile
    ring
  rw [hshift, positive_caustic_phase]
  rw [show ((n : ℤ) : ℝ) * (2 * Real.pi) + Real.pi +
      Real.pi * ((positiveCausticRadius Real.pi n + h) ^ 2 -
        positiveCausticRadius Real.pi n ^ 2) =
        (Real.pi + Real.pi * ((positiveCausticRadius Real.pi n + h) ^ 2 -
          positiveCausticRadius Real.pi n ^ 2)) + ((n : ℤ) : ℝ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, Real.cos_add, Real.sin_pi, Real.cos_pi]
  ring

/-- An explicit axis normal-form bound for the actual midpoint map.  The
constant is polynomial in the circle radius and valid on the fixed atlas
window, so it is suitable for Gaussian tail summation. -/
theorem positiveCaustic_axis_fixedAtlas_quadratic_remainder (n : ℕ) (h : ℝ)
    (hh : |h| ≤ positiveCausticFixedAtlasNormalRadius n) :
    ‖midpointInterpolation Real.pi (positiveCausticRadius Real.pi n + h, 0) -
        midpointInterpolation Real.pi (positiveCausticRadius Real.pi n, 0) -
        causticLinearization Real.pi (positiveCausticRadius Real.pi n, 0) (h, 0)‖ ≤
      (100 * positiveCausticRadius Real.pi n ^ 3) * |h| ^ 2 := by
  let r := positiveCausticRadius Real.pi n
  let d := Real.pi * ((r + h) ^ 2 - r ^ 2)
  change ‖midpointInterpolation Real.pi (r + h, 0) - midpointInterpolation Real.pi (r, 0) -
      causticLinearization Real.pi (r, 0) (h, 0)‖ ≤ (100 * r ^ 3) * |h| ^ 2
  have hr : 2 ≤ r := by simpa [r] using positiveCausticRadius_ge_two Real.pi_pos n
  have hrp : 0 < r := by linarith
  have hh' : |h| ≤ 1 / (8 * r) := by
    simpa [positiveCausticFixedAtlasNormalRadius, r] using hh
  have hphase : d = Real.pi * (2 * r * h + h ^ 2) := by
    dsimp [d]
    ring
  have hd : |d| ≤ 12 * r * |h| := by
    rw [hphase]
    exact fixed_window_phase_bound r h hr hh'
  have hrad : r * |h| ≤ 1 / 8 := fixed_window_radius_abs_product r h hr hh'
  have habs : |h| ≤ r := fixed_window_abs_le_radius r h hr hh'
  have hsum : |r + h| ≤ 2 * r := by
    calc
      |r + h| ≤ |r| + |h| := abs_add_le _ _
      _ = r + |h| := by rw [abs_of_pos hrp]
      _ ≤ r + r := by gcongr
      _ = 2 * r := by ring
  have hcos0 : 0 ≤ 1 - Real.cos d := one_sub_cos_nonneg d
  have hcos : 1 - Real.cos d ≤ d ^ 2 / 2 := one_sub_cos_le_half_sq d
  have hdsq : d ^ 2 ≤ (12 * r * |h|) ^ 2 := by
    rw [show d ^ 2 = |d| ^ 2 by rw [sq_abs]]
    exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hdcube : |d| ^ 3 ≤ (12 * r * |h|) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) hd 3
  have hfirst :
      |(r + h) * (1 - Real.cos d) / 2| ≤ 72 * r ^ 3 * |h| ^ 2 := by
    calc
      |(r + h) * (1 - Real.cos d) / 2| =
          |r + h| * (1 - Real.cos d) / 2 := by
        rw [abs_div, abs_mul, abs_of_nonneg hcos0, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ (2 * r) * (d ^ 2 / 2) / 2 := by
        gcongr
      _ ≤ (2 * r) * ((12 * r * |h|) ^ 2 / 2) / 2 := by
        gcongr
      _ = 72 * r ^ 3 * |h| ^ 2 := by ring
  have hlinear :
      causticLinearization Real.pi (r, 0) (h, 0) = (0, -Real.pi * r ^ 2 * h) := by
    ext <;> simp [causticLinearization, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have hmidzero : midpointInterpolation Real.pi (r, 0) = 0 := by
    apply midpointInterpolation_eq_zero_of_radiusSq_mem
      (positiveCausticRadiusSq_mem Real.pi_pos n)
    simpa [radiusSquared, r] using positiveCausticRadius_sq Real.pi_pos n
  have hsin :
      Real.sin (affineProfile Real.pi ((r + h) ^ 2)) = -Real.sin d := by
    simpa [r, d] using sin_at_positive_caustic_increment n h
  have hcosphase :
      Real.cos (affineProfile Real.pi ((r + h) ^ 2)) = -Real.cos d := by
    simpa [r, d] using cos_at_positive_caustic_increment n h
  have hmap : midpointInterpolation Real.pi (r + h, 0) =
      ((r + h) * (1 - Real.cos d) / 2, -(r + h) * Real.sin d / 2) := by
    change midpointAxisMap Real.pi (r + h) = _
    rw [midpointAxisMap_formula (r + h)]
    ext <;> rw [hsin, hcosphase] <;> ring
  have hsecondA : |-(Real.pi * r * h ^ 2 / 2)| ≤ 2 * r ^ 3 * |h| ^ 2 := by
    rw [abs_neg, abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
      abs_of_pos hrp, abs_of_nonneg (sq_nonneg h),
      show h ^ 2 = |h| ^ 2 by rw [sq_abs],
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hr3 : r ≤ r ^ 3 := by nlinarith [sq_nonneg (r - 1)]
    calc
      Real.pi * r * |h| ^ 2 / 2 ≤ 4 * r * |h| ^ 2 / 2 := by
        gcongr
        exact Real.pi_le_four
      _ = 2 * r * |h| ^ 2 := by ring
      _ ≤ 2 * r ^ 3 * |h| ^ 2 := by gcongr
  have hsecondB : |r * (d - Real.sin d) / 2| ≤ 18 * r ^ 3 * |h| ^ 2 := by
    have hsinrem : |d - Real.sin d| ≤ |d| ^ 3 / 6 := Real.abs_sub_sin_le d
    calc
      |r * (d - Real.sin d) / 2| = r * |d - Real.sin d| / 2 := by
        rw [abs_div, abs_mul, abs_of_pos hrp, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ r * (|d| ^ 3 / 6) / 2 := by gcongr
      _ ≤ r * ((12 * r * |h|) ^ 3 / 6) / 2 := by gcongr
      _ = 144 * r ^ 4 * |h| ^ 3 := by ring
      _ ≤ 18 * r ^ 3 * |h| ^ 2 := by
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 18 * r ^ 3 * |h| ^ 2)
          (sub_nonneg.mpr hrad)]
  have hsecondC : |h * Real.sin d / 2| ≤ 6 * r ^ 3 * |h| ^ 2 := by
    have hsinabs : |Real.sin d| ≤ |d| := Real.abs_sin_le_abs
    calc
      |h * Real.sin d / 2| = |h| * |Real.sin d| / 2 := by
        rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ |h| * |d| / 2 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsinabs (abs_nonneg h)) (by norm_num)
      _ ≤ |h| * (12 * r * |h|) / 2 := by gcongr
      _ = 6 * r * |h| ^ 2 := by ring
      _ ≤ 6 * r ^ 3 * |h| ^ 2 := by
        have hr3 : r ≤ r ^ 3 := by nlinarith [sq_nonneg (r - 1)]
        gcongr
  have hsecond :
      |-(Real.pi * r * h ^ 2 / 2) + r * (d - Real.sin d) / 2 -
          h * Real.sin d / 2| ≤ 26 * r ^ 3 * |h| ^ 2 := by
    calc
      |-(Real.pi * r * h ^ 2 / 2) + r * (d - Real.sin d) / 2 -
          h * Real.sin d / 2| ≤
          |-(Real.pi * r * h ^ 2 / 2)| + |r * (d - Real.sin d) / 2| +
            |h * Real.sin d / 2| := by
        calc
          |-(Real.pi * r * h ^ 2 / 2) + r * (d - Real.sin d) / 2 -
              h * Real.sin d / 2| =
              |(-(Real.pi * r * h ^ 2 / 2) + r * (d - Real.sin d) / 2) +
                -(h * Real.sin d / 2)| := by
            congr 1
          _ ≤ |-(Real.pi * r * h ^ 2 / 2) + r * (d - Real.sin d) / 2| +
                |-(h * Real.sin d / 2)| := abs_add_le _ _
          _ = |-(Real.pi * r * h ^ 2 / 2) + r * (d - Real.sin d) / 2| +
                |h * Real.sin d / 2| := by rw [abs_neg]
          _ ≤ |-(Real.pi * r * h ^ 2 / 2)| + |r * (d - Real.sin d) / 2| +
                |h * Real.sin d / 2| := by gcongr; exact abs_add_le _ _
      _ ≤ 2 * r ^ 3 * |h| ^ 2 + 18 * r ^ 3 * |h| ^ 2 +
          6 * r ^ 3 * |h| ^ 2 := by gcongr
      _ = 26 * r ^ 3 * |h| ^ 2 := by ring
  rw [hmidzero, hlinear, hmap]
  have hpairs :
      ((r + h) * (1 - Real.cos d) / 2, -(r + h) * Real.sin d / 2) - 0 -
          (0, -Real.pi * r ^ 2 * h) =
        ((r + h) * (1 - Real.cos d) / 2,
          -(r + h) * Real.sin d / 2 + Real.pi * r ^ 2 * h) := by
    ext <;> simp
  rw [hpairs]
  change ‖((r + h) * (1 - Real.cos d) / 2,
      -(r + h) * Real.sin d / 2 + Real.pi * r ^ 2 * h)‖ ≤
    100 * r ^ 3 * |h| ^ 2
  have hsecondEq :
      -(r + h) * Real.sin d / 2 + Real.pi * r ^ 2 * h =
        -(Real.pi * r * h ^ 2 / 2) + r * (d - Real.sin d) / 2 -
          h * Real.sin d / 2 := by
    dsimp [d]
    ring
  rw [hsecondEq]
  simp only [Prod.norm_def, Real.norm_eq_abs]
  apply max_le
  · calc
      |(r + h) * (1 - Real.cos d) / 2| ≤ 72 * r ^ 3 * |h| ^ 2 := hfirst
      _ ≤ 100 * r ^ 3 * |h| ^ 2 := by
        gcongr
        norm_num
  · calc
      |-(Real.pi * r * h ^ 2 / 2) + r * (d - Real.sin d) / 2 -
          h * Real.sin d / 2| ≤ 26 * r ^ 3 * |h| ^ 2 := hsecond
      _ ≤ 100 * r ^ 3 * |h| ^ 2 := by
        gcongr
        norm_num

/-- Uniform circle version of the explicit radial remainder.  The factor two
is the already formalized operator bound for rotation in the product max norm.
Thus `200 r_n^3` is a globally stated, not locally chosen, fixed-atlas field. -/
theorem positiveCaustic_fixedAtlas_quadratic_remainder (n : ℕ)
    (x : ℝ × ℝ) (hx : radiusSquared x = positiveCausticRadius Real.pi n ^ 2)
    (h : ℝ) (hh : |h| ≤ positiveCausticFixedAtlasNormalRadius n) :
    ‖midpointInterpolation Real.pi
        (((positiveCausticRadius Real.pi n + h) / positiveCausticRadius Real.pi n) • x) -
        midpointInterpolation Real.pi x -
        causticLinearization Real.pi x
          ((h / positiveCausticRadius Real.pi n) • x)‖ ≤
      (200 * positiveCausticRadius Real.pi n ^ 3) * |h| ^ 2 := by
  let r := positiveCausticRadius Real.pi n
  have hr : r ≠ 0 := ne_of_gt (positiveCausticRadius_pos Real.pi_pos n)
  have haxisRadius : radiusSquared (r, 0) = radiusSquared x := by
    simpa [r, radiusSquared] using hx.symm
  obtain ⟨φ, hφ⟩ := exists_rotate_eq_of_radiusSquared_eq haxisRadius
  have hpoint : ((r + h) / r) • x = rotate φ (r + h, 0) := by
    rw [← hφ, ← rotate_smul]
    ext <;> simp [hr]
  have hincrement : (h / r) • x = rotate φ (h, 0) := by
    rw [← hφ, ← rotate_smul]
    ext <;> simp [hr]
  have haxis := positiveCaustic_axis_fixedAtlas_quadratic_remainder n h hh
  change ‖midpointInterpolation Real.pi (((r + h) / r) • x) -
      midpointInterpolation Real.pi x - causticLinearization Real.pi x ((h / r) • x)‖ ≤
    (200 * r ^ 3) * |h| ^ 2
  rw [hpoint, hincrement, ← hφ]
  have hsum : ((r + h, 0) : ℝ × ℝ) = (r, 0) + (h, 0) := by
    ext <;> simp
  rw [hsum, midpoint_remainder_rotate]
  calc
    ‖rotate φ
        (midpointInterpolation Real.pi ((r, 0) + (h, 0)) -
          midpointInterpolation Real.pi (r, 0) -
          causticLinearization Real.pi (r, 0) (h, 0))‖ ≤
        2 * ‖midpointInterpolation Real.pi ((r, 0) + (h, 0)) -
          midpointInterpolation Real.pi (r, 0) -
          causticLinearization Real.pi (r, 0) (h, 0)‖ :=
      norm_rotate_le_two_mul_norm φ _
    _ ≤ 2 * ((100 * r ^ 3) * |h| ^ 2) := by
      gcongr
      simpa [r] using haxis
    _ = (200 * r ^ 3) * |h| ^ 2 := by ring

/-- The explicit, globally specified remainder field supplied by the radial
fixed atlas.  It is deliberately polynomial, so that its summability must be
proved against the physical Gaussian tail rather than assumed. -/
def positiveCausticFixedAtlasRemainderConstant (n : ℕ) : ℝ :=
  200 * positiveCausticRadius Real.pi n ^ 3

theorem positiveCausticFixedAtlasRemainderConstant_nonneg (n : ℕ) :
    0 ≤ positiveCausticFixedAtlasRemainderConstant n := by
  unfold positiveCausticFixedAtlasRemainderConstant
  exact mul_nonneg (by norm_num)
    (pow_nonneg (positiveCausticRadius_pos Real.pi_pos n).le _)

/-- The polynomial remainder contribution, including the true radial circle
length factor and the Gaussian source tail.  This is a deliberately stronger
tail than the local normal-form bound alone: the factor `r_n` pays for the
one-dimensional tangential circle measure. -/
def positiveCausticFixedAtlasSourceRemainderComplexity (q n : ℕ) : ℝ :=
  positiveCausticRadius Real.pi n *
    positiveCausticFixedAtlasRemainderConstant n ^ q *
      Real.exp (-(positiveCausticRadiusSq Real.pi n) / 2)

/-- The explicit remainder field has a summable Gaussian source-tail cost at
every polynomial exponent.  The proof compares it to the already geometric
inverse-radius tail with exponent `3q+1`; this is valid because the latter
radius is exactly `1/(8r_n)`, not a freely chosen envelope. -/
theorem summable_positiveCausticFixedAtlasSourceRemainderComplexity (q : ℕ) :
    Summable (positiveCausticFixedAtlasSourceRemainderComplexity q) := by
  have hbase := summable_positiveCausticFixedAtlasRadiusComplexity (3 * q + 1)
  have hscaled : Summable (fun n : ℕ ↦ (200 : ℝ) ^ q *
      positiveCausticFixedAtlasRadiusComplexity (3 * q + 1) n) :=
    hbase.mul_left ((200 : ℝ) ^ q)
  apply hscaled.of_nonneg_of_le
  · intro n
    unfold positiveCausticFixedAtlasSourceRemainderComplexity
      positiveCausticFixedAtlasRemainderConstant
    have hr : 0 ≤ positiveCausticRadius Real.pi n :=
      (positiveCausticRadius_pos Real.pi_pos n).le
    have hconstant : 0 ≤ 200 * positiveCausticRadius Real.pi n ^ 3 :=
      mul_nonneg (by norm_num) (pow_nonneg hr _)
    exact mul_nonneg
      (mul_nonneg (positiveCausticRadius_pos Real.pi_pos n).le
        (pow_nonneg hconstant _))
      (Real.exp_nonneg _)
  · intro n
    let r := positiveCausticRadius Real.pi n
    let R := positiveCausticRadiusSq Real.pi n
    have hr : 0 ≤ r := (positiveCausticRadius_pos Real.pi_pos n).le
    have hr8 : r ≤ 8 * r := by nlinarith
    have hpow : r ^ (3 * q + 1) ≤ (8 * r) ^ (3 * q + 1) :=
      pow_le_pow_left₀ hr hr8 _
    have hpoly :
        r * (200 * r ^ 3) ^ q ≤ (200 : ℝ) ^ q * (8 * r) ^ (3 * q + 1) := by
      have hrearrange : r * (200 : ℝ) ^ q * r ^ (3 * q) =
          (200 : ℝ) ^ q * r ^ (3 * q + 1) := by ring
      calc
        r * (200 * r ^ 3) ^ q = r * (200 : ℝ) ^ q * r ^ (3 * q) := by
          rw [mul_pow, ← pow_mul]
          ring
        _ = (200 : ℝ) ^ q * r ^ (3 * q + 1) := hrearrange
        _ ≤ (200 : ℝ) ^ q * (8 * r) ^ (3 * q + 1) :=
          mul_le_mul_of_nonneg_left hpow (pow_nonneg (by norm_num) _)
    have hgauss : 0 ≤ Real.exp (-R / 2) := Real.exp_nonneg _
    unfold positiveCausticFixedAtlasSourceRemainderComplexity
      positiveCausticFixedAtlasRemainderConstant
      positiveCausticFixedAtlasRadiusComplexity
    rw [positiveCausticFixedAtlasNormalRadius_inv]
    change r * (200 * r ^ 3) ^ q * Real.exp (-R / 2) ≤
      (200 : ℝ) ^ q * ((8 * r) ^ (3 * q + 1) * Real.exp (-R / 2))
    nlinarith [mul_le_mul_of_nonneg_right hpoly hgauss]

/-- The P1 Gram factor alone is not enough in codimension at least two: one
also needs the smallest normal scale.  For the radial codimension-one witness
that scale is explicit and uniformly above one, so every inverse-power cost
is paid by the same physical Gaussian circle tail. -/
def positiveCausticFixedAtlasNormalScaleComplexity (q n : ℕ) : ℝ :=
  positiveCausticRadius Real.pi n *
    (positiveCausticNormalScale Real.pi n)⁻¹ ^ q *
      Real.exp (-(positiveCausticRadiusSq Real.pi n) / 2)

theorem one_le_positiveCausticNormalScale (n : ℕ) :
    1 ≤ positiveCausticNormalScale Real.pi n := by
  unfold positiveCausticNormalScale
  have hr : 2 ≤ positiveCausticRadius Real.pi n :=
    positiveCausticRadius_ge_two Real.pi_pos n
  have hrsq : 4 ≤ positiveCausticRadius Real.pi n ^ 2 := by nlinarith
  nlinarith [Real.pi_gt_three]

/-- The radial witness verifies the new inverse-smallest-singular-value cost
required by the repaired P1 complexity condition. -/
theorem summable_positiveCausticFixedAtlasNormalScaleComplexity (q : ℕ) :
    Summable (positiveCausticFixedAtlasNormalScaleComplexity q) := by
  have hbase : Summable (fun n : ℕ ↦ positiveCausticRadius Real.pi n *
      Real.exp (-(positiveCausticRadiusSq Real.pi n) / 2)) := by
    apply (summable_positiveCausticFixedAtlasSourceRemainderComplexity 0).congr
    intro n
    simp [positiveCausticFixedAtlasSourceRemainderComplexity,
      positiveCausticFixedAtlasRemainderConstant]
  apply hbase.of_nonneg_of_le
  · intro n
    unfold positiveCausticFixedAtlasNormalScaleComplexity
    exact mul_nonneg
      (mul_nonneg (positiveCausticRadius_pos Real.pi_pos n).le
        (pow_nonneg (inv_nonneg.mpr
          (positiveCausticNormalScale_pos Real.pi_pos n).le) _))
      (Real.exp_nonneg _)
  · intro n
    have hscale_pos : 0 < positiveCausticNormalScale Real.pi n :=
      positiveCausticNormalScale_pos Real.pi_pos n
    have hinv_nonneg : 0 ≤ (positiveCausticNormalScale Real.pi n)⁻¹ :=
      inv_nonneg.mpr hscale_pos.le
    have hinv_le_one : (positiveCausticNormalScale Real.pi n)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_positiveCausticNormalScale n)
    have hpow : (positiveCausticNormalScale Real.pi n)⁻¹ ^ q ≤ 1 :=
      pow_le_one₀ hinv_nonneg hinv_le_one
    have hr : 0 ≤ positiveCausticRadius Real.pi n :=
      (positiveCausticRadius_pos Real.pi_pos n).le
    have hgauss : 0 ≤ Real.exp (-(positiveCausticRadiusSq Real.pi n) / 2) :=
      Real.exp_nonneg _
    unfold positiveCausticFixedAtlasNormalScaleComplexity
    calc
      positiveCausticRadius Real.pi n *
          (positiveCausticNormalScale Real.pi n)⁻¹ ^ q *
            Real.exp (-(positiveCausticRadiusSq Real.pi n) / 2) ≤
          positiveCausticRadius Real.pi n * 1 *
            Real.exp (-(positiveCausticRadiusSq Real.pi n) / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hr) hgauss
      _ = positiveCausticRadius Real.pi n *
          Real.exp (-(positiveCausticRadiusSq Real.pi n) / 2) := by ring

/-- The actual cost of the nonlinear normal window.  Separate inverse-scale
and remainder costs are not sufficient in higher codimension: the quadratic
remainder enters through their ratio. -/
def positiveCausticFixedAtlasCoupledNormalWindowComplexity (q n : ℕ) : ℝ :=
  positiveCausticRadius Real.pi n *
    ((positiveCausticFixedAtlasRemainderConstant n + 1) /
      positiveCausticNormalScale Real.pi n) ^ q *
      Real.exp (-(positiveCausticRadiusSq Real.pi n) / 2)

/-- On the radial witness, the exact quadratic-remainder-to-linear-scale
ratio grows at most linearly in the physical radius. This is the missing
coupled estimate behind the repaired P1 effective-radius condition. -/
theorem positiveCausticFixedAtlas_remainderRatio_le_linear (n : ℕ) :
    (positiveCausticFixedAtlasRemainderConstant n + 1) /
        positiveCausticNormalScale Real.pi n ≤
      300 * positiveCausticRadius Real.pi n := by
  let r := positiveCausticRadius Real.pi n
  have hr : 2 ≤ r := by simpa [r] using positiveCausticRadius_ge_two Real.pi_pos n
  have hr1 : 1 ≤ r := by linarith
  have hr3 : 1 ≤ r ^ 3 := one_le_pow₀ hr1
  have hscale_pos : 0 < positiveCausticNormalScale Real.pi n :=
    positiveCausticNormalScale_pos Real.pi_pos n
  apply (div_le_iff₀ hscale_pos).2
  have hleft : 200 * r ^ 3 + 1 ≤ 201 * r ^ 3 := by nlinarith
  have hmid : 201 * r ^ 3 ≤ 225 * r ^ 3 := by
    exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (by linarith) _)
  have hright : 225 * r ^ 3 ≤ 75 * Real.pi * r ^ 3 := by
    exact mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_gt_three])
      (pow_nonneg (by linarith) _)
  change 200 * r ^ 3 + 1 ≤ (300 * r) * (Real.pi * r ^ 2 / 4)
  calc
    200 * r ^ 3 + 1 ≤ 201 * r ^ 3 := hleft
    _ ≤ 225 * r ^ 3 := hmid
    _ ≤ 75 * Real.pi * r ^ 3 := hright
    _ = (300 * r) * (Real.pi * r ^ 2 / 4) := by ring

/-- The repaired coupled normal-window complexity is summable on the actual
noncompact radial fibre. No product bound is postulated: the proof derives it
from the exact `r_n^3` remainder and `r_n^2` normal scale. -/
theorem summable_positiveCausticFixedAtlasCoupledNormalWindowComplexity (q : ℕ) :
    Summable (positiveCausticFixedAtlasCoupledNormalWindowComplexity q) := by
  have hbase := summable_positiveCausticFixedAtlasRadiusComplexity (q + 1)
  have hscaled : Summable (fun n : ℕ ↦ (300 : ℝ) ^ q *
      positiveCausticFixedAtlasRadiusComplexity (q + 1) n) :=
    hbase.mul_left ((300 : ℝ) ^ q)
  apply hscaled.of_nonneg_of_le
  · intro n
    unfold positiveCausticFixedAtlasCoupledNormalWindowComplexity
    have hratio_nonneg : 0 ≤
        (positiveCausticFixedAtlasRemainderConstant n + 1) /
          positiveCausticNormalScale Real.pi n := by
      apply div_nonneg
      · linarith [positiveCausticFixedAtlasRemainderConstant_nonneg n]
      · exact (positiveCausticNormalScale_pos Real.pi_pos n).le
    exact mul_nonneg
      (mul_nonneg (positiveCausticRadius_pos Real.pi_pos n).le
        (pow_nonneg hratio_nonneg _))
      (Real.exp_nonneg _)
  · intro n
    let r := positiveCausticRadius Real.pi n
    let R := positiveCausticRadiusSq Real.pi n
    let ratio : ℝ := (positiveCausticFixedAtlasRemainderConstant n + 1) /
      positiveCausticNormalScale Real.pi n
    have hr : 0 ≤ r := (positiveCausticRadius_pos Real.pi_pos n).le
    have hratio_nonneg : 0 ≤ ratio := by
      dsimp [ratio]
      apply div_nonneg
      · linarith [positiveCausticFixedAtlasRemainderConstant_nonneg n]
      · exact (positiveCausticNormalScale_pos Real.pi_pos n).le
    have hratio : ratio ≤ 300 * r := by
      dsimp [ratio, r]
      exact positiveCausticFixedAtlas_remainderRatio_le_linear n
    have hpow : ratio ^ q ≤ (300 * r) ^ q :=
      pow_le_pow_left₀ hratio_nonneg hratio _
    have hpoly : r * ratio ^ q ≤ (300 : ℝ) ^ q * (8 * r) ^ (q + 1) := by
      have hr8 : r ≤ 8 * r := by nlinarith
      have hradpow : r ^ (q + 1) ≤ (8 * r) ^ (q + 1) :=
        pow_le_pow_left₀ hr hr8 _
      calc
        r * ratio ^ q ≤ r * (300 * r) ^ q :=
          mul_le_mul_of_nonneg_left hpow hr
        _ = (300 : ℝ) ^ q * r ^ (q + 1) := by
          rw [mul_pow]
          ring
        _ ≤ (300 : ℝ) ^ q * (8 * r) ^ (q + 1) :=
          mul_le_mul_of_nonneg_left hradpow (pow_nonneg (by norm_num) _)
    have hgauss : 0 ≤ Real.exp (-R / 2) := Real.exp_nonneg _
    unfold positiveCausticFixedAtlasCoupledNormalWindowComplexity
      positiveCausticFixedAtlasRadiusComplexity
    rw [positiveCausticFixedAtlasNormalRadius_inv]
    change r * ratio ^ q * Real.exp (-R / 2) ≤
      (300 : ℝ) ^ q * ((8 * r) ^ (q + 1) * Real.exp (-R / 2))
    nlinarith [mul_le_mul_of_nonneg_right hpoly hgauss]

/-- The anisotropically rescaled Taylor remainder contains one further
smallest-scale factor.  For this actual radial geometry it is uniformly
bounded: the cubic remainder and quadratic normal scale give `O(1/r_n)`.
This is distinct from the physical-window ratio above and is recorded so a
future noncompact DCT argument cannot silently drop it. -/
def positiveCausticFixedAtlasRescaledRemainderComplexity (q n : ℕ) : ℝ :=
  positiveCausticRadius Real.pi n *
    ((positiveCausticFixedAtlasRemainderConstant n + 1) /
      (positiveCausticNormalScale Real.pi n) ^ 2) ^ q *
      Real.exp (-(positiveCausticRadiusSq Real.pi n) / 2)

theorem positiveCausticFixedAtlas_rescaledRemainderRatio_le_constant (n : ℕ) :
    (positiveCausticFixedAtlasRemainderConstant n + 1) /
        (positiveCausticNormalScale Real.pi n) ^ 2 ≤ 200 := by
  let r := positiveCausticRadius Real.pi n
  have hr : 2 ≤ r := by simpa [r] using positiveCausticRadius_ge_two Real.pi_pos n
  have hr0 : 0 ≤ r := by linarith
  have hr3 : 1 ≤ r ^ 3 := one_le_pow₀ (by linarith : 1 ≤ r)
  have hscale_pos : 0 < positiveCausticNormalScale Real.pi n :=
    positiveCausticNormalScale_pos Real.pi_pos n
  apply (div_le_iff₀ (sq_pos_of_pos hscale_pos)).2
  have hleft : 200 * r ^ 3 + 1 ≤ 201 * r ^ 3 := by nlinarith
  have hpi_sq : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hr4 : 2 * r ^ 3 ≤ r ^ 4 := by
    have hrpow : 0 ≤ r ^ 3 := pow_nonneg hr0 _
    nlinarith [mul_nonneg hrpow (sub_nonneg.mpr hr)]
  change 200 * r ^ 3 + 1 ≤ 200 * (Real.pi * r ^ 2 / 4) ^ 2
  calc
    200 * r ^ 3 + 1 ≤ 201 * r ^ 3 := hleft
    _ ≤ 225 * r ^ 3 := by gcongr; norm_num
    _ ≤ (25 / 2 : ℝ) * Real.pi ^ 2 * r ^ 4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hpi_sq.le) (pow_nonneg hr0 3)]
    _ = 200 * (Real.pi * r ^ 2 / 4) ^ 2 := by ring

theorem summable_positiveCausticFixedAtlasRescaledRemainderComplexity (q : ℕ) :
    Summable (positiveCausticFixedAtlasRescaledRemainderComplexity q) := by
  have hbase := summable_positiveCausticFixedAtlasSourceRemainderComplexity 0
  have hscaled : Summable (fun n : ℕ ↦ (200 : ℝ) ^ q *
      positiveCausticFixedAtlasSourceRemainderComplexity 0 n) :=
    hbase.mul_left ((200 : ℝ) ^ q)
  apply hscaled.of_nonneg_of_le
  · intro n
    unfold positiveCausticFixedAtlasRescaledRemainderComplexity
    have hratio_nonneg : 0 ≤
        (positiveCausticFixedAtlasRemainderConstant n + 1) /
          (positiveCausticNormalScale Real.pi n) ^ 2 := by
      apply div_nonneg
      · linarith [positiveCausticFixedAtlasRemainderConstant_nonneg n]
      · positivity
    exact mul_nonneg
      (mul_nonneg (positiveCausticRadius_pos Real.pi_pos n).le
        (pow_nonneg hratio_nonneg _))
      (Real.exp_nonneg _)
  · intro n
    let r := positiveCausticRadius Real.pi n
    let R := positiveCausticRadiusSq Real.pi n
    let ratio : ℝ := (positiveCausticFixedAtlasRemainderConstant n + 1) /
      (positiveCausticNormalScale Real.pi n) ^ 2
    have hr : 0 ≤ r := (positiveCausticRadius_pos Real.pi_pos n).le
    have hratio_nonneg : 0 ≤ ratio := by
      dsimp [ratio]
      apply div_nonneg
      · linarith [positiveCausticFixedAtlasRemainderConstant_nonneg n]
      · positivity
    have hratio : ratio ≤ 200 := by
      dsimp [ratio]
      exact positiveCausticFixedAtlas_rescaledRemainderRatio_le_constant n
    have hpow : ratio ^ q ≤ (200 : ℝ) ^ q :=
      pow_le_pow_left₀ hratio_nonneg hratio _
    have hgauss : 0 ≤ Real.exp (-R / 2) := Real.exp_nonneg _
    unfold positiveCausticFixedAtlasRescaledRemainderComplexity
      positiveCausticFixedAtlasSourceRemainderComplexity
    simp only [pow_zero, mul_one]
    change r * ratio ^ q * Real.exp (-R / 2) ≤
      (200 : ℝ) ^ q * (r * Real.exp (-R / 2))
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hr) hgauss]

/-- A literal radial analogue of the displayed P1 complexity tail, with
overlap multiplicity one, the fixed radius cost, and the explicit remainder
cost.  It is a *derived dominating tail*, not yet the general nonlinear
chart-envelope theorem. -/
def positiveCausticFixedAtlasDisplayedComplexity (q n : ℕ) : ℝ :=
  positiveCausticRadius Real.pi n *
    Real.exp (-(positiveCausticRadiusSq Real.pi n) / 2) *
      (1 + (positiveCausticFixedAtlasNormalRadius n)⁻¹ ^ q +
        ((positiveCausticFixedAtlasRemainderConstant n + 1) /
          positiveCausticNormalScale Real.pi n) ^ q)

/-- All four literal fixed-atlas complexity contributions of the radial
witness are summable.  This closes the `L_n` tail calculation for this
specific geometry; it does not turn the radial calculation into the still
open arbitrary nonproper-fibre theorem. -/
theorem summable_positiveCausticFixedAtlasDisplayedComplexity (q : ℕ) :
    Summable (positiveCausticFixedAtlasDisplayedComplexity q) := by
  let base : ℕ → ℝ := fun n ↦ positiveCausticRadius Real.pi n *
    Real.exp (-(positiveCausticRadiusSq Real.pi n) / 2)
  let radiusCost : ℕ → ℝ := fun n ↦ positiveCausticRadius Real.pi n *
    (positiveCausticFixedAtlasNormalRadius n)⁻¹ ^ q *
      Real.exp (-(positiveCausticRadiusSq Real.pi n) / 2)
  let normalWindowCost : ℕ → ℝ :=
    positiveCausticFixedAtlasCoupledNormalWindowComplexity q
  have hbase : Summable base := by
    apply (summable_positiveCausticFixedAtlasSourceRemainderComplexity 0).congr
    intro n
    simp [base, positiveCausticFixedAtlasSourceRemainderComplexity,
      positiveCausticFixedAtlasRemainderConstant]
  have hradius : Summable radiusCost := by
    have hradiusBase := summable_positiveCausticFixedAtlasRadiusComplexity (q + 1)
    have hscaled := hradiusBase.mul_left (1 / 8 : ℝ)
    apply hscaled.congr
    intro n
    let r := positiveCausticRadius Real.pi n
    let R := positiveCausticRadiusSq Real.pi n
    dsimp [positiveCausticFixedAtlasRadiusComplexity, radiusCost]
    rw [positiveCausticFixedAtlasNormalRadius_inv]
    change (1 / 8 : ℝ) * ((8 * r) ^ (q + 1) * Real.exp (-R / 2)) =
      r * (8 * r) ^ q * Real.exp (-R / 2)
    ring
  have hnormalWindow : Summable normalWindowCost := by
    simpa [normalWindowCost] using
      summable_positiveCausticFixedAtlasCoupledNormalWindowComplexity q
  have hsum : Summable (fun n ↦ base n + radiusCost n + normalWindowCost n) :=
    (hbase.add hradius).add hnormalWindow
  apply hsum.congr
  intro n
  simp only [base, radiusCost, normalWindowCost,
    positiveCausticFixedAtlasDisplayedComplexity,
    positiveCausticFixedAtlasCoupledNormalWindowComplexity]
  ring

/-- The strengthened radial analogue of the displayed P1 complexity.  Unlike
`positiveCausticFixedAtlasDisplayedComplexity`, this keeps the extra
`a⁻²`-weighted remainder cost forced by the anisotropic normal rescaling used
in the noncompact DCT argument.  It is still a radial witness calculation:
the missing generic step is to derive the actual chart/prior distortion and
this whole integrand from a nonlinear countable clean atlas. -/
def positiveCausticFixedAtlasFullDisplayedComplexity (q n : ℕ) : ℝ :=
  positiveCausticFixedAtlasDisplayedComplexity q n +
    positiveCausticFixedAtlasRescaledRemainderComplexity q n

/-- The radial fixed atlas meets every radius and both physical/rescaled
remainder summability cost in the strengthened P1 display.  This is a
derived Gaussian-geometric tail, not a new assumed envelope. -/
theorem summable_positiveCausticFixedAtlasFullDisplayedComplexity (q : ℕ) :
    Summable (positiveCausticFixedAtlasFullDisplayedComplexity q) := by
  exact (summable_positiveCausticFixedAtlasDisplayedComplexity q).add
    (summable_positiveCausticFixedAtlasRescaledRemainderComplexity q)

end

end VPSP.P1RadialFixedAtlasQuantitativeRemainder

#print axioms VPSP.P1RadialFixedAtlasQuantitativeRemainder.positiveCaustic_axis_fixedAtlas_quadratic_remainder
#print axioms VPSP.P1RadialFixedAtlasQuantitativeRemainder.positiveCaustic_fixedAtlas_quadratic_remainder
#print axioms VPSP.P1RadialFixedAtlasQuantitativeRemainder.summable_positiveCausticFixedAtlasSourceRemainderComplexity
#print axioms VPSP.P1RadialFixedAtlasQuantitativeRemainder.one_le_positiveCausticNormalScale
#print axioms VPSP.P1RadialFixedAtlasQuantitativeRemainder.summable_positiveCausticFixedAtlasNormalScaleComplexity
#print axioms VPSP.P1RadialFixedAtlasQuantitativeRemainder.positiveCausticFixedAtlas_remainderRatio_le_linear
#print axioms VPSP.P1RadialFixedAtlasQuantitativeRemainder.summable_positiveCausticFixedAtlasCoupledNormalWindowComplexity
#print axioms VPSP.P1RadialFixedAtlasQuantitativeRemainder.positiveCausticFixedAtlas_rescaledRemainderRatio_le_constant
#print axioms VPSP.P1RadialFixedAtlasQuantitativeRemainder.summable_positiveCausticFixedAtlasRescaledRemainderComplexity
#print axioms VPSP.P1RadialFixedAtlasQuantitativeRemainder.summable_positiveCausticFixedAtlasDisplayedComplexity
#print axioms VPSP.P1RadialFixedAtlasQuantitativeRemainder.summable_positiveCausticFixedAtlasFullDisplayedComplexity
