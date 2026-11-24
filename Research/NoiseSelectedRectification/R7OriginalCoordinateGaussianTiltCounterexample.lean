import Research.NoiseSelectedRectification.R7AffineTiltedTranslationCOV
import Research.NoiseSelectedRectification.R7DiagonalGaussianIntegral

/-!
# Explicit original-coordinate Gaussian-tilt calculation

The original-coordinate standard Gaussian tilt is not invariant under a
non-orthogonal normal-coordinate scaling.  This file computes the one-
dimensional mass exactly, giving a verified obstruction to replacing weighted
masses by bare inverse determinants.
-/

namespace VPSP.R7OriginalCoordinateGaussianTiltCounterexample

open MeasureTheory
open VPSP.R7DiagonalGaussianIntegral

noncomputable section

/-- The literal unnormalised `N(0,1)` density used as an original-coordinate
prior tilt. -/
def originalCoordinateGaussianTilt (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2) / 2)

/-- Its mass against a centred scalar normal Gaussian of precision `s`. -/
def originalCoordinateGaussianTiltedMass (a s : ℝ) : ℝ :=
  ∫ x : ℝ, originalCoordinateGaussianTilt x *
    Real.exp (-(s * (a * x) ^ 2) / 2)

/-- Combining the original-coordinate Gaussian prior with a scalar normal
Gaussian adds their quadratic precisions. -/
theorem originalCoordinateGaussianTiltedMass_eq_scalarGaussian
    (a s : ℝ) :
    originalCoordinateGaussianTiltedMass a s =
      ∫ x : ℝ, Real.exp (-((1 + s * a ^ 2) * x ^ 2) / 2) := by
  unfold originalCoordinateGaussianTiltedMass originalCoordinateGaussianTilt
  apply integral_congr_ae
  filter_upwards [] with x
  rw [← Real.exp_add]
  congr 1
  ring

/-- Exact mass of the original-coordinate Gaussian tilt.  The displayed
`√(1+s a²)` dependence is the extra factor absent from a bare determinant
law. -/
theorem originalCoordinateGaussianTiltedMass_eq
    (a s : ℝ) (hs : 0 < s) :
    originalCoordinateGaussianTiltedMass a s =
      (2 * Real.pi) ^ ((1 : ℝ) / 2) / Real.sqrt (1 + s * a ^ 2) := by
  rw [originalCoordinateGaussianTiltedMass_eq_scalarGaussian]
  let b : ℝ := Real.sqrt (1 + s * a ^ 2)
  have hpos : 0 < 1 + s * a ^ 2 := by positivity
  have hb : b ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  have hcoeff : 1 + s * a ^ 2 = b ^ 2 := by
    dsimp [b]
    exact (Real.sq_sqrt hpos.le).symm
  calc
    (∫ x : ℝ, Real.exp (-((1 + s * a ^ 2) * x ^ 2) / 2)) =
        ∫ x : ℝ, Real.exp (-(b ^ 2 * x ^ 2) / 2) := by rw [hcoeff]
    _ = (2 * Real.pi) ^ ((1 : ℝ) / 2) / |b| :=
      integral_scalarDiagonalGaussian hb
    _ = (2 * Real.pi) ^ ((1 : ℝ) / 2) / Real.sqrt (1 + s * a ^ 2) := by
      dsimp [b]
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]

/-- At unit precision, scales `1` and `2` give a strict failure of the
common-factor identity required by the inverse-determinant branch law:
`M(1) < 2 M(2)`.  The factor `2` is exactly the determinant ratio
`|2| / |1|`. -/
theorem originalCoordinateGaussianTiltedMass_one_lt_two_mul_two :
    originalCoordinateGaussianTiltedMass 1 1 <
      2 * originalCoordinateGaussianTiltedMass 2 1 := by
  rw [originalCoordinateGaussianTiltedMass_eq 1 1 (by norm_num),
    originalCoordinateGaussianTiltedMass_eq 2 1 (by norm_num)]
  norm_num
  have hpi : 0 < (2 * Real.pi) ^ ((1 : ℝ) / 2) := by positivity
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hratio : (Real.sqrt 5) < 2 * Real.sqrt 2 := by nlinarith
  rw [div_lt_iff₀ h2]
  rw [show 2 * ((2 * Real.pi) ^ ((1 : ℝ) / 2) / Real.sqrt 5) * Real.sqrt 2 =
    (2 * (2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt 2) / Real.sqrt 5 by field_simp]
  rw [lt_div_iff₀ h5]
  nlinarith

end
end VPSP.R7OriginalCoordinateGaussianTiltCounterexample

#print axioms VPSP.R7OriginalCoordinateGaussianTiltCounterexample.originalCoordinateGaussianTiltedMass_eq
#print axioms VPSP.R7OriginalCoordinateGaussianTiltCounterexample.originalCoordinateGaussianTiltedMass_one_lt_two_mul_two
