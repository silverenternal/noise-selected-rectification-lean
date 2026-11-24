import Research.NoiseSelectedRectification.GaussianRadialTwistDifferential
import Research.NoiseSelectedRectification.GaussianMomentClosure
import Research.NoiseSelectedRectification.HermiteHodgeSpectrum

/-!
# Algebraic gate for nonlinear radial-twist dissipation

This file certifies the finite-dimensional arithmetic and the abstract
remainder gate used in `RADIAL_TWIST_DISSIPATION.md`.  It does not identify the
candidate OU generator with the derivative of the true rectification endpoint.
-/

namespace VPSP.RadialTwistDissipation

open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.GaussianMomentClosure
open VPSP.HermiteHodgeSpectrum

noncomputable section

/-- Euclidean transport energy of the pure third-chaos twist tangent.  This is
not the square of Mathlib's product-max `Lp` norm on `ℝ × ℝ`; see
`PlanarEnergyNormBridge.lean`. -/
def twistTangentEuclideanEnergy : ℝ := 16

/-- The moment calculation
`E[S(S-4)²] = E[S³]-8E[S²]+16E[S] = 16` for `S ~ χ²₂`. -/
theorem twistTangent_radialMoment_arithmetic :
    (48 : ℝ) - 8 * 8 + 16 * 2 = twistTangentEuclideanEnergy := by
  norm_num [twistTangentEuclideanEnergy]

/-- The fourth-order radial moment controlling the map Taylor remainder:
`E[S(S-4)⁴]=768`. -/
theorem twistMapRemainder_radialMoment_arithmetic :
    (3840 : ℝ) - 16 * 384 + 96 * 48 - 256 * 8 + 256 * 2 = 768 := by
  norm_num

/-- The symbolic norm constant is now identified with the actual integral
under the normalized planar Gaussian law; it is no longer a handwritten
moment input. -/
theorem twistTangentEuclideanEnergy_eq_actualGaussianIntegral :
    twistTangentEuclideanEnergy =
      ∫ z : ℝ × ℝ, radiusSquared z * (radiusSquared z - 4) ^ 2
        ∂standardGaussianMeasure := by
  rw [twistTangent_radialMoment_integral]
  rfl

/-- Likewise, the fourth-order remainder constant is the value of the actual
Gaussian integral used by the nonlinear Taylor budget. -/
theorem twistMapRemainder_actualGaussianIntegral :
    ∫ z : ℝ × ℝ, radiusSquared z * (radiusSquared z - 4) ^ 4
      ∂standardGaussianMeasure = 768 :=
  twistMapRemainder_radialMoment_integral

/-- The candidate third-chaos damping rate is `2/3`; this is an exact scalar
integral, not an assertion about the nonlinear endpoint map. -/
theorem thirdChaos_candidateRate : spectralRate 3 = (2 : ℝ) / 3 := by
  exact spectralRate_three

/-- Candidate leading derivative of the transport energy. -/
def leadingEnergyDissipation (κ : ℝ) : ℝ := -(64 / 3) * κ ^ 2

/-- The displayed coefficient is exactly the quadratic energy pairing of the
candidate third-chaos rate with the certified tangent norm.  This is still a
candidate-generator calculation; the theorem does not identify the true
rectification derivative. -/
theorem leadingEnergyDissipation_eq_rate_times_euclideanEnergy (κ : ℝ) :
    leadingEnergyDissipation κ =
      -2 * spectralRate 3 * κ ^ 2 * twistTangentEuclideanEnergy := by
  rw [thirdChaos_candidateRate]
  norm_num [leadingEnergyDissipation, twistTangentEuclideanEnergy]
  ring

/-- Integral form of the same candidate coefficient, now using the actual
planar Gaussian moment rather than a symbolic norm constant. -/
theorem leadingEnergyDissipation_eq_actualGaussianPairing (κ : ℝ) :
    leadingEnergyDissipation κ =
      -2 * spectralRate 3 * κ ^ 2 *
        (∫ z : ℝ × ℝ, radiusSquared z * (radiusSquared z - 4) ^ 2
          ∂standardGaussianMeasure) := by
  rw [← twistTangentEuclideanEnergy_eq_actualGaussianIntegral]
  exact leadingEnergyDissipation_eq_rate_times_euclideanEnergy κ

theorem leadingEnergyDissipation_strict {κ : ℝ} (hκ : κ ≠ 0) :
    leadingEnergyDissipation κ < 0 := by
  have hsq : 0 < κ ^ 2 := sq_pos_of_ne_zero hκ
  unfold leadingEnergyDissipation
  nlinarith

/-- A cubic uniform remainder is sufficient to turn the negative second
variation into strict nonlinear dissipation.  `D` may denote either the
candidate derivative or the true derivative once its own bridge remainder has
been included in `C`. -/
theorem strict_dissipation_of_cubic_remainder {κ C D : ℝ}
    (hκ : κ ≠ 0)
    (hremainder : |D - leadingEnergyDissipation κ| ≤ C * |κ| ^ 3)
    (hbudget : C * |κ| < 64 / 3) :
    D < 0 := by
  have habs : 0 < |κ| := abs_pos.mpr hκ
  have hsquare : 0 < κ ^ 2 := sq_pos_of_ne_zero hκ
  have habsSquare : |κ| ^ 2 = κ ^ 2 := sq_abs κ
  have hupper : D ≤ leadingEnergyDissipation κ + C * |κ| ^ 3 := by
    have hright := (abs_le.mp hremainder).2
    nlinarith
  have hcubic : C * |κ| ^ 3 < (64 / 3) * κ ^ 2 := by
    calc
      C * |κ| ^ 3 = (C * |κ|) * |κ| ^ 2 := by ring
      _ < (64 / 3) * |κ| ^ 2 := by
        exact mul_lt_mul_of_pos_right hbudget (sq_pos_of_pos habs)
      _ = (64 / 3) * κ ^ 2 := by rw [habsSquare]
  unfold leadingEnergyDissipation at hupper
  nlinarith

/-- At positive twist strength, the first radial caustic occurs where the
angular profile reaches `π`. -/
theorem positive_twist_caustic_angle {κ : ℝ} (hκ : 0 < κ) :
    affineProfile κ (4 + Real.pi / κ) = Real.pi := by
  have hκne : κ ≠ 0 := ne_of_gt hκ
  unfold affineProfile
  field_simp [hκne]
  ring

/-- The negative-strength branch reaches angle `-π` at the corresponding
positive squared radius. -/
theorem negative_twist_caustic_angle {κ : ℝ} (hκ : κ < 0) :
    affineProfile κ (4 - Real.pi / κ) = -Real.pi := by
  have hκne : κ ≠ 0 := ne_of_lt hκ
  unfold affineProfile
  field_simp [hκne]
  ring

theorem positive_twist_caustic_radiusSq_positive {κ : ℝ} (hκ : 0 < κ) :
    0 < 4 + Real.pi / κ := by
  positivity

theorem negative_twist_caustic_radiusSq_positive {κ : ℝ} (hκ : κ < 0) :
    0 < 4 - Real.pi / κ := by
  have hκne : κ ≠ 0 := ne_of_lt hκ
  have hratio : Real.pi / κ < 0 := div_neg_of_pos_of_neg Real.pi_pos hκ
  nlinarith

/-- Midpoint of the straight interpolation between the identity and the
nonlinear twist. -/
def midpointInterpolation (κ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  ((x.1 + (affineRadialTwist κ x).1) / 2,
    (x.2 + (affineRadialTwist κ x).2) / 2)

/-- Every point on the first positive caustic circle is collapsed by the
midpoint interpolation. -/
theorem positive_twist_midpoint_collapses_circle {κ : ℝ} (hκ : 0 < κ)
    (x : ℝ × ℝ) (hx : radiusSquared x = 4 + Real.pi / κ) :
    midpointInterpolation κ x = (0, 0) := by
  have hangle := positive_twist_caustic_angle hκ
  unfold midpointInterpolation affineRadialTwist radialTwist rotate
  rw [hx, hangle]
  simp

/-- Every point on the first negative caustic circle is likewise collapsed. -/
theorem negative_twist_midpoint_collapses_circle {κ : ℝ} (hκ : κ < 0)
    (x : ℝ × ℝ) (hx : radiusSquared x = 4 - Real.pi / κ) :
    midpointInterpolation κ x = (0, 0) := by
  have hangle := negative_twist_caustic_angle hκ
  unfold midpointInterpolation affineRadialTwist radialTwist rotate
  rw [hx, hangle]
  simp

/-! The next four points make noninjectivity explicit; no choice principle is
needed to select witnesses on either caustic circle. -/

def positiveCausticPointX (κ : ℝ) : ℝ × ℝ :=
  (Real.sqrt (4 + Real.pi / κ), 0)

def positiveCausticPointY (κ : ℝ) : ℝ × ℝ :=
  (0, Real.sqrt (4 + Real.pi / κ))

def negativeCausticPointX (κ : ℝ) : ℝ × ℝ :=
  (Real.sqrt (4 - Real.pi / κ), 0)

def negativeCausticPointY (κ : ℝ) : ℝ × ℝ :=
  (0, Real.sqrt (4 - Real.pi / κ))

theorem positiveCausticPointX_radiusSquared {κ : ℝ} (hκ : 0 < κ) :
    radiusSquared (positiveCausticPointX κ) = 4 + Real.pi / κ := by
  have hradius := positive_twist_caustic_radiusSq_positive hκ
  simp [positiveCausticPointX, radiusSquared, Real.sq_sqrt (le_of_lt hradius)]

theorem positiveCausticPointY_radiusSquared {κ : ℝ} (hκ : 0 < κ) :
    radiusSquared (positiveCausticPointY κ) = 4 + Real.pi / κ := by
  have hradius := positive_twist_caustic_radiusSq_positive hκ
  simp [positiveCausticPointY, radiusSquared, Real.sq_sqrt (le_of_lt hradius)]

theorem negativeCausticPointX_radiusSquared {κ : ℝ} (hκ : κ < 0) :
    radiusSquared (negativeCausticPointX κ) = 4 - Real.pi / κ := by
  have hradius := negative_twist_caustic_radiusSq_positive hκ
  simp [negativeCausticPointX, radiusSquared, Real.sq_sqrt (le_of_lt hradius)]

theorem negativeCausticPointY_radiusSquared {κ : ℝ} (hκ : κ < 0) :
    radiusSquared (negativeCausticPointY κ) = 4 - Real.pi / κ := by
  have hradius := negative_twist_caustic_radiusSq_positive hκ
  simp [negativeCausticPointY, radiusSquared, Real.sq_sqrt (le_of_lt hradius)]

theorem positiveCausticPoints_ne {κ : ℝ} (hκ : 0 < κ) :
    positiveCausticPointX κ ≠ positiveCausticPointY κ := by
  have hradius := positive_twist_caustic_radiusSq_positive hκ
  have hsqrt : 0 < Real.sqrt (4 + Real.pi / κ) := Real.sqrt_pos.2 hradius
  intro heq
  have hfst := congrArg Prod.fst heq
  simp [positiveCausticPointX, positiveCausticPointY] at hfst
  exact (ne_of_gt hsqrt) hfst

theorem negativeCausticPoints_ne {κ : ℝ} (hκ : κ < 0) :
    negativeCausticPointX κ ≠ negativeCausticPointY κ := by
  have hradius := negative_twist_caustic_radiusSq_positive hκ
  have hsqrt : 0 < Real.sqrt (4 - Real.pi / κ) := Real.sqrt_pos.2 hradius
  intro heq
  have hfst := congrArg Prod.fst heq
  simp [negativeCausticPointX, negativeCausticPointY] at hfst
  exact (ne_of_gt hsqrt) hfst

theorem midpointInterpolation_not_injective_of_pos {κ : ℝ} (hκ : 0 < κ) :
    ¬Function.Injective (midpointInterpolation κ) := by
  intro hinjective
  apply positiveCausticPoints_ne hκ
  apply hinjective
  rw [positive_twist_midpoint_collapses_circle hκ _
      (positiveCausticPointX_radiusSquared hκ),
    positive_twist_midpoint_collapses_circle hκ _
      (positiveCausticPointY_radiusSquared hκ)]

theorem midpointInterpolation_not_injective_of_neg {κ : ℝ} (hκ : κ < 0) :
    ¬Function.Injective (midpointInterpolation κ) := by
  intro hinjective
  apply negativeCausticPoints_ne hκ
  apply hinjective
  rw [negative_twist_midpoint_collapses_circle hκ _
      (negativeCausticPointX_radiusSquared hκ),
    negative_twist_midpoint_collapses_circle hκ _
      (negativeCausticPointY_radiusSquared hκ)]

/-- For every nonzero twist amplitude, the straight midpoint interpolation is
not injective even though the endpoint twist is a Gaussian-preserving
bijection. -/
theorem midpointInterpolation_not_injective {κ : ℝ} (hκ : κ ≠ 0) :
    ¬Function.Injective (midpointInterpolation κ) := by
  rcases lt_or_gt_of_ne hκ with hκneg | hκpos
  · exact midpointInterpolation_not_injective_of_neg hκneg
  · exact midpointInterpolation_not_injective_of_pos hκpos

/-- Noninjectivity rules out a global left inverse and therefore any two-sided
global inverse at the midpoint time slice. -/
theorem midpointInterpolation_no_global_leftInverse {κ : ℝ} (hκ : κ ≠ 0) :
    ¬∃ inverse : ℝ × ℝ → ℝ × ℝ,
      Function.LeftInverse inverse (midpointInterpolation κ) := by
  rintro ⟨inverse, hinverse⟩
  exact midpointInterpolation_not_injective hκ hinverse.injective

end


end VPSP.RadialTwistDissipation

#print axioms VPSP.RadialTwistDissipation.twistTangent_radialMoment_arithmetic
#print axioms VPSP.RadialTwistDissipation.twistTangentEuclideanEnergy_eq_actualGaussianIntegral
#print axioms VPSP.RadialTwistDissipation.twistMapRemainder_actualGaussianIntegral
#print axioms VPSP.RadialTwistDissipation.thirdChaos_candidateRate
#print axioms VPSP.RadialTwistDissipation.leadingEnergyDissipation_eq_actualGaussianPairing
#print axioms VPSP.RadialTwistDissipation.strict_dissipation_of_cubic_remainder
#print axioms VPSP.RadialTwistDissipation.positive_twist_caustic_angle
#print axioms VPSP.RadialTwistDissipation.negative_twist_caustic_angle
#print axioms VPSP.RadialTwistDissipation.positive_twist_midpoint_collapses_circle
#print axioms VPSP.RadialTwistDissipation.negative_twist_midpoint_collapses_circle
#print axioms VPSP.RadialTwistDissipation.midpointInterpolation_not_injective
#print axioms VPSP.RadialTwistDissipation.midpointInterpolation_no_global_leftInverse
