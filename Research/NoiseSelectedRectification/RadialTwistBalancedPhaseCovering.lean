import Research.NoiseSelectedRectification.RadialTwistBalancedPhaseGeometry

/-!
# Global covering of the balanced caustic phase lattice

This file proves the missing all-period trigonometric covering lemma.  The
index is an integer, so negative phases, positive phases, and the endpoints
of every closed caustic tube are treated by one statement.
-/

namespace VPSP.RadialTwistBalancedPhaseCovering

open Set
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistBalancedPhaseGeometry

noncomputable section

/-- The complete affine lattice of zeros of `cos`. -/
def halfAngleZero (n : ℤ) : ℝ :=
  Real.pi / 2 + (n : ℝ) * Real.pi

/-- A phase is separated from every zero of `cos` by at least `eta`. -/
def separatedFromHalfAngleZeros (eta theta : ℝ) : Prop :=
  ∀ n : ℤ, eta ≤ |theta - halfAngleZero n|

/-- Global, rather than single-period, cosine retention.  Closed endpoints
are included: equality with distance `eta` still gives the lower bound.
-/
theorem sin_le_abs_cos_of_separatedFromHalfAngleZeros
    {eta theta : ℝ} (heta0 : 0 ≤ eta) (_heta1 : eta ≤ Real.pi / 2)
    (hsep : separatedFromHalfAngleZeros eta theta) :
    Real.sin eta ≤ |Real.cos theta| := by
  let q : ℝ := (theta - Real.pi / 2) / Real.pi
  let n : ℤ := ⌊q⌋
  let u : ℝ := theta - halfAngleZero n
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnle : (n : ℝ) ≤ q := by
    exact Int.floor_le q
  have hnlt : q < (n : ℝ) + 1 := by
    exact Int.lt_floor_add_one q
  have hu0 : 0 ≤ u := by
    dsimp [u, halfAngleZero, n, q] at *
    have := (le_div_iff₀ hpi).mp hnle
    linarith
  have hupi : u ≤ Real.pi := by
    dsimp [u, halfAngleZero, n, q] at *
    have := (div_lt_iff₀ hpi).mp hnlt
    linarith
  have hetau : eta ≤ u := by
    have h := hsep n
    rw [abs_of_nonneg hu0] at h
    exact h
  have hetapiu : eta ≤ Real.pi - u := by
    have h := hsep (n + 1)
    have hdiff : theta - halfAngleZero (n + 1) = u - Real.pi := by
      dsimp [u, halfAngleZero]
      push_cast
      ring
    rw [hdiff, abs_of_nonpos (by linarith)] at h
    linarith
  have hsine : Real.sin eta ≤ Real.sin u := by
    by_cases hu : u ≤ Real.pi / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) hu hetau
    · have hpiu : Real.pi - u ≤ Real.pi / 2 := by linarith
      have hmono : Real.sin eta ≤ Real.sin (Real.pi - u) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos]) hpiu hetapiu
      simpa [Real.sin_pi_sub] using hmono
  have hsinu0 : 0 ≤ Real.sin u :=
    Real.sin_nonneg_of_nonneg_of_le_pi hu0 hupi
  have htheta : theta = (u + Real.pi / 2) + (n : ℝ) * Real.pi := by
    dsimp [u, halfAngleZero]
    ring
  rw [htheta, Real.cos_add_int_mul_pi, Real.cos_add_pi_div_two]
  simpa [abs_mul, abs_of_nonneg hsinu0] using hsine

/-- Exact affine conversion from squared-radius displacement to distance
from the corresponding half-angle zero. -/
theorem halfAngle_phase_sub_zero
    {kappa : ℝ} (hkappa : kappa ≠ 0) (R : ℝ) (n : ℤ) :
    affineProfile kappa R / 2 - halfAngleZero n =
      kappa / 2 * (R - integerCausticRadiusSq kappa n) := by
  unfold affineProfile halfAngleZero integerCausticRadiusSq
  field_simp [hkappa]
  ring

/-- The closed squared-radius tube about every integer caustic. -/
def integerCausticRadiusTube (kappa w : ℝ) (n : ℤ) : Set ℝ :=
  Set.Icc (integerCausticRadiusSq kappa n - w)
    (integerCausticRadiusSq kappa n + w)

/-- Complement of all closed integer tubes implies the exact phase
separation.  Thus points on tube endpoints belong to the bad set, while the
good complement has a strict margin and hence also this weak bound. -/
theorem separatedFromHalfAngleZeros_of_not_mem_integerCausticRadiusTube
    {kappa w R : ℝ} (hkappa : 0 < kappa) (hw : 0 ≤ w)
    (hout : ∀ n : ℤ, R ∉ integerCausticRadiusTube kappa w n) :
    separatedFromHalfAngleZeros (kappa * w / 2)
      (affineProfile kappa R / 2) := by
  intro n
  have hnot := hout n
  rw [integerCausticRadiusTube, Set.mem_Icc, not_and_or] at hnot
  have habs : w ≤ |R - integerCausticRadiusSq kappa n| := by
    rcases hnot with hleft | hright
    · have : R - integerCausticRadiusSq kappa n < -w := by linarith
      rw [abs_of_neg (lt_of_lt_of_le this (neg_nonpos.mpr hw))]
      linarith
    · have : w < R - integerCausticRadiusSq kappa n := by linarith
      rw [abs_of_pos (lt_of_le_of_lt hw this)]
      exact this.le
  rw [halfAngle_phase_sub_zero (ne_of_gt hkappa), abs_mul]
  have hk2 : |kappa / 2| = kappa / 2 := abs_of_pos (by positivity)
  rw [hk2]
  have hmul := mul_le_mul_of_nonneg_left habs
    (show 0 ≤ kappa / 2 by positivity)
  calc
    kappa * w / 2 = (kappa / 2) * w := by ring
    _ ≤ (kappa / 2) * |R - integerCausticRadiusSq kappa n| := hmul

/-- All-integer tube exclusion yields a usable good-phase lower bound.
The width condition is exactly the non-overlap scale needed to keep
`kappa*w/2` in the monotone half-period.
-/
theorem goodHalfAnglePhase_of_not_mem_integerCausticRadiusTube
    {kappa w : ℝ} (hkappa : 0 < kappa) (hw : 0 ≤ w)
    (hwidth : kappa * w ≤ Real.pi) {x : ℝ × ℝ}
    (hout : ∀ n : ℤ,
      radiusSquared x ∉ integerCausticRadiusTube kappa w n) :
    goodHalfAnglePhase kappa (Real.sin (kappa * w / 2)) x := by
  apply sin_le_abs_cos_of_separatedFromHalfAngleZeros
  · positivity
  · linarith
  · exact separatedFromHalfAngleZeros_of_not_mem_integerCausticRadiusTube
      hkappa hw hout

end

end VPSP.RadialTwistBalancedPhaseCovering

#print axioms VPSP.RadialTwistBalancedPhaseCovering.sin_le_abs_cos_of_separatedFromHalfAngleZeros
#print axioms VPSP.RadialTwistBalancedPhaseCovering.goodHalfAnglePhase_of_not_mem_integerCausticRadiusTube
