import Research.NoiseSelectedRectification.R7FullSignSquarePushforward20260923
import Research.NoiseSelectedRectification.R7LogTailScalarEquation49Normalizer

/-!
# R7 two-sign square Jacobian / equation-(49) prefactor atom

The equation-(49) Mellin factor `t^(-1/2)` is exactly the sum of the two
nonzero inverse square branches, each carrying `(2 sqrt t)^(-1)`.  This file
makes that factor-of-two and the external physical prefactor explicit at the
integral level.  It is an analytic coordinate atom only: it does not identify
a restricted physical raw measure with the displayed iterated integral.
-/
namespace VPSP.R7PhysicalEquation49TwoBranchAtom20260923

open MeasureTheory Set
open VPSP.R7ScalarSquareGaussianCoordinate20260923
open VPSP.R7FullSignSquarePushforward20260923
open VPSP.R7LogTailScalarEquation49Normalizer
open VPSP.R7LogTailScalarPhaseFactorization
noncomputable section

/-- On `t>0`, the two sign branches turn the individual square Jacobian into
 the Mellin factor occurring in equation (49). -/
lemma two_mul_squareCoordinateJacobian_eq_mellin (t : ℝ) (ht : 0 < t) :
    2 * squareCoordinateJacobian t = t ^ (-((1 : ℝ) / 2)) := by
  unfold squareCoordinateJacobian
  rw [Real.sqrt_eq_rpow, Real.rpow_neg (le_of_lt ht)]
  norm_num
  field_simp [ne_of_gt (Real.rpow_pos_of_pos ht _)]

/-- Both literal nonzero sign branches of `x ↦ x²`, with the external
 `exp(-L)/sqrt(2π)` physical prefactor retained, equal the equation-(49)
 square-coordinate integral.  The conclusion exposes both Jacobian branches;
 no physical set restriction or Fubini identification is assumed. -/
theorem twoBranch_prefactored_square_eq_equation49_coordinate
    (L : ℝ) (h : ℝ → ℝ) :
    (∫ x in Ioi (0 : ℝ),
      (Real.exp (-L) / Real.sqrt (2 * Real.pi)) * h (x ^ 2)) +
      (∫ x in Iio (0 : ℝ),
        (Real.exp (-L) / Real.sqrt (2 * Real.pi)) * h (x ^ 2)) =
      Real.exp (-L) / Real.sqrt (2 * Real.pi) *
        ∫ t in Ioi (0 : ℝ), t ^ (-((1 : ℝ) / 2)) * h t := by
  let c : ℝ := Real.exp (-L) / Real.sqrt (2 * Real.pi)
  have hbranches := integral_twoBranch_squareSign_eq_squareCoordinate
    (fun p : ℝ × ℝ => c * h p.1)
  have hbranches' :
      (∫ x in Ioi (0 : ℝ), c * h (x ^ 2)) +
        (∫ x in Iio (0 : ℝ), c * h (x ^ 2)) =
        (∫ t in Ioi (0 : ℝ), squareCoordinateJacobian t * (c * h t)) +
          ∫ t in Ioi (0 : ℝ), squareCoordinateJacobian t * (c * h t) := by
    simpa using hbranches
  rw [show Real.exp (-L) / Real.sqrt (2 * Real.pi) = c by rfl]
  rw [hbranches']
  have hbranch :
      (∫ t in Ioi (0 : ℝ), squareCoordinateJacobian t * (c * h t)) =
        c * ∫ t in Ioi (0 : ℝ), squareCoordinateJacobian t * h t := by
    rw [← MeasureTheory.integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    ring
  rw [hbranch]
  have hmellin :
      2 * (∫ t in Ioi (0 : ℝ), squareCoordinateJacobian t * h t) =
        ∫ t in Ioi (0 : ℝ), t ^ (-((1 : ℝ) / 2)) * h t := by
    rw [← MeasureTheory.integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← mul_assoc]
    rw [two_mul_squareCoordinateJacobian_eq_mellin t ht]
  calc
    (c * ∫ t in Ioi (0 : ℝ), squareCoordinateJacobian t * h t) +
        c * ∫ t in Ioi (0 : ℝ), squareCoordinateJacobian t * h t =
        c * (2 * ∫ t in Ioi (0 : ℝ), squareCoordinateJacobian t * h t) := by ring
    _ = c * ∫ t in Ioi (0 : ℝ), t ^ (-((1 : ℝ) / 2)) * h t := by rw [hmellin]

/-- The literal equation-(49) kernel is the preceding two-branch identity
with `h` specialized to the square-coordinate phase factor.  Thus the
external `exp(-L)/sqrt(2π)` and both inverse-square Jacobians are exposed in
one checked formula.  This still concerns the iterated scalar kernel, not the
mass of an ambient physical head. -/
theorem twoBranch_prefactored_equation49Kernel
    (L beta : ℝ) :
    (∫ x in Ioi (0 : ℝ),
      (Real.exp (-L) / Real.sqrt (2 * Real.pi)) *
        ((1 + x ^ 2) ^ (-beta) *
          scalarEquation49SoftCutoff
            (scalarLogTailPhase L beta (Real.sqrt (x ^ 2))))) +
      (∫ x in Iio (0 : ℝ),
        (Real.exp (-L) / Real.sqrt (2 * Real.pi)) *
          ((1 + x ^ 2) ^ (-beta) *
            scalarEquation49SoftCutoff
              (scalarLogTailPhase L beta (Real.sqrt (x ^ 2))))) =
      Real.exp (-L) / Real.sqrt (2 * Real.pi) * scalarEquation49K L beta := by
  rw [twoBranch_prefactored_square_eq_equation49_coordinate L
    (fun t => (1 + t) ^ (-beta) *
      scalarEquation49SoftCutoff (scalarLogTailPhase L beta (Real.sqrt t)))]
  unfold scalarEquation49K scalarEquation49Weight
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  ring

end
end VPSP.R7PhysicalEquation49TwoBranchAtom20260923

#print axioms VPSP.R7PhysicalEquation49TwoBranchAtom20260923.two_mul_squareCoordinateJacobian_eq_mellin
#print axioms VPSP.R7PhysicalEquation49TwoBranchAtom20260923.twoBranch_prefactored_square_eq_equation49_coordinate
#print axioms VPSP.R7PhysicalEquation49TwoBranchAtom20260923.twoBranch_prefactored_equation49Kernel
