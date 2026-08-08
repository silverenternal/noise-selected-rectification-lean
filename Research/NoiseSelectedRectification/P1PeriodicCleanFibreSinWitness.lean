import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Ring.Int.Parity
import Research.NoiseSelectedRectification.P1PeriodicCleanFibreClass
import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionWitness

/-!
# The sinusoidal witness is a member of the periodic simple-root class

This module is deliberately more than a name-level comparison with the old
example.  It records the actual root catalogue and uniform derivative scale
which make `sin (pi*x)` an instance of the class used by the parameterised
posterior theorem.
-/

namespace VPSP.P1PeriodicCleanFibreSinWitness

open VPSP.P1PeriodicCleanFibreClass
open VPSP.P1PeriodicCleanFibreClass.PeriodicSimpleRootProfile
open VPSP.P1PeriodicMixedCodimensionWitness

noncomputable section

def sineProfileFunction (x : ℝ) : ℝ := Real.sin (Real.pi * x)

theorem sineProfile_zero_iff_integer (x : ℝ) :
    sineProfileFunction x = 0 ↔ ∃ n : ℤ, x = (n : ℝ) := by
  constructor
  · intro hx
    change Real.sin (Real.pi * x) = 0 at hx
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hx
    refine ⟨n, ?_⟩
    nlinarith [Real.pi_pos]
  · rintro ⟨n, rfl⟩
    dsimp [sineProfileFunction]
    rw [mul_comm]
    exact Real.sin_int_mul_pi n

theorem sineProfile_periodic (x : ℝ) :
    sineProfileFunction (x + 2) = sineProfileFunction x := by
  have h := Real.sin_add_int_mul_two_pi (Real.pi * x) (1 : ℤ)
  change Real.sin (Real.pi * (x + 2)) = Real.sin (Real.pi * x)
  rw [show Real.pi * (x + 2) = Real.pi * x + (1 : ℝ) * (2 * Real.pi) by ring]
  simpa only [Int.cast_one, one_mul] using h

theorem sineProfile_contDiff_three : ContDiff ℝ 3 sineProfileFunction := by
  change ContDiff ℝ 3 (fun x : ℝ => Real.sin (Real.pi * x))
  simpa using (contDiff_const.mul contDiff_id).sin

theorem sineProfile_root_catalogue (x : ℝ) :
    sineProfileFunction x = 0 ↔
      ∃ n : ℤ, ∃ r ∈ ({0, 1} : Finset ℝ), x = r + (n : ℝ) * 2 := by
  constructor
  · intro hx
    obtain ⟨m, hm⟩ := sineProfile_zero_iff_integer x |>.1 hx
    obtain ⟨n, hmn | hmn⟩ := Int.even_or_odd' m
    · refine ⟨n, 0, by simp, ?_⟩
      rw [hm, hmn]
      norm_num
      ring
    · refine ⟨n, 1, by simp, ?_⟩
      rw [hm, hmn]
      norm_num
      ring
  · rintro ⟨n, r, hr, hx⟩
    have hr' : r = 0 ∨ r = 1 := by simpa using hr
    rcases hr' with rfl | rfl
    · apply (sineProfile_zero_iff_integer x).mpr
      refine ⟨2 * n, ?_⟩
      rw [hx]
      norm_num
      ring
    · apply (sineProfile_zero_iff_integer x).mpr
      refine ⟨2 * n + 1, ?_⟩
      rw [hx]
      norm_num
      ring

theorem sineProfile_deriv (x : ℝ) :
    deriv sineProfileFunction x = Real.pi * Real.cos (Real.pi * x) := by
  change deriv (fun t : ℝ => Real.sin (Real.pi * t)) x =
    Real.pi * Real.cos (Real.pi * x)
  have h := (Real.hasDerivAt_sin (Real.pi * x)).comp x
    ((hasDerivAt_id x).const_mul Real.pi)
  convert h.deriv using 1
  · congr 1
  · ring

theorem sineProfile_derivative_lower (x : ℝ) (hx : sineProfileFunction x = 0) :
    (1 : ℝ) ≤ |deriv sineProfileFunction x| := by
  obtain ⟨n, hn⟩ := sineProfile_zero_iff_integer x |>.1 hx
  rw [sineProfile_deriv, hn, abs_mul, abs_of_pos Real.pi_pos]
  rw [show Real.pi * (n : ℝ) = (n : ℝ) * Real.pi by ring,
    Real.abs_cos_int_mul_pi]
  nlinarith [Real.pi_gt_three]

/-- The existing periodic posterior witness is an actual member of the new
profile class, not merely a visual analogy. -/
def sinePeriodicSimpleRootProfile : PeriodicSimpleRootProfile where
  g := sineProfileFunction
  period := 2
  period_pos := by norm_num
  periodic := sineProfile_periodic
  contDiff_three := sineProfile_contDiff_three
  roots := {0, 1}
  roots_nonempty := by simp
  roots_in_period := by
    intro r hr
    have hr' : r = 0 ∨ r = 1 := by simpa using hr
    rcases hr' with rfl | rfl <;> norm_num
  root_catalogue := sineProfile_root_catalogue
  root_derivative_lower := ⟨1, by norm_num, sineProfile_derivative_lower⟩

theorem sinePeriodicSimpleRootProfile_forward_eq_existing (z : ℝ × ℝ) :
    sinePeriodicSimpleRootProfile.forward z = periodicMixedForward z := by
  simp [PeriodicSimpleRootProfile.forward, sinePeriodicSimpleRootProfile,
    sineProfileFunction, periodicMixedForward]

end

end VPSP.P1PeriodicCleanFibreSinWitness

#print axioms VPSP.P1PeriodicCleanFibreSinWitness.sinePeriodicSimpleRootProfile_forward_eq_existing
