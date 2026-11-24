import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Scalar square-coordinate atom for the active R7 log-tail phase

This is the exact one-dimensional `t = y²` transformation used after the
scalar normal fibre is even.  It exposes the `t^{-1/2}` Mellin weight that
remains in the tangential tail integral of equation (49).
-/

namespace VPSP.R7ScalarSquareCoordinateAtom

open MeasureTheory Set

noncomputable section

/-- Exact square-coordinate formula.  No regularity assumption is needed for
this equality of Bochner integrals: if either side is nonintegrable, Mathlib's
integral convention makes both sides zero. -/
theorem integral_even_sq_eq_integral_Ioi_rpow
    (h : ℝ → ℝ) :
    (∫ y : ℝ, h (y ^ 2)) =
      ∫ t in Ioi (0 : ℝ), t ^ (-((1 : ℝ) / 2)) * h t := by
  let g : ℝ → ℝ := fun t => t ^ (-((1 : ℝ) / 2)) * h t
  have hcov := integral_comp_rpow_Ioi_of_pos (g := g) (show (0 : ℝ) < 2 by norm_num)
  have hpoint : ∀ x ∈ Ioi (0 : ℝ),
      (2 * x ^ ((2 : ℝ) - 1)) * g (x ^ (2 : ℝ)) = 2 * h (x ^ 2) := by
    intro x hx
    have hx0 : 0 < x := hx
    dsimp [g]
    rw [show x ^ (2 : ℝ) = x ^ 2 by norm_num]
    rw [show x ^ ((2 : ℝ) - 1) = x by norm_num]
    rw [Real.rpow_neg (sq_nonneg x)]
    have hroot : (x ^ 2) ^ ((2 : ℕ)⁻¹ : ℝ) = x :=
      Real.pow_rpow_inv_natCast (le_of_lt hx0) (by norm_num)
    norm_num at hroot ⊢
    rw [hroot]
    field_simp
  have hcov' :
      (∫ x in Ioi (0 : ℝ), 2 * h (x ^ 2)) = ∫ t in Ioi (0 : ℝ), g t := by
    rw [← hcov]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simpa [smul_eq_mul] using (hpoint x hx).symm
  have habs : (∫ y : ℝ, h (y ^ 2)) = ∫ y : ℝ, (fun x => h (x ^ 2)) |y| := by
    apply integral_congr_ae
    filter_upwards [] with y
    rw [sq_abs]
  rw [habs]
  calc
    (∫ y : ℝ, (fun x => h (x ^ 2)) |y|) =
        2 * ∫ x in Ioi (0 : ℝ), h (x ^ 2) := by
          change (∫ y : ℝ, h (|y| ^ 2)) =
            2 * ∫ x in Ioi (0 : ℝ), h (x ^ 2)
          exact integral_comp_abs (f := fun x : ℝ => h (x ^ 2))
    _ = ∫ t in Ioi (0 : ℝ), g t := by
          rw [← integral_const_mul, hcov']
    _ = ∫ t in Ioi (0 : ℝ), t ^ (-((1 : ℝ) / 2)) * h t := rfl


end

end VPSP.R7ScalarSquareCoordinateAtom

#print axioms VPSP.R7ScalarSquareCoordinateAtom.integral_even_sq_eq_integral_Ioi_rpow
