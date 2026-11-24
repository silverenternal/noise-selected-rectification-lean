import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedAlgebraicKernelIntegrability20260924

/-!
# Strictly positive mass of the R4 moving algebraic kernel

For positive contact orders, the already-integrable literal two-contact
kernel is strictly positive on the fixed compact interval `[0, 1]`, whose
Lebesgue measure is one.  Consequently its whole-line mass is strictly
positive.  This is only the finite-positive-normalizer atom; it contains no
reflection transport or relative-moment estimate.
-/

namespace VPSP.R4BranchAdaptedAlgebraicKernelPositiveMass20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedAlgebraicKernelIntegrability20260924

/-- The literal kernel is strictly positive on the explicit compact witness
interval `[0, 1]`. -/
theorem h_pos_on_Icc_zero_one (m n : ℕ) (l : ℝ) {y : ℝ}
    (_hy : y ∈ Icc (0 : ℝ) 1) : 0 < h m n l y := by
  exact Real.exp_pos _

/-- The fixed compact witness interval has strictly positive Lebesgue mass. -/
theorem volume_Icc_zero_one_pos : 0 < volume (Icc (0 : ℝ) 1) := by
  rw [Real.volume_Icc]
  norm_num

/-- At positive contact orders, the literal R4 kernel has a finite, strictly
positive whole-line mass. -/
theorem integral_h_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (l : ℝ) :
    0 < ∫ y : ℝ, h m n l y := by
  rw [integral_pos_iff_support_of_nonneg_ae]
  · refine lt_of_lt_of_le volume_Icc_zero_one_pos (measure_mono ?_)
    intro y hy
    exact ne_of_gt (h_pos_on_Icc_zero_one m n l hy)
  · filter_upwards with y
    exact h_nonneg m n l y
  · exact integrable_h hm hn l

#print axioms h_pos_on_Icc_zero_one
#print axioms volume_Icc_zero_one_pos
#print axioms integral_h_pos

end
end VPSP.R4BranchAdaptedAlgebraicKernelPositiveMass20260924
