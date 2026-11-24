import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedAlgebraicKernelPrelude20260924

/-!
# R4 branch-adapted algebraic kernel: zero-order obstruction

The literal kernel has infinite Lebesgue mass when both contact orders are
zero.  Consequently a global integrability theorem for this definition needs
positive-order hypotheses; it cannot quantify over arbitrary naturals.
-/

namespace VPSP.R4BranchAdaptedAlgebraicKernelZeroOrderObstruction20260924

noncomputable section

open MeasureTheory
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924

/-- At order `(0,0)`, the literal two-contact kernel is a positive constant,
independently of the separation and coordinate. -/
theorem h_zero_zero_eq (l y : ℝ) : h 0 0 l y = Real.exp (-(1 : ℝ) / 2) := by
  norm_num [h]

/-- No zero-order literal kernel is Lebesgue integrable, for any separation.
This is the necessary lower-order boundary for a future `integrable_h` API. -/
theorem not_integrable_h_zero_zero (l : ℝ) :
    ¬ Integrable (fun y : ℝ => h 0 0 l y) volume := by
  intro hh
  have hconst : Integrable (fun _ : ℝ => Real.exp (-(1 : ℝ) / 2)) volume := by
    convert hh using 1
    funext y
    exact (h_zero_zero_eq l y).symm
  rcases integrable_const_iff.mp hconst with hzero | hfinite
  · exact (ne_of_gt (Real.exp_pos _)) hzero
  · have hlt : volume (Set.univ : Set ℝ) < ⊤ :=
      (MeasureTheory.isFiniteMeasure_iff volume).mp hfinite
    rw [Real.volume_univ] at hlt
    exact lt_irrefl _ hlt

#print axioms h_zero_zero_eq
#print axioms not_integrable_h_zero_zero

end

end VPSP.R4BranchAdaptedAlgebraicKernelZeroOrderObstruction20260924
