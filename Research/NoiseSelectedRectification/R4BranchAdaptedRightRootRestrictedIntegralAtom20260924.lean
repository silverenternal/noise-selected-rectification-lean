import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedRightRootNeighborhoodAtom20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedAlgebraicKernelIntegrability20260924

/-!
# Right-root restricted mass for the R4 algebraic kernel

This module turns the already-registered pointwise floor on the explicit
right-root window into a lower bound for that window's restricted integral.
The displayed factor retains the literal window length `2 * rightRootRadius`.
No left-root contribution or whole-line normalizer estimate is used here.
-/

namespace VPSP.R4BranchAdaptedRightRootRestrictedIntegralAtom20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedRightRootNeighborhoodAtom20260924
open VPSP.R4BranchAdaptedAlgebraicKernelIntegrability20260924

/-- The restricted integral of a constant over the right-root window is its
value times the literal window length. -/
theorem integral_const_rightRootWindow {m n : ℕ} {L c : ℝ} (hL : 0 < L) :
    ∫ _ : ℝ, c ∂(volume.restrict (rightRootWindow m n L)) =
      c * (2 * rightRootRadius m n L) := by
  rw [integral_const, measureReal_restrict_apply_univ]
  change (volume (rightRootWindow m n L)).toReal * c =
    c * (2 * rightRootRadius m n L)
  rw [rightRootWindow, Real.volume_Icc, ENNReal.toReal_ofReal]
  · ring
  · linarith [rightRootRadius_pos (m := m) (n := n) hL]

/-- The right-root window has the explicit restricted kernel-mass floor. -/
theorem rightRootWindow_restrictedIntegral_lower {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) {L : ℝ} (hL : 2 ≤ L) :
    Real.exp (-((3 / 2 : ℝ) ^ (2 * m)) / 2) * (2 * rightRootRadius m n L) ≤
      ∫ y : ℝ, h m n L y ∂(volume.restrict (rightRootWindow m n L)) := by
  let c : ℝ := Real.exp (-((3 / 2 : ℝ) ^ (2 * m)) / 2)
  let W : Set ℝ := rightRootWindow m n L
  have hLpos : 0 < L := by linarith
  have hWfinite : volume W ≠ ⊤ := by
    dsimp [W, rightRootWindow]
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hconst : Integrable (fun _ : ℝ => c) (volume.restrict W) :=
    integrableOn_const hWfinite
  have hh : Integrable (h m n L) (volume.restrict W) :=
    (integrable_h hm hn L).restrict
  have hpoint : ∀ y ∈ W, c ≤ h m n L y := by
    intro y hy
    exact rightRootWindow_kernel_lower hn hL hy
  change c * (2 * rightRootRadius m n L) ≤ _
  calc
    c * (2 * rightRootRadius m n L) = ∫ _ : ℝ, c ∂(volume.restrict W) := by
      rw [integral_const_rightRootWindow hLpos]
    _ ≤ ∫ y : ℝ, h m n L y ∂(volume.restrict W) := by
      apply integral_mono_ae hconst hh
      have hWmeas : MeasurableSet W := by
        dsimp [W, rightRootWindow]
        exact measurableSet_Icc
      filter_upwards [ae_restrict_mem hWmeas] with y hy
      exact hpoint y hy

/-- In particular, the right-root restricted mass is strictly positive. -/
theorem rightRootWindow_restrictedIntegral_pos {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) {L : ℝ} (hL : 2 ≤ L) :
    0 < ∫ y : ℝ, h m n L y ∂(volume.restrict (rightRootWindow m n L)) := by
  refine lt_of_lt_of_le ?_ (rightRootWindow_restrictedIntegral_lower hm hn hL)
  apply mul_pos
  · exact Real.exp_pos _
  · have hLpos : 0 < L := by linarith
    nlinarith [rightRootRadius_pos (m := m) (n := n) hLpos]

#print axioms integral_const_rightRootWindow
#print axioms rightRootWindow_restrictedIntegral_lower
#print axioms rightRootWindow_restrictedIntegral_pos

end
end VPSP.R4BranchAdaptedRightRootRestrictedIntegralAtom20260924
