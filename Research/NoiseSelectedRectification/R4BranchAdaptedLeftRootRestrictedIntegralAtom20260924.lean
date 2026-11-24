import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedLeftRootNeighborhoodAtom20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedAlgebraicKernelIntegrability20260924

/-!
# Left-root restricted mass for the R4 algebraic kernel

This module turns the already-registered pointwise floor on the explicit
left-root window into a lower bound for that window's restricted integral.
The displayed factor retains the literal window length `2 * leftRootRadius`.
No right-root contribution or whole-line normalizer estimate is used here.
-/

namespace VPSP.R4BranchAdaptedLeftRootRestrictedIntegralAtom20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedLeftRootNeighborhoodAtom20260924
open VPSP.R4BranchAdaptedAlgebraicKernelIntegrability20260924

/-- The restricted integral of a constant over the left-root window is its
value times the literal window length. -/
theorem integral_const_leftRootWindow {m n : ℕ} {L c : ℝ} (hL : 0 < L) :
    ∫ _ : ℝ, c ∂(volume.restrict (leftRootWindow m n L)) =
      c * (2 * leftRootRadius m n L) := by
  rw [integral_const, measureReal_restrict_apply_univ]
  change (volume (leftRootWindow m n L)).toReal * c =
    c * (2 * leftRootRadius m n L)
  rw [leftRootWindow, Real.volume_Icc, ENNReal.toReal_ofReal]
  · ring
  · linarith [leftRootRadius_pos (m := m) (n := n) hL]

/-- The left-root window has the explicit restricted kernel-mass floor. -/
theorem leftRootWindow_restrictedIntegral_lower {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) {L : ℝ} (hL : 2 ≤ L) :
    Real.exp (-((3 / 2 : ℝ) ^ (2 * n)) / 2) * (2 * leftRootRadius m n L) ≤
      ∫ y : ℝ, h m n L y ∂(volume.restrict (leftRootWindow m n L)) := by
  let c : ℝ := Real.exp (-((3 / 2 : ℝ) ^ (2 * n)) / 2)
  let W : Set ℝ := leftRootWindow m n L
  have hLpos : 0 < L := by linarith
  have hWfinite : volume W ≠ ⊤ := by
    dsimp [W, leftRootWindow]
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hconst : Integrable (fun _ : ℝ => c) (volume.restrict W) :=
    integrableOn_const hWfinite
  have hh : Integrable (h m n L) (volume.restrict W) :=
    (integrable_h hm hn L).restrict
  have hpoint : ∀ y ∈ W, c ≤ h m n L y := by
    intro y hy
    exact leftRootWindow_kernel_lower hm hL hy
  change c * (2 * leftRootRadius m n L) ≤ _
  calc
    c * (2 * leftRootRadius m n L) = ∫ _ : ℝ, c ∂(volume.restrict W) := by
      rw [integral_const_leftRootWindow hLpos]
    _ ≤ ∫ y : ℝ, h m n L y ∂(volume.restrict W) := by
      apply integral_mono_ae hconst hh
      have hWmeas : MeasurableSet W := by
        dsimp [W, leftRootWindow]
        exact measurableSet_Icc
      filter_upwards [ae_restrict_mem hWmeas] with y hy
      exact hpoint y hy

/-- In particular, the left-root restricted mass is strictly positive. -/
theorem leftRootWindow_restrictedIntegral_pos {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) {L : ℝ} (hL : 2 ≤ L) :
    0 < ∫ y : ℝ, h m n L y ∂(volume.restrict (leftRootWindow m n L)) := by
  refine lt_of_lt_of_le ?_ (leftRootWindow_restrictedIntegral_lower hm hn hL)
  apply mul_pos
  · exact Real.exp_pos _
  · have hLpos : 0 < L := by linarith
    nlinarith [leftRootRadius_pos (m := m) (n := n) hLpos]

#print axioms integral_const_leftRootWindow
#print axioms leftRootWindow_restrictedIntegral_lower
#print axioms leftRootWindow_restrictedIntegral_pos

end
end VPSP.R4BranchAdaptedLeftRootRestrictedIntegralAtom20260924
