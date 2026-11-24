import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedLeftRootRestrictedIntegralAtom20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedRightRootRestrictedIntegralAtom20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedRootWindowsDisjointAtom20260924

/-!
# Two-root lower bound for the R4 algebraic normalizer

At one fixed separation, the two already-certified root-window lower bounds
can be added because their closed windows are disjoint.  The only passage back
to the full normalizer is monotonicity from the restricted union measure to
Lebesgue measure.  No weighted moment estimate is used here.
-/

namespace VPSP.R4BranchAdaptedTwoRootHLowerBoundAtom20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedAlgebraicKernelIntegrability20260924
open VPSP.R4BranchAdaptedLeftRootNeighborhoodAtom20260924
open VPSP.R4BranchAdaptedRightRootNeighborhoodAtom20260924
open VPSP.R4BranchAdaptedLeftRootRestrictedIntegralAtom20260924
open VPSP.R4BranchAdaptedRightRootRestrictedIntegralAtom20260924
open VPSP.R4BranchAdaptedRootWindowsDisjointAtom20260924

/-- The literal R4 normalizer at a fixed separation. -/
def H (m n : ℕ) (L : ℝ) : ℝ := ∫ y : ℝ, h m n L y

/-- `H` is definitionally the full Lebesgue integral of the fixed kernel. -/
theorem H_eq_integral (m n : ℕ) (L : ℝ) :
    H m n L = ∫ y : ℝ, h m n L y := rfl

/-- Reassembly over the two disjoint root windows, with every integral taken
against the same ambient Lebesgue measure and its literal restrictions. -/
theorem twoRootWindows_restrictedIntegral_reassembly {m n : ℕ} {L : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hL : 2 ≤ L) :
    ∫ y : ℝ, h m n L y ∂(volume.restrict
        (leftRootWindow m n L ∪ rightRootWindow m n L)) =
      (∫ y : ℝ, h m n L y ∂(volume.restrict (leftRootWindow m n L))) +
      (∫ y : ℝ, h m n L y ∂(volume.restrict (rightRootWindow m n L))) := by
  rw [← setIntegral_union
    (disjoint_leftRootWindow_rightRootWindow hm hn hL)
    measurableSet_Icc]
  · exact (integrable_h hm hn L).integrableOn
  · exact (integrable_h hm hn L).integrableOn

/-- The two root windows give an explicit lower bound for the full normalizer.
The left and right terms retain their separate contact-order-dependent floors. -/
theorem twoRoot_H_lower {m n : ℕ} {L : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hL : 2 ≤ L) :
    Real.exp (-((3 / 2 : ℝ) ^ (2 * n)) / 2) * (2 * leftRootRadius m n L) +
      Real.exp (-((3 / 2 : ℝ) ^ (2 * m)) / 2) * (2 * rightRootRadius m n L) ≤
      H m n L := by
  have hleft := leftRootWindow_restrictedIntegral_lower hm hn hL
  have hright := rightRootWindow_restrictedIntegral_lower hm hn hL
  have hreassembly := twoRootWindows_restrictedIntegral_reassembly hm hn hL
  have hfull :
      ∫ y : ℝ, h m n L y ∂(volume.restrict
          (leftRootWindow m n L ∪ rightRootWindow m n L)) ≤
        ∫ y : ℝ, h m n L y := by
    apply integral_mono_measure Measure.restrict_le_self
    · filter_upwards [] with y
      exact h_nonneg m n L y
    · exact integrable_h hm hn L
  rw [H_eq_integral]
  linarith

#print axioms H_eq_integral
#print axioms twoRootWindows_restrictedIntegral_reassembly
#print axioms twoRoot_H_lower

end
end VPSP.R4BranchAdaptedTwoRootHLowerBoundAtom20260924
