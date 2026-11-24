import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedAlgebraicKernelIntegrability20260924

/-!
# Reflection transport for the R4 moving algebraic kernel

The literal pointwise reflection from the prelude becomes an equality of its
finite Lebesgue integrals through the measure-preserving negation map.
-/

namespace VPSP.R4BranchAdaptedAlgebraicKernelReflection20260924

noncomputable section

open MeasureTheory
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedAlgebraicKernelIntegrability20260924

/-- Negation preserves Lebesgue measure on the scalar kernel coordinate. -/
theorem h_neg_measurePreserving :
    MeasurePreserving (fun y : ℝ => -y) volume volume :=
  Measure.measurePreserving_neg volume

/-- The reflected finite-mass kernel is integrable. -/
theorem integrable_h_reflect_comp {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (l : ℝ) :
    Integrable (fun y : ℝ => h m n (-l) (-y)) volume := by
  exact h_neg_measurePreserving.integrable_comp_of_integrable (integrable_h hm hn (-l))

/-- Simultaneous reflection of separation and coordinate preserves the finite
Lebesgue normalizer of the literal algebraic kernel. -/
theorem integral_h_reflect (m n : ℕ) (l : ℝ) :
    (∫ y : ℝ, h m n (-l) y) = ∫ y : ℝ, h m n l y := by
  calc
    (∫ y : ℝ, h m n (-l) y) = ∫ y : ℝ, h m n (-l) (-y) := by
      symm
      exact (h_neg_measurePreserving.integral_comp
        (Homeomorph.neg ℝ).measurableEmbedding (h m n (-l)))
    _ = ∫ y : ℝ, h m n l y := by
      apply integral_congr_ae
      filter_upwards with y
      exact h_reflect m n l y

#print axioms h_neg_measurePreserving
#print axioms integrable_h_reflect_comp
#print axioms integral_h_reflect

end
end VPSP.R4BranchAdaptedAlgebraicKernelReflection20260924
