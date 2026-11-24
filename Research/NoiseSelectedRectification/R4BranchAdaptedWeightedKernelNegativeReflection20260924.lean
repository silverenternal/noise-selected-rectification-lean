import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedAlgebraicKernelReflection20260924

/-!
# Negative-separation reflection middleware for the R4 weighted kernel

This module records exact coordinate symmetries of the literal weighted
kernel.  It is middleware only: it gives no relative-moment bound, no
uniform constant, and no claim of manuscript display (13).
-/

namespace VPSP.R4BranchAdaptedWeightedKernelNegativeReflection20260924

noncomputable section

open MeasureTheory
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4BranchAdaptedAlgebraicKernelReflection20260924

/-- The literal contact-relative weighted kernel. -/
def weightedKernel (m n : ℕ) (L α y : ℝ) : ℝ :=
  twoContactDistance L y ^ α * h m n L y

/-- Simultaneously negating the separation and coordinate preserves the
nearest-contact distance. -/
theorem twoContactDistance_neg_reflect (L y : ℝ) :
    twoContactDistance (-L) (-y) = twoContactDistance L y := by
  unfold twoContactDistance
  rw [abs_neg, show -y - -L = -(y - L) by ring, abs_neg]

/-- Exact pointwise weighted-kernel reflection.  No positivity condition on
`α` is needed because the bases are equal, rather than merely ordered. -/
theorem weightedKernel_neg_reflect (m n : ℕ) (L α y : ℝ) :
    weightedKernel m n (-L) α (-y) = weightedKernel m n L α y := by
  unfold weightedKernel
  rw [twoContactDistance_neg_reflect, h_reflect]

/-- Negation transports the full Lebesgue integral of the weighted kernel.
This equality is valid as an equality of Bochner integrals even before any
separate finiteness hypothesis is supplied. -/
theorem integral_weightedKernel_neg_reflect (m n : ℕ) (L α : ℝ) :
    (∫ y : ℝ, weightedKernel m n (-L) α y) =
      ∫ y : ℝ, weightedKernel m n L α y := by
  calc
    (∫ y : ℝ, weightedKernel m n (-L) α y) =
        ∫ y : ℝ, weightedKernel m n (-L) α (-y) := by
      symm
      exact (h_neg_measurePreserving.integral_comp
        (Homeomorph.neg ℝ).measurableEmbedding (weightedKernel m n (-L) α))
    _ = ∫ y : ℝ, weightedKernel m n L α y := by
      apply integral_congr_ae
      filter_upwards with y
      exact weightedKernel_neg_reflect m n L α y

/-- Translating the coordinate by `-L` and exchanging the root exponents
identifies the same two-contact distance with separation `-L`. -/
theorem twoContactDistance_swap_translate (L y : ℝ) :
    twoContactDistance (-L) (y - L) = twoContactDistance L y := by
  unfold twoContactDistance
  rw [show y - L - -L = y by ring]
  exact min_comm _ _

/-- The exponent-swapped kernel is exactly the translated original kernel. -/
theorem h_swap_translate (m n : ℕ) (L y : ℝ) :
    h n m (-L) (y - L) = h m n L y := by
  unfold h
  congr 1
  have hfirst : (y - L : ℝ) ^ (2 * n) = (y - L) ^ (2 * n) := rfl
  have hsecond : (y - L - -L : ℝ) ^ (2 * m) = y ^ (2 * m) := by
    rw [show y - L - -L = y by ring]
  rw [hsecond]
  ring

/-- Exact pointwise transport with the parameter swap `m ↔ n` and `L ↦ -L`.
The coordinate map is the necessary translation `y ↦ y - L`; it is not a
negation map. -/
theorem weightedKernel_swap_translate (m n : ℕ) (L α y : ℝ) :
    weightedKernel n m (-L) α (y - L) = weightedKernel m n L α y := by
  unfold weightedKernel
  rw [twoContactDistance_swap_translate, h_swap_translate]

/-- Translation transports the weighted integral under the exact
exponent-swap identity. -/
theorem integral_weightedKernel_swap_translate (m n : ℕ) (L α : ℝ) :
    (∫ y : ℝ, weightedKernel n m (-L) α y) =
      ∫ y : ℝ, weightedKernel m n L α y := by
  calc
    (∫ y : ℝ, weightedKernel n m (-L) α y) =
        ∫ y : ℝ, weightedKernel n m (-L) α (y - L) := by
      symm
      have htransport := (measurePreserving_add_left volume (-L)).integral_comp
        (Homeomorph.addLeft (-L)).measurableEmbedding
        (weightedKernel n m (-L) α)
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using htransport
    _ = ∫ y : ℝ, weightedKernel m n L α y := by
      apply integral_congr_ae
      filter_upwards with y
      exact weightedKernel_swap_translate m n L α y

#print axioms twoContactDistance_neg_reflect
#print axioms weightedKernel_neg_reflect
#print axioms integral_weightedKernel_neg_reflect
#print axioms twoContactDistance_swap_translate
#print axioms h_swap_translate
#print axioms weightedKernel_swap_translate
#print axioms integral_weightedKernel_swap_translate

end
end VPSP.R4BranchAdaptedWeightedKernelNegativeReflection20260924
