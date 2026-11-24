import Mathlib
import Research.NoiseSelectedRectification.R4WeightedHalflineReassembly20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedWeightedKernelIntegrability20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedLeftWeightedHalflineIntegralTransportAtom20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedRightWeightedHalflineIntegralTransportAtom20260924

/-!
# Global weighted numerator envelope for the R4 two-contact kernel

This is a numerator-only estimate.  It reassembles the literal closed-left
and strict-right midpoint carriers, then enlarges the strict right carrier to
the closed carrier before applying the already proved right transport.  Thus
the endpoint is assigned once in the reassembly and no denominator estimate
is used here.
-/

namespace VPSP.R4WeightedNumeratorEnvelope20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4WeightedHalflineReassembly20260924
open VPSP.R4BranchAdaptedWeightedKernelIntegrability20260924
open VPSP.R4BranchAdaptedLeftWeightedHalflineIntegralTransportAtom20260924
open VPSP.R4BranchAdaptedRightWeightedHalflineIntegralTransportAtom20260924
open VPSP.R4BranchAdaptedLeftHalflineTransportAtom20260924
open VPSP.R4BranchAdaptedLeftWeightedHalflineMajorantAtom20260924
open VPSP.R4BranchAdaptedRightHalflineIntegralAtom20260924
open VPSP.R4BranchAdaptedLeftTransformedMajorantAtom20260924
open VPSP.R4BranchAdaptedRightWeightedTransformedProfileIntegrabilityAtom20260924

/-- The full weighted R4 numerator is bounded by the two transported fixed
profiles.  The right branch starts on `Ioi (L / 2)` in the exact reassembly;
nonnegativity enlarges it to `Ici (L / 2)` before the right transport theorem
is invoked. -/
theorem integral_nearestContact_rpow_mul_h_le_weightedProfileEnvelope
    {m n : ℕ} {α L : ℝ} (hL : 0 < L) (hm : 0 < m) (hn : 0 < n)
    (hα : 0 ≤ α) :
    (∫ y : ℝ, twoContactDistance L y ^ α * h m n L y) ≤
      ((leftPowerScale L m n)⁻¹ * (leftPowerScale L m n)⁻¹ ^ α *
        ∫ u in Iic (leftPowerScale L m n * (L / 2)),
          leftWeightedTransformedProfile m n α u) +
      (rightPowerScale L m n)⁻¹ * (rightPowerScale L m n)⁻¹ ^ α *
        ∫ u in Ici (rightPowerScale L m n * (L / 2 - L)),
          rightWeightedTransformedProfile m n α u := by
  let f : ℝ → ℝ := fun y => twoContactDistance L y ^ α * h m n L y
  have hintegrable : Integrable f volume := by
    simpa only [f] using integrable_twoContactDistance_rpow_mul_h
      (m := m) (n := n) (α := α) hL hm hn hα
  have hright_enlarge : (∫ y in Ioi (L / 2), f y) ≤
      ∫ y in Ici (L / 2), f y := by
    apply setIntegral_mono_set hintegrable.integrableOn
    · exact Filter.Eventually.of_forall fun y =>
        mul_nonneg
          (Real.rpow_nonneg (by
            unfold twoContactDistance
            exact le_min (abs_nonneg _) (abs_nonneg _)) α)
          (h_nonneg m n L y)
    · exact Filter.Eventually.of_forall fun y hy =>
        (Ioi_subset_Ici_self : Ioi (L / 2) ⊆ Ici (L / 2)) hy
  have hleft : (∫ y in Iic (L / 2), f y) ≤
      (leftPowerScale L m n)⁻¹ * (leftPowerScale L m n)⁻¹ ^ α *
        ∫ u in Iic (leftPowerScale L m n * (L / 2)),
          leftWeightedTransformedProfile m n α u := by
    simpa only [f] using
      integral_Iic_nearestContact_rpow_mul_h_le_leftWeightedTransformedProfile
        (m := m) (n := n) (α := α) hL hm hα
  have hright : (∫ y in Ici (L / 2), f y) ≤
      (rightPowerScale L m n)⁻¹ * (rightPowerScale L m n)⁻¹ ^ α *
        ∫ u in Ici (rightPowerScale L m n * (L / 2 - L)),
          rightWeightedTransformedProfile m n α u := by
    simpa only [f] using
      integral_Ici_nearestContact_rpow_mul_h_le_rightWeightedTransformedProfile
        (m := m) (n := n) (α := α) hL hn hα
  calc
    (∫ y : ℝ, f y) = (∫ y in Iic (L / 2), f y) +
        ∫ y in Ioi (L / 2), f y := by
      exact integral_eq_integral_Iic_add_integral_Ioi (L / 2) hintegrable
    _ ≤ (∫ y in Iic (L / 2), f y) + ∫ y in Ici (L / 2), f y :=
      add_le_add_right hright_enlarge _
    _ ≤ _ := add_le_add hleft hright

#print axioms integral_nearestContact_rpow_mul_h_le_weightedProfileEnvelope

end

end VPSP.R4WeightedNumeratorEnvelope20260924
