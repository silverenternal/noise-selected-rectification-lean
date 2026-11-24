import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedAlgebraicKernelPrelude20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedNearestContactWeightAtom

/-!
# Branch-adapted Hölder selected-contact error atom

This module proves only a pointwise comparison between a physical value
`ρ (δ * y)` and the weight at the selected physical contact.  It contains no
integration, normalisation, total-variation, asymptotic, or manuscript claim.
-/

namespace VPSP.R4BranchAdaptedHolderSelectedContactError20260924

noncomputable section

open VPSP.R4BranchAdaptedCanonicalGeometryAtom
open VPSP.R4BranchAdaptedAlgebraicKernelPrelude20260924
open VPSP.R4BranchAdaptedNearestContactWeightAtom

/-- A global Hölder modulus evaluated at a point and its selected physical
contact is controlled by the exact selected-contact distance. -/
theorem abs_sub_nearestContactWeight_le_holder_error
    {ρ : ℝ → ℝ} {A α δ l y : ℝ}
    (hholder : ∀ x z : ℝ, |ρ x - ρ z| ≤ A * |x - z| ^ α)
    (hδ : 0 ≤ δ) (_hα : 0 ≤ α) :
    |ρ (δ * y) - nearestContactWeight ρ δ l y| ≤
      A * δ ^ α * twoContactDistance l y ^ α := by
  rw [nearestContactWeight]
  have h := hholder (δ * y) (δ * nearestContact l y)
  have hd : 0 ≤ twoContactDistance l y := by
    unfold twoContactDistance
    exact le_min (abs_nonneg _) (abs_nonneg _)
  rw [scaled_nearestContact_distance hδ, Real.mul_rpow hδ hd] at h
  simpa only [mul_assoc] using h

#print axioms abs_sub_nearestContactWeight_le_holder_error

end

end VPSP.R4BranchAdaptedHolderSelectedContactError20260924
