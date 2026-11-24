import Research.NoiseSelectedRectification.P2FiniteLeastIndexAllocationObstruction

/-!
# Same-cell slice-charge countermodel

The finite least-index allocation has a later physical cell with positive
ambient mass and an empty own zero slice.  This module states the failure in
the exact scalar shape used by the local charge premise of the canonical
physical-tail transfer.
-/

namespace VPSP.P2CanonicalSliceLocalChargeCountermodel

open MeasureTheory Set
open scoped ENNReal
open VPSP.P2FiniteLeastIndexAllocationObstruction

noncomputable section

/-- The ambient mass of the later least-index cell under constant density. -/
def physicalMass : ℝ≥0∞ := ∫⁻ _ in D1, (1 : ℝ≥0∞) ∂volume

/-- The own zero-slice charge in the same ambient reference measure. -/
def ownSliceCharge : ℝ≥0∞ := volume (D1 ∩ zeroFibre)

theorem physicalMass_eq_volume_D1 : physicalMass = volume D1 := by
  simp [physicalMass]

theorem ownSliceCharge_eq_zero : ownSliceCharge = 0 := by
  simp [ownSliceCharge, D1_inter_zeroFibre_eq_empty]

theorem physicalMass_pos : 0 < physicalMass := by
  rw [physicalMass_eq_volume_D1]
  exact volume_D1_pos

/-- No extended-nonnegative same-cell slice-charge bound can hold for the
later allocated cell, regardless of the finite coefficient. -/
theorem no_ennreal_local_ownSliceCharge_bound (constant : ℝ≥0∞) :
    ¬ physicalMass ≤ constant * ownSliceCharge := by
  rw [ownSliceCharge_eq_zero, mul_zero]
  exact not_le_of_gt physicalMass_pos

/-- The obstruction persists in the real scalar form used by
`P2NSRSCanonicalSlicePhysicalTail`: converting the zero slice charge to
`NNReal` cannot bound a strictly positive finite cell mass. -/
theorem no_real_local_ownSliceCharge_bound
    (mass : ℝ) (hmass : 0 < mass) (constant : ℝ) :
    ¬ mass ≤ constant * ownSliceCharge.toNNReal := by
  rw [ownSliceCharge_eq_zero]
  norm_num
  exact hmass

end

end VPSP.P2CanonicalSliceLocalChargeCountermodel

#print axioms VPSP.P2CanonicalSliceLocalChargeCountermodel.no_ennreal_local_ownSliceCharge_bound
#print axioms VPSP.P2CanonicalSliceLocalChargeCountermodel.no_real_local_ownSliceCharge_bound
