import Research.NoiseSelectedRectification.G2_2AffinePhysicalRectangleSliceCharge20260923

/-!
# Finite raw affine physical-rectangle likelihood measure

This module promotes the literal coupled density on the single affine physical
rectangle to a finite measure.  The result is deliberately a raw-coordinate
finite measure and a same-child mass certificate; it is not a canonical NSR-S
slice charge or a global posterior assertion.
-/
namespace VPSP.G2_2AffinePhysicalRectanglePosteriorAtom20260923

open MeasureTheory Set
open scoped ENNReal
open VPSP.G2_2AffinePhysicalRectangle20260923
open VPSP.G2_2AffinePhysicalRectangleSliceCharge20260923
open VPSP.G2_2AffineCoupledNormalEnvelope20260923

noncomputable section

/-- The literal likelihood measure obtained by restricting product Lebesgue
measure to the one physical rectangle and weighting by its coupled density. -/
def affinePhysicalRectangleRawMeasure (R S : ℝ) : Measure (ℝ × ℝ) :=
  (((volume : Measure ℝ).prod volume).restrict (affinePhysicalRectangle R S)).withDensity
    (fun p => affineCoupledDensity p.1 p.2)

/-- The total mass of the raw physical likelihood measure is exactly the
coupled-density mass over the same allocated rectangle. -/
theorem affinePhysicalRectangleRawMeasure_univ
    (R S : ℝ) :
    affinePhysicalRectangleRawMeasure R S univ =
      ∫⁻ p in (affinePhysicalRectangleAllocation R S).allocated,
        affineCoupledDensity p.1 p.2 ∂((volume : Measure ℝ).prod volume) := by
  rw [affinePhysicalRectangleRawMeasure, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ]
  simp only [affinePhysicalRectangleAllocation_allocated]

/-- The raw likelihood mass of the one physical child is controlled by the
normal-window factor times the actual zero-normal section charge of that same
child. -/
theorem affinePhysicalRectangleRawMeasure_univ_le_normal_mul_sameChildSliceCharge
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    affinePhysicalRectangleRawMeasure R S univ ≤
      ENNReal.ofReal (2 * R) * affinePhysicalRectangleSameChildSliceCharge R S := by
  rw [affinePhysicalRectangleRawMeasure_univ]
  exact lintegral_affinePhysicalRectangleAllocation_le_normal_mul_sameChildSliceCharge
    R S hR hS

/-- In particular the raw affine physical-rectangle likelihood measure is
finite.  This finite measure can be normalized only after separately proving
strict positivity of its total mass; no such normalization is asserted here. -/
theorem affinePhysicalRectangleRawMeasure_isFinite
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    IsFiniteMeasure (affinePhysicalRectangleRawMeasure R S) := by
  refine ⟨lt_of_le_of_lt
    (affinePhysicalRectangleRawMeasure_univ_le_normal_mul_sameChildSliceCharge R S hR hS) ?_⟩
  rw [affinePhysicalRectangle_sameChildSliceCharge_eq R S hR hS]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- The same finite raw measure has the explicit scalar bound inherited from
its coupled density. -/
theorem affinePhysicalRectangleRawMeasure_univ_le_four_mul
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    affinePhysicalRectangleRawMeasure R S univ ≤ ENNReal.ofReal (4 * R * S) := by
  rw [affinePhysicalRectangleRawMeasure_univ]
  rw [affinePhysicalRectangleAllocation_allocated]
  exact lintegral_affinePhysicalRectangle_coupledDensity_le_four_mul R S hR hS

end
end VPSP.G2_2AffinePhysicalRectanglePosteriorAtom20260923

#print axioms VPSP.G2_2AffinePhysicalRectanglePosteriorAtom20260923.affinePhysicalRectangleRawMeasure_univ
#print axioms VPSP.G2_2AffinePhysicalRectanglePosteriorAtom20260923.affinePhysicalRectangleRawMeasure_univ_le_normal_mul_sameChildSliceCharge
#print axioms VPSP.G2_2AffinePhysicalRectanglePosteriorAtom20260923.affinePhysicalRectangleRawMeasure_isFinite
#print axioms VPSP.G2_2AffinePhysicalRectanglePosteriorAtom20260923.affinePhysicalRectangleRawMeasure_univ_le_four_mul
