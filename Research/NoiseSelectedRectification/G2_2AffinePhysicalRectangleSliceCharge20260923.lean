import Research.NoiseSelectedRectification.G2_2AffinePhysicalRectangle20260923

/-!
# Same-child slice charge for the literal affine physical rectangle

This module packages the actual zero-normal section of the one-child raw
physical affine allocation as a named charge.  It proves that the finite
coupled physical mass is controlled by the normal factor times *that same
child's* section charge.  This is a raw affine-coordinate statement only:
it makes no canonical allocation or NSR-S `sliceCharge` assertion.
-/
namespace VPSP.G2_2AffinePhysicalRectangleSliceCharge20260923

open MeasureTheory Set
open scoped ENNReal
open VPSP.G2_2AffinePhysicalRectangle20260923
open VPSP.G2_2AffineCoupledNormalEnvelope20260923
open VPSP.G2_2AffineCoupledRectangleMass20260923

noncomputable section

/-- The actual tangent section of the raw allocated physical child at normal
coordinate zero. -/
def affinePhysicalRectangleZeroNormalSection (R S : ℝ) : Set ℝ :=
  {t | (0, t) ∈ (affinePhysicalRectangleAllocation R S).allocated}

/-- The weighted charge carried by the actual zero-normal section of this
same physical child. -/
def affinePhysicalRectangleSameChildSliceCharge (R S : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in affinePhysicalRectangleZeroNormalSection R S, affineBaseWeight t ∂volume

/-- For a nonnegative normal radius, the literal physical zero-normal section
is exactly the declared tangent interval. -/
theorem affinePhysicalRectangle_zeroNormalSection_eq
    (R S : ℝ) (hR : 0 ≤ R) :
    affinePhysicalRectangleZeroNormalSection R S = Icc (-S) S := by
  ext t
  rw [show affinePhysicalRectangleZeroNormalSection R S =
      {t | (0, t) ∈ affinePhysicalRectangle R S} by
    simp only [affinePhysicalRectangleZeroNormalSection,
      affinePhysicalRectangleAllocation_allocated]]
  change ((-R ≤ 0 ∧ 0 ≤ R) ∧ (-S ≤ t ∧ t ≤ S)) ↔ (-S ≤ t ∧ t ≤ S)
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨⟨by linarith, hR⟩, h⟩

/-- The named actual same-child section charge has the exact finite value.
No selected near-level ownership or canonical disjointification occurs. -/
theorem affinePhysicalRectangle_sameChildSliceCharge_eq
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    affinePhysicalRectangleSameChildSliceCharge R S = ENNReal.ofReal (2 * S) := by
  rw [affinePhysicalRectangleSameChildSliceCharge,
    affinePhysicalRectangle_zeroNormalSection_eq R S hR]
  exact affinePhysicalRectangle_sameChild_base_mass S hS

/-- The actual coupled mass of the one allocated physical child is bounded by
the normal-window constant times the named charge of that exact child's
zero-normal section.  This is the raw physical analogue of the finite-linear
composition premise, and deliberately stops before canonical `sliceCharge`. -/
theorem lintegral_affinePhysicalRectangleAllocation_le_normal_mul_sameChildSliceCharge
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    ∫⁻ p in (affinePhysicalRectangleAllocation R S).allocated,
      affineCoupledDensity p.1 p.2 ∂((volume : Measure ℝ).prod volume) ≤
      ENNReal.ofReal (2 * R) * affinePhysicalRectangleSameChildSliceCharge R S := by
  rw [affinePhysicalRectangleAllocation_allocated,
    affinePhysicalRectangle_sameChildSliceCharge_eq R S hR hS]
  exact lintegral_affineCoupledDensity_rectangle_le R S hR hS

end
end VPSP.G2_2AffinePhysicalRectangleSliceCharge20260923

#print axioms VPSP.G2_2AffinePhysicalRectangleSliceCharge20260923.affinePhysicalRectangle_zeroNormalSection_eq
#print axioms VPSP.G2_2AffinePhysicalRectangleSliceCharge20260923.affinePhysicalRectangle_sameChildSliceCharge_eq
#print axioms VPSP.G2_2AffinePhysicalRectangleSliceCharge20260923.lintegral_affinePhysicalRectangleAllocation_le_normal_mul_sameChildSliceCharge
