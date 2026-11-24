import Research.NoiseSelectedRectification.P2AffineSheetGeometry
import Research.NoiseSelectedRectification.G2_2AffineCoupledRectangleMass20260923

/-!
# A literal positive-thickness physical affine cylinder

This module completes the finite affine *model* route at the physical-set
level.  Its single child is a literal rectangle in declared `(a,t)` coordinates:
`a` is the normal residual and `t` is tangent.  It is a strict
physical allocation with a genuine positive normal thickness, and its coupled
density, envelope, and same-child base mass are all evaluated on that same
child.  It is deliberately not called a canonical NSR-S allocation: no
selected local-COV source or `sliceCharge` identity occurs here.
-/

namespace VPSP.G2_2AffinePhysicalRectangle20260923

open MeasureTheory Set
open scoped ENNReal
open VPSP.P2AffineSheetGeometry
open VPSP.P2StrictPhysicalIncidence
open VPSP.P2StrictPhysicalIncidence.StrictPhysicalTubeAllocation
open VPSP.G2_2AffineCoupledNormalEnvelope20260923
open VPSP.G2_2AffineCoupledRectangleCertificate20260923
open VPSP.G2_2AffineCoupledRectangleMass20260923

noncomputable section

/-- The literal physical child: a tangent interval times a normal interval.
The order is `(normal, tangent)`, exactly the order used by the coupled
density. -/
def affinePhysicalRectangle (R S : ℝ) : Set (ℝ × ℝ) :=
  Icc (-R) R ×ˢ Icc (-S) S

/-- One genuinely physical allocation child, with no priority/disjointification
artifact. -/
def affinePhysicalRectangleAllocation (R S : ℝ) :
    StrictPhysicalTubeAllocation (ℝ × ℝ) Unit where
  tube _ := affinePhysicalRectangle R S
  tube_measurable _ := measurableSet_Icc.prod measurableSet_Icc
  pairwise_disjoint := by
    intro i j hij
    exact False.elim (hij (Subsingleton.elim _ _))

theorem affinePhysicalRectangleAllocation_allocated (R S : ℝ) :
    (affinePhysicalRectangleAllocation R S).allocated = affinePhysicalRectangle R S := by
  ext p
  simp [affinePhysicalRectangleAllocation,
    StrictPhysicalTubeAllocation.allocated]

/-- Membership records the actual tangent and normal windows of the one
physical child. -/
theorem mem_affinePhysicalRectangle_iff (R S : ℝ) (p : ℝ × ℝ) :
    p ∈ affinePhysicalRectangle R S ↔ p.1 ∈ Icc (-R) R ∧ p.2 ∈ Icc (-S) S := by
  rfl

/-- Positive radii make the physical child contain an open normal-by-tangent
rectangle around its zero-fibre point. -/
theorem openRectangle_subset_affinePhysicalRectangle
    {R S : ℝ} :
    Ioo (-R) R ×ˢ Ioo (-S) S ⊆ affinePhysicalRectangle R S := by
  rintro p ⟨hpT, hpN⟩
  exact ⟨⟨le_of_lt hpT.1, le_of_lt hpT.2⟩,
    ⟨le_of_lt hpN.1, le_of_lt hpN.2⟩⟩

/-- This child has literal positive normal thickness: its normal section at
zero tangent contains the nontrivial interval `(-R,R)`. -/
theorem normal_openInterval_nonempty_and_subset_affinePhysicalRectangle_section
    {R S : ℝ} (hR : 0 < R) (hS : 0 < S) :
    (Ioo (-R) R).Nonempty ∧
      Ioo (-R) R ⊆ {a | (a, 0) ∈ affinePhysicalRectangle R S} := by
  constructor
  · exact ⟨0, by constructor <;> linarith⟩
  · intro a ha
    exact (openRectangle_subset_affinePhysicalRectangle)
      ⟨ha, by constructor <;> linarith⟩

/-- On the actual physical child, the coupled affine density is dominated by
its explicit normal/tangent envelope, with the coordinate swap made explicit. -/
theorem affinePhysicalRectangle_density_envelope
    (R S : ℝ) (p : ℝ × ℝ) (_hp : p ∈ affinePhysicalRectangle R S) :
    affineCoupledDensity p.1 p.2 ≤ affineNormalEnvelope p.1 * affineBaseWeight p.2 := by
  exact affineCoupledDensity_le_product_envelope p.1 p.2

/-- The same physical child's frozen base factor has its exact finite tangent
mass.  This is a direct child-level identity, not a transfer to a canonical
NSR-S `sliceCharge`. -/
theorem affinePhysicalRectangle_sameChild_base_mass
    (S : ℝ) (hS : 0 ≤ S) :
    ∫⁻ t in Icc (-S) S, affineBaseWeight t ∂volume = ENNReal.ofReal (2 * S) :=
  lintegral_affineBaseWeight_Icc S hS

/-- The physical child's coupled mass is finite with an explicit bound. -/
theorem lintegral_affinePhysicalRectangle_coupledDensity_le_four_mul
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    ∫⁻ p in affinePhysicalRectangle R S, affineCoupledDensity p.1 p.2 ∂
      ((volume : Measure ℝ).prod volume) ≤ ENNReal.ofReal (4 * R * S) := by
  simpa only [affinePhysicalRectangle] using
    (lintegral_affineCoupledDensity_rectangle_le_four_mul R S hR hS)

end
end VPSP.G2_2AffinePhysicalRectangle20260923

#print axioms VPSP.G2_2AffinePhysicalRectangle20260923.affinePhysicalRectangleAllocation_allocated
#print axioms VPSP.G2_2AffinePhysicalRectangle20260923.normal_openInterval_nonempty_and_subset_affinePhysicalRectangle_section
#print axioms VPSP.G2_2AffinePhysicalRectangle20260923.affinePhysicalRectangle_density_envelope
#print axioms VPSP.G2_2AffinePhysicalRectangle20260923.affinePhysicalRectangle_sameChild_base_mass
#print axioms VPSP.G2_2AffinePhysicalRectangle20260923.lintegral_affinePhysicalRectangle_coupledDensity_le_four_mul
