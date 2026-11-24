import Research.NoiseSelectedRectification.G2_2AffineSelectedSquareCanonicalFootprint20260924
import Research.NoiseSelectedRectification.G2_2AffineExplicitRawCoordinateBridge20260924

/-!
# Affine selected-square / raw-rectangle set bridge

The selected/canonical local square and a raw global rectangle do admit a
literal set inclusion after the raw rectangle is enlarged around the origin.
This is only a global-coordinate containment.  It does not identify either
cell, its selected source, derivative footprint, allocation, or section.
-/
namespace VPSP.G2_2AffineSelectedSquareRawRectangleSetBridge20260924

open Set
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.G2_2AffinePhysicalRectangle20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924

noncomputable section

/-- Every open displayed-coordinate square is contained in an origin-centred
closed raw rectangle when the two radii absorb its centre and side radius. -/
theorem affineCoordinateSquare_subset_affinePhysicalRectangle
    (p : ℝ × ℝ) {δ : ℝ} (_hδ : 0 ≤ δ) :
    affineCoordinateSquare p δ ⊆
      affinePhysicalRectangle (|p.1| + δ) (|p.2| + δ) := by
  rintro u ⟨hu₁, hu₂⟩
  rw [mem_affinePhysicalRectangle_iff]
  constructor
  · rw [mem_Icc]
    apply (abs_le.mp ?_)
    have hsub : |u.1 - p.1| < δ := by
      rw [abs_lt]
      constructor <;> linarith [hu₁.1, hu₁.2]
    calc
      |u.1| = |(u.1 - p.1) + p.1| := by ring_nf
      _ ≤ |u.1 - p.1| + |p.1| := abs_add_le _ _
      _ ≤ δ + |p.1| := by simpa [add_comm] using add_le_add_left hsub.le |p.1|
      _ = |p.1| + δ := add_comm _ _
  · rw [mem_Icc]
    apply (abs_le.mp ?_)
    have hsub : |u.2 - p.2| < δ := by
      rw [abs_lt]
      constructor <;> linarith [hu₂.1, hu₂.2]
    calc
      |u.2| = |(u.2 - p.2) + p.2| := by ring_nf
      _ ≤ |u.2 - p.2| + |p.2| := abs_add_le _ _
      _ ≤ δ + |p.2| := by simpa [add_comm] using add_le_add_left hsub.le |p.2|
      _ = |p.2| + δ := add_comm _ _

/-- Pulling the preceding global-coordinate inclusion back to the ambient
plane gives the exact earliest selected-square/raw-rectangle relation. -/
theorem affineSquareAmbientPullback_subset_affineExplicitRawRectangle
    (p : ℝ × ℝ) {δ : ℝ} (_hδ : 0 ≤ δ) :
    affineSquareAmbientPullback p δ ⊆
      affineExplicitRawRectangle (|p.1| + δ) (|p.2| + δ) := by
  intro z hz
  exact affineCoordinateSquare_subset_affinePhysicalRectangle p _hδ hz

end
end VPSP.G2_2AffineSelectedSquareRawRectangleSetBridge20260924

#print axioms VPSP.G2_2AffineSelectedSquareRawRectangleSetBridge20260924.affineCoordinateSquare_subset_affinePhysicalRectangle
#print axioms VPSP.G2_2AffineSelectedSquareRawRectangleSetBridge20260924.affineSquareAmbientPullback_subset_affineExplicitRawRectangle
