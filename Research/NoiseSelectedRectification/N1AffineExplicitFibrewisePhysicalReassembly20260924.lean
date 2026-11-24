import Research.NoiseSelectedRectification.N1AffineDisjointifiedPositiveSquareCOV20260924
import Research.NoiseSelectedRectification.G2_2AffineSelectedSourceChoiceObstruction20260924

/-!
# Explicit affine fibrewise physical reassembly

The fixed-centre explicit affine chart is composed with the registered global
normal/tangent coordinate.  Pulling the fibrewise coordinate owners back
through that literal composite produces Borel, pairwise-disjoint physical
cells with an exact physical-tube union.  Each cell also has the exact
coordinate image prescribed before pullback.
-/

namespace VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924

open Set MeasureTheory
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.G2_2AffineSelectedSourceChoiceObstruction20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924
open VPSP.N1AffineDisjointifiedPositiveSquareCOV20260924

noncomputable section

abbrev PhysicalPlane := NSRSAmbient 2

/-- The literal fixed-centre explicit affine chart followed by the registered
global `(normal,tangent)` coordinate. -/
def affineExplicitProductChart
    (q : affineSheetPlaneStratum ()) (z : PhysicalPlane) : ℝ × ℝ :=
  affineSheetGlobalProductCoordinate (affineExplicitGlobalChart q z)

/-- Its explicit inverse: first invert the normal/tangent coordinate and then
undo the translation by the same centre. -/
def affineExplicitProductChartInv
    (q : affineSheetPlaneStratum ()) (p : ℝ × ℝ) : PhysicalPlane :=
  affineSheetGlobalProductCoordinateInv p + (q : PhysicalPlane)

theorem continuous_affineExplicitProductChart
    (q : affineSheetPlaneStratum ()) :
    Continuous (affineExplicitProductChart q) := by
  rw [show affineExplicitProductChart q =
    affineSheetGlobalProductCoordinate ∘ fun z : PhysicalPlane => z - (q : PhysicalPlane) by rfl]
  exact continuous_affineSheetGlobalProductCoordinate.comp
    (continuous_id.sub continuous_const)

theorem continuous_affineExplicitProductChartInv
    (q : affineSheetPlaneStratum ()) :
    Continuous (affineExplicitProductChartInv q) := by
  rw [show affineExplicitProductChartInv q =
    (fun z : PhysicalPlane => z + (q : PhysicalPlane)) ∘ affineSheetGlobalProductCoordinateInv by rfl]
  exact (continuous_id.add continuous_const).comp
    continuous_affineSheetGlobalProductCoordinateInv

/-- The explicit inverse reconstructs every physical point. -/
theorem affineExplicitProductChart_leftInverse
    (q : affineSheetPlaneStratum ()) :
    Function.LeftInverse (affineExplicitProductChartInv q)
      (affineExplicitProductChart q) := by
  intro z
  change affineSheetGlobalProductCoordinateInv
      (affineSheetGlobalProductCoordinate (z - (q : PhysicalPlane))) +
        (q : PhysicalPlane) = z
  rw [affineSheetGlobalProductCoordinate_left_inv]
  exact sub_add_cancel z (q : PhysicalPlane)

/-- The same inverse reconstructs every displayed normal/tangent coordinate. -/
theorem affineExplicitProductChart_rightInverse
    (q : affineSheetPlaneStratum ()) :
    Function.RightInverse (affineExplicitProductChartInv q)
      (affineExplicitProductChart q) := by
  intro p
  change affineSheetGlobalProductCoordinate
      (affineSheetGlobalProductCoordinateInv p + (q : PhysicalPlane) -
        (q : PhysicalPlane)) = p
  rw [add_sub_cancel_right, affineSheetGlobalProductCoordinate_right_inv]

/-- A fibrewise physical owner is the exact inverse image, under the literal
explicit affine product chart, of one fixed normal window times one ordered
disjoint tangent owner. -/
def affineExplicitFibrewisePhysicalCell
    (q : affineSheetPlaneStratum ()) (normalWindow : Set ℝ)
    (base : ℕ → Set ℝ) (n : ℕ) : Set PhysicalPlane :=
  affineExplicitProductChart q ⁻¹'
    fibrewiseDisjointifiedCoordinateCell normalWindow base n

/-- The physical tube reassembled by these cells is the exact pullback of the
fixed normal window times the union of all tangent candidates. -/
def affineExplicitFibrewisePhysicalTube
    (q : affineSheetPlaneStratum ()) (normalWindow : Set ℝ)
    (base : ℕ → Set ℝ) : Set PhysicalPlane :=
  affineExplicitProductChart q ⁻¹' (normalWindow ×ˢ (⋃ n, base n))

theorem measurableSet_affineExplicitFibrewisePhysicalCell
    (q : affineSheetPlaneStratum ()) {normalWindow : Set ℝ}
    (hwindow : MeasurableSet normalWindow)
    (base : ℕ → Set ℝ) (hbase : ∀ n, MeasurableSet (base n)) (n : ℕ) :
    MeasurableSet (affineExplicitFibrewisePhysicalCell q normalWindow base n) := by
  exact (measurableSet_fibrewiseDisjointifiedCoordinateCell
    hwindow base hbase n).preimage
      (continuous_affineExplicitProductChart q).measurable

theorem pairwiseDisjoint_affineExplicitFibrewisePhysicalCell
    (q : affineSheetPlaneStratum ()) (normalWindow : Set ℝ)
    (base : ℕ → Set ℝ) :
    Pairwise (Function.onFun Disjoint
      (affineExplicitFibrewisePhysicalCell q normalWindow base)) := by
  intro n m hnm
  exact (pairwiseDisjoint_fibrewiseDisjointifiedCoordinateCell
    normalWindow base hnm).preimage (affineExplicitProductChart q)

/-- Every physical owner has exactly its declared fibrewise coordinate image;
this uses global bijectivity rather than a subset approximation. -/
theorem image_affineExplicitFibrewisePhysicalCell_eq_coordinateCell
    (q : affineSheetPlaneStratum ()) (normalWindow : Set ℝ)
    (base : ℕ → Set ℝ) (n : ℕ) :
    affineExplicitProductChart q ''
        affineExplicitFibrewisePhysicalCell q normalWindow base n =
      fibrewiseDisjointifiedCoordinateCell normalWindow base n := by
  apply Set.Subset.antisymm
  · rintro p ⟨z, hz, rfl⟩
    exact hz
  · intro p hp
    refine ⟨affineExplicitProductChartInv q p, ?_,
      affineExplicitProductChart_rightInverse q p⟩
    change affineExplicitProductChart q (affineExplicitProductChartInv q p) ∈
      fibrewiseDisjointifiedCoordinateCell normalWindow base n
    rwa [affineExplicitProductChart_rightInverse q p]

/-- Literal inverse-image and explicit-inverse-image descriptions coincide. -/
theorem affineExplicitFibrewisePhysicalCell_eq_inverse_image
    (q : affineSheetPlaneStratum ()) (normalWindow : Set ℝ)
    (base : ℕ → Set ℝ) (n : ℕ) :
    affineExplicitFibrewisePhysicalCell q normalWindow base n =
      affineExplicitProductChartInv q ''
        fibrewiseDisjointifiedCoordinateCell normalWindow base n := by
  apply Set.Subset.antisymm
  · intro z hz
    refine ⟨affineExplicitProductChart q z, hz, ?_⟩
    exact affineExplicitProductChart_leftInverse q z
  · rintro z ⟨p, hp, rfl⟩
    change affineExplicitProductChart q (affineExplicitProductChartInv q p) ∈
      fibrewiseDisjointifiedCoordinateCell normalWindow base n
    rwa [affineExplicitProductChart_rightInverse q p]

/-- The physical cells reassemble their literal explicit physical tube exactly
once.  The equality is in physical space, after pulling back the already
proved coordinate-cylinder union. -/
theorem iUnion_affineExplicitFibrewisePhysicalCell_eq_tube
    (q : affineSheetPlaneStratum ()) (normalWindow : Set ℝ)
    (base : ℕ → Set ℝ) :
    (⋃ n, affineExplicitFibrewisePhysicalCell q normalWindow base n) =
      affineExplicitFibrewisePhysicalTube q normalWindow base := by
  ext z
  constructor
  · intro hz
    rcases Set.mem_iUnion.1 hz with ⟨n, hn⟩
    change affineExplicitProductChart q z ∈
      fibrewiseDisjointifiedCoordinateCell normalWindow base n at hn
    change affineExplicitProductChart q z ∈ normalWindow ×ˢ (⋃ n, base n)
    rw [← iUnion_fibrewiseDisjointifiedCoordinateCell normalWindow base]
    exact Set.mem_iUnion.2 ⟨n, hn⟩
  · intro hz
    change affineExplicitProductChart q z ∈ normalWindow ×ˢ (⋃ n, base n) at hz
    rw [← iUnion_fibrewiseDisjointifiedCoordinateCell normalWindow base] at hz
    rcases Set.mem_iUnion.1 hz with ⟨n, hn⟩
    exact Set.mem_iUnion.2 ⟨n, hn⟩

/-- The full explicit physical tube has exactly the expected coordinate
image, so the reassembled set is neither enlarged nor clipped in pullback. -/
theorem image_affineExplicitFibrewisePhysicalTube_eq_coordinateCylinder
    (q : affineSheetPlaneStratum ()) (normalWindow : Set ℝ)
    (base : ℕ → Set ℝ) :
    affineExplicitProductChart q ''
        affineExplicitFibrewisePhysicalTube q normalWindow base =
      normalWindow ×ˢ (⋃ n, base n) := by
  apply Set.Subset.antisymm
  · rintro p ⟨z, hz, rfl⟩
    exact hz
  · intro p hp
    refine ⟨affineExplicitProductChartInv q p, ?_,
      affineExplicitProductChart_rightInverse q p⟩
    change affineExplicitProductChart q (affineExplicitProductChartInv q p) ∈
      normalWindow ×ˢ (⋃ n, base n)
    rwa [affineExplicitProductChart_rightInverse q p]

/-- Any measure on physical space decomposes over the exact Borel owner
family, provided the coordinate normal window and tangent candidates are
Borel. -/
theorem measure_affineExplicitFibrewisePhysicalTube_eq_tsum_cells
    (q : affineSheetPlaneStratum ()) {normalWindow : Set ℝ}
    (hwindow : MeasurableSet normalWindow)
    (base : ℕ → Set ℝ) (hbase : ∀ n, MeasurableSet (base n))
    (mu : Measure PhysicalPlane) :
    mu (affineExplicitFibrewisePhysicalTube q normalWindow base) =
      ∑' n, mu (affineExplicitFibrewisePhysicalCell q normalWindow base n) := by
  rw [← iUnion_affineExplicitFibrewisePhysicalCell_eq_tube]
  exact measure_iUnion
    (pairwiseDisjoint_affineExplicitFibrewisePhysicalCell q normalWindow base)
    (measurableSet_affineExplicitFibrewisePhysicalCell q hwindow base hbase)

end
end VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924

#print axioms VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924.affineExplicitProductChart_leftInverse
#print axioms VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924.affineExplicitProductChart_rightInverse
#print axioms VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924.measurableSet_affineExplicitFibrewisePhysicalCell
#print axioms VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924.pairwiseDisjoint_affineExplicitFibrewisePhysicalCell
#print axioms VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924.image_affineExplicitFibrewisePhysicalCell_eq_coordinateCell
#print axioms VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924.iUnion_affineExplicitFibrewisePhysicalCell_eq_tube
#print axioms VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924.image_affineExplicitFibrewisePhysicalTube_eq_coordinateCylinder
#print axioms VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924.measure_affineExplicitFibrewisePhysicalTube_eq_tsum_cells
