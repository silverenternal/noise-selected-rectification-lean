import Research.NoiseSelectedRectification.G2_2AffineSheetCanonicalCOVCell20260923
import Research.NoiseSelectedRectification.P2NSRSCanonicalPhysicalRegion

namespace VPSP.G2_2AffineSheetCanonicalNonescapeBridge20260923
open Set
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSCanonicalPhysicalRegion
noncomputable section

abbrev Plane := NSRSAmbient 2

/-- A uniform reciprocal-grid certificate puts every point within the common
metric radius of the sheet into the actual selected canonical region. -/
theorem mem_canonicalPhysicalRegion_of_dist_lt_grid
    (q : affineSheetPlaneStratum ()) (n : ℕ)
    (hgrid : IsReciprocalGridCanonicalOwnedCOVCell affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility () q n)
    {z : Plane}
    (hz : dist z (q : Plane) < 1 / ((n : ℝ) + 1)) :
    z ∈ canonicalPhysicalRegion affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership := by
  refine Set.mem_iUnion.2 ⟨(), ?_⟩
  refine Set.mem_iUnion.2 ⟨q, ?_⟩
  change dist z (q : Plane) <
    1 / ((reciprocalGridCanonicalOwnedCOVCellIndex affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership () q : ℝ) + 1)
  have hle := reciprocalGridCanonicalOwnedCOVCellIndex_le_of_certificate
    affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership () q n hgrid
  have hden : (reciprocalGridCanonicalOwnedCOVCellIndex affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership () q : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ hle
  exact lt_of_lt_of_le hz (one_div_le_one_div_of_le (by positivity) hden)

/-- This is the exact composition interface: a uniform grid certificate and a
residual-to-sheet capture statement imply canonical near-level nonescape. -/
theorem hasCanonicalNearLevelNonescape_of_uniform_grid_and_residual_capture
    (n : ℕ)
    (hgrid : ∀ q : affineSheetPlaneStratum (),
      IsReciprocalGridCanonicalOwnedCOVCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility () q n)
    (level : ℝ) (hlevel : 0 < level)
    (hcapture : ∀ z : Plane,
      ‖affineSheetNSRSSkeleton.residual z‖ < level →
        ∃ q : affineSheetPlaneStratum (),
          dist z (q : Plane) < 1 / ((n : ℝ) + 1)) :
    HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership := by
  refine ⟨level, hlevel, ?_⟩
  intro z hz
  obtain ⟨q, hq⟩ := hcapture z hz
  exact mem_canonicalPhysicalRegion_of_dist_lt_grid q n (hgrid q) hq

/-- The actual affine residual controls distance to its horizontal-sheet
projection, with the explicit existing `sqrt 2` Euclidean/product transport
constant. -/
theorem affineSheet_residual_capture_by_horizontal_projection
    (r : ℝ) (hr : 0 < r) (z : Plane)
    (hz : ‖affineSheetNSRSSkeleton.residual z‖ < r / Real.sqrt 2) :
    ∃ q : affineSheetPlaneStratum (), dist z (q : Plane) < r := by
  let v := (planeToPair z).2
  let q0 : Plane := pairToPlane ((planeToPair z).1, 0)
  have hq0 : q0 ∈ affineSheetPlaneStratum () := by
    change (planeToPair q0).2 = 0
    simp [q0, planeToPair_pairToPlane]
  refine ⟨⟨q0, hq0⟩, ?_⟩
  have hdiff : z - q0 = pairToPlane (0, v) := by
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    ext i
    fin_cases i <;> simp [q0, v, planeToPair, pairToPlane]
  rw [dist_eq_norm, hdiff]
  have hline_zero : scalarToLine 0 = (0 : VPSP.G2_2AffineSheetSkeleton20260923.Line) := by
    apply (EuclideanSpace.equiv (Fin 1) ℝ).injective
    ext i
    fin_cases i
    simp [scalarToLine]
  have hcoord : |v| ≤ ‖affineSheetNSRSSkeleton.residual z‖ := by
    dsimp [v]
    change |(planeToPair z).2| ≤ ‖affineSheetPlaneForward z - affineSheetPlaneTarget‖
    simp only [affineSheetPlaneForward, affineSheetPlaneTarget]
    rw [hline_zero, sub_zero]
    change |(planeToPair z).2| ≤ ‖scalarToLine (planeToPair z).2‖
    calc
      |(planeToPair z).2| = |lineToScalar (scalarToLine (planeToPair z).2)| := by
        rw [lineToScalar_scalarToLine]
      _ ≤ ‖scalarToLine (planeToPair z).2‖ := by
        change ‖(scalarToLine (planeToPair z).2).ofLp 0‖ ≤
          ‖scalarToLine (planeToPair z).2‖
        exact PiLp.norm_apply_le _ _
  have hroot : 0 < Real.sqrt 2 := by positivity
  have hbound : ‖pairToPlane (0, v)‖ ≤ Real.sqrt 2 * |v| := by
    calc
      ‖pairToPlane (0, v)‖ ≤ Real.sqrt 2 * ‖(0, v)‖ :=
        norm_pairToPlane_le_sqrt_two_prod_norm _
      _ = Real.sqrt 2 * |v| := by simp [Prod.norm_def]
  calc
    ‖pairToPlane (0, v)‖ ≤ Real.sqrt 2 * |v| := hbound
    _ ≤ Real.sqrt 2 * ‖affineSheetNSRSSkeleton.residual z‖ :=
      mul_le_mul_of_nonneg_left hcoord hroot.le
    _ < Real.sqrt 2 * (r / Real.sqrt 2) := mul_lt_mul_of_pos_left hz hroot
    _ = r := by field_simp

/-- A fixed reciprocal-grid cell certificate across the affine sheet supplies
canonical near-level nonescape at the explicit level
`1 / ((n+1) * sqrt 2)`.  The remaining unproved input is precisely the
uniform grid certificate; residual capture is now discharged concretely. -/
theorem affineSheet_hasCanonicalNearLevelNonescape_of_uniform_grid
    (n : ℕ)
    (hgrid : ∀ q : affineSheetPlaneStratum (),
      IsReciprocalGridCanonicalOwnedCOVCell affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility () q n) :
    HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership := by
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  apply hasCanonicalNearLevelNonescape_of_uniform_grid_and_residual_capture n hgrid
    (r / Real.sqrt 2)
  · exact div_pos hr (by positivity)
  · intro z hz
    exact affineSheet_residual_capture_by_horizontal_projection r hr z hz

end
#print axioms VPSP.G2_2AffineSheetCanonicalNonescapeBridge20260923.mem_canonicalPhysicalRegion_of_dist_lt_grid
#print axioms VPSP.G2_2AffineSheetCanonicalNonescapeBridge20260923.hasCanonicalNearLevelNonescape_of_uniform_grid_and_residual_capture
#print axioms VPSP.G2_2AffineSheetCanonicalNonescapeBridge20260923.affineSheet_residual_capture_by_horizontal_projection
#print axioms VPSP.G2_2AffineSheetCanonicalNonescapeBridge20260923.affineSheet_hasCanonicalNearLevelNonescape_of_uniform_grid

end VPSP.G2_2AffineSheetCanonicalNonescapeBridge20260923
