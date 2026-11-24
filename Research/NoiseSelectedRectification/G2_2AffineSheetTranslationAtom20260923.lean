import Research.NoiseSelectedRectification.G2_2AffineSheetSkeleton20260923

/-!
# Translation-equivariant affine-sheet geometry

The canonical reciprocal-grid selector is built from a general local inverse
construction and its selected chart sources carry no stated translation
naturality.  This module proves the unconditional geometric atom available
for the affine calibration: horizontal translations preserve the literal
residual, the literal fibre, its constant derivative, and every ambient metric
ball.  Thus a future proof that the *selected* rank-chart source at one point
transports under these translations immediately yields a uniform grid index;
that selector-naturality premise is deliberately not inserted here.
-/

namespace VPSP.G2_2AffineSheetTranslationAtom20260923

open Set Metric
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2AffineSheetGeometry

noncomputable section

abbrev Plane := NSRSAmbient 2
abbrev Line := NSRSAmbient 1

/-- Translation along the literal horizontal affine sheet. -/
def affineSheetHorizontalTranslation (a : ℝ) (x : Plane) : Plane :=
  x + pairToPlane (a, 0)

/-- Coordinate transport preserves addition, proved from its displayed linear
map rather than from an implicit product identification. -/
theorem planeToPair_add (x y : Plane) :
    planeToPair (x + y) = planeToPair x + planeToPair y := by
  rw [← planeToPairLinear_apply, map_add, planeToPairLinear_apply,
    planeToPairLinear_apply]

/-- Horizontal translation has the expected product-coordinate formula. -/
theorem planeToPair_affineSheetHorizontalTranslation (a : ℝ) (x : Plane) :
    planeToPair (affineSheetHorizontalTranslation a x) =
      ((planeToPair x).1 + a, (planeToPair x).2) := by
  simp only [affineSheetHorizontalTranslation, planeToPair_add,
    planeToPair_pairToPlane]
  apply Prod.ext <;> simp

/-- The actual affine residual is invariant under every horizontal
translation. -/
theorem affineSheetPlaneForward_horizontalTranslation (a : ℝ) (x : Plane) :
    affineSheetPlaneForward (affineSheetHorizontalTranslation a x) =
      affineSheetPlaneForward x := by
  simp [affineSheetPlaneForward, affineSheetForward,
    planeToPair_affineSheetHorizontalTranslation]

/-- The exact zero fibre, rather than a proxy chart fibre, is invariant under
horizontal translation. -/
theorem mem_affineSheetPlaneStratum_horizontalTranslation_iff
    (a : ℝ) (x : Plane) :
    affineSheetHorizontalTranslation a x ∈ affineSheetPlaneStratum () ↔
      x ∈ affineSheetPlaneStratum () := by
  change (planeToPair (affineSheetHorizontalTranslation a x)).2 = 0 ↔
    (planeToPair x).2 = 0
  rw [planeToPair_affineSheetHorizontalTranslation]

/-- The derived derivative is literally independent of the affine-sheet base
point. -/
theorem fderiv_affineSheetPlaneForward_eq_of_points (x y : Plane) :
    fderiv ℝ affineSheetPlaneForward x = fderiv ℝ affineSheetPlaneForward y := by
  rw [fderiv_affineSheetPlaneForward, fderiv_affineSheetPlaneForward]

/-- Every translated metric ball is exactly the corresponding ball around the
translated centre.  This is the metric part of a possible uniform source-cell
transport. -/
theorem affineSheetHorizontalTranslation_ball (a r : ℝ) (x : Plane) :
    affineSheetHorizontalTranslation a '' Metric.ball x r =
      Metric.ball (affineSheetHorizontalTranslation a x) r := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa [affineSheetHorizontalTranslation, dist_eq_norm,
      add_sub_add_right_eq_sub, add_comm] using hw
  · intro hz
    refine ⟨z - pairToPlane (a, 0), ?_, ?_⟩
    · simpa [affineSheetHorizontalTranslation, dist_eq_norm,
        sub_add_cancel, sub_sub, add_sub_add_right_eq_sub, add_comm] using hz
    · simp [affineSheetHorizontalTranslation]

/-- The affine residual itself gives a global horizontal-sheet projection. -/
def affineSheetHorizontalProjection (x : Plane) : Plane :=
  pairToPlane ((planeToPair x).1, 0)

/-- This projection lands on the literal stratum. -/
theorem affineSheetHorizontalProjection_mem_stratum (x : Plane) :
    affineSheetHorizontalProjection x ∈ affineSheetPlaneStratum () := by
  change (planeToPair (affineSheetHorizontalProjection x)).2 = 0
  unfold affineSheetHorizontalProjection
  rw [planeToPair_pairToPlane]

/-- Horizontal projection commutes exactly with horizontal translations. -/
theorem affineSheetHorizontalProjection_translation (a : ℝ) (x : Plane) :
    affineSheetHorizontalProjection (affineSheetHorizontalTranslation a x) =
      affineSheetHorizontalTranslation a (affineSheetHorizontalProjection x) := by
  have hpair_add (u v : ℝ × ℝ) : pairToPlane (u + v) = pairToPlane u + pairToPlane v := by
    rw [← pairToPlaneLinear_apply, map_add, pairToPlaneLinear_apply,
      pairToPlaneLinear_apply]
  unfold affineSheetHorizontalProjection affineSheetHorizontalTranslation
  rw [planeToPair_add, planeToPair_pairToPlane]
  rw [← hpair_add]
  congr 1
  apply Prod.ext <;> simp

end
end VPSP.G2_2AffineSheetTranslationAtom20260923

#print axioms VPSP.G2_2AffineSheetTranslationAtom20260923.affineSheetPlaneForward_horizontalTranslation
#print axioms VPSP.G2_2AffineSheetTranslationAtom20260923.mem_affineSheetPlaneStratum_horizontalTranslation_iff
#print axioms VPSP.G2_2AffineSheetTranslationAtom20260923.fderiv_affineSheetPlaneForward_eq_of_points
#print axioms VPSP.G2_2AffineSheetTranslationAtom20260923.affineSheetHorizontalTranslation_ball
#print axioms VPSP.G2_2AffineSheetTranslationAtom20260923.affineSheetHorizontalProjection_translation
