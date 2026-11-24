import Research.NoiseSelectedRectification.G2_2AffineSheetCoordinateSubcell20260923

/-!
# Literal normal × tangent rectangles inside affine coordinate balls

A compact Euclidean coordinate ball is not a Cartesian product.  This module
constructs a smaller, literal product of independent normal and tangent closed
balls, transported by `WithLp.toLp`, and proves its containment in the given
coordinate ball.  The construction is only coordinate-side calibration; it
contains no physical-cylinder, Gaussian-density, or allocation assertion.
-/

namespace VPSP.G2_2AffineSheetProductRectangle20260923

open Set Metric Topology MeasureTheory
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetCoordinateSubcell20260923
open VPSP.P1CleanStratumLocalGeometry VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSEuclideanInverseCOV

noncomputable section

/-- The literal coordinate rectangle of half-radius normal and tangent balls.
It is deliberately an image of a raw product under the explicit `WithLp`
Euclidean transport. -/
def normalTangentClosedRectangle
    {A T : Type*} [NormedAddCommGroup A] [NormedAddCommGroup T]
    (q0 : WithLp 2 (A × T)) (r : ℝ) : Set (WithLp 2 (A × T)) :=
  WithLp.toLp 2 ''
    (Metric.closedBall q0.fst (r / 2) ×ˢ Metric.closedBall q0.snd (r / 2))

/-- The literal half-radius product rectangle lies in its ambient Euclidean
coordinate ball.  This is a norm calculation, and does not identify the ball
itself with a product. -/
theorem normalTangentClosedRectangle_subset_closedBall
    {A T : Type*} [NormedAddCommGroup A] [NormedAddCommGroup T]
    (q0 : WithLp 2 (A × T)) (r : ℝ) :
    normalTangentClosedRectangle q0 r ⊆ Metric.closedBall q0 r := by
  rintro q ⟨p, hp, rfl⟩
  rcases hp with ⟨hp1, hp2⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  have heq : WithLp.toLp 2 p - q0 =
      WithLp.toLp 2 (p.1 - q0.fst, p.2 - q0.snd) := by
    apply WithLp.ofLp_injective
    ext <;> simp
  rw [heq]
  have hsplit : WithLp.toLp 2 (p.1 - q0.fst, p.2 - q0.snd) =
      WithLp.toLp 2 (p.1 - q0.fst, 0) +
        WithLp.toLp 2 (0, p.2 - q0.snd) := by
    apply WithLp.ofLp_injective
    ext <;> simp
  rw [hsplit]
  calc
    ‖WithLp.toLp 2 (p.1 - q0.fst, 0) + WithLp.toLp 2 (0, p.2 - q0.snd)‖ ≤
        ‖WithLp.toLp 2 (p.1 - q0.fst, 0)‖ +
          ‖WithLp.toLp 2 (0, p.2 - q0.snd)‖ := norm_add_le _ _
    _ = ‖p.1 - q0.fst‖ + ‖p.2 - q0.snd‖ := by
      rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]
    _ ≤ r / 2 + r / 2 := add_le_add
      (by simpa [dist_eq_norm] using hp1)
      (by simpa [dist_eq_norm] using hp2)
    _ = r := by ring

/-- In finite-dimensional Euclidean coordinates, the literal rectangle is
compact and hence Borel. -/
theorem isCompact_normalTangentClosedRectangle
    {A T : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T]
    (q0 : WithLp 2 (A × T)) (r : ℝ) :
    IsCompact (normalTangentClosedRectangle q0 r) := by
  unfold normalTangentClosedRectangle
  exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
    (WithLp.homeomorphProd 2 A T).symm.continuous

theorem measurableSet_normalTangentClosedRectangle
    {A T : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    [MeasurableSpace T] [BorelSpace T]
    (q0 : WithLp 2 (A × T)) (r : ℝ) :
    MeasurableSet (normalTangentClosedRectangle q0 r) :=
  (isCompact_normalTangentClosedRectangle q0 r).measurableSet


/-- Each compact affine coordinate COV ball contains an explicit compact Borel
normal×tangent rectangle.  Both factor windows have positive radius and contain
their base coordinates; the rectangle inherits target membership from its
proved containment in the original COV ball. -/
theorem exists_affineSheet_normalTangent_productRectangle
    (x : affineSheetPlaneStratum ()) :
    ∃ K : NNReal, ∃ r : ℝ, 0 < r ∧
      let q0 := euclideanRankSelectedProductCoordinate affineSheetPlaneForward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (x : VPSP.G2_2AffineSheetSkeleton20260923.Plane) (x : VPSP.G2_2AffineSheetSkeleton20260923.Plane)
      let N := Metric.closedBall q0.fst (r / 2)
      let T := Metric.closedBall q0.snd (r / 2)
      let R := normalTangentClosedRectangle q0 r
      let C := Metric.closedBall q0 r
      0 < r / 2 ∧
      q0.fst = derivativeRangeProjection (fderiv ℝ affineSheetPlaneForward (x : VPSP.G2_2AffineSheetSkeleton20260923.Plane)) affineSheetPlaneTarget ∧
      q0.fst ∈ N ∧ q0.snd ∈ T ∧
      IsCompact R ∧ MeasurableSet R ∧ R ⊆ C ∧
      R ⊆ (euclideanRankSelectedProductChart affineSheetPlaneForward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (x : VPSP.G2_2AffineSheetSkeleton20260923.Plane)).target := by
  rcases exists_affineSheet_compact_owned_euclideanCoordinateCOVCell x with
    ⟨K, r, hr, hcompact, hmeas, hLip, htarget, hlocal, hcov⟩
  refine ⟨K, r, hr, ?_⟩
  dsimp
  have hbase :
      (euclideanRankSelectedProductCoordinate affineSheetPlaneForward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (x : VPSP.G2_2AffineSheetSkeleton20260923.Plane)
        (x : VPSP.G2_2AffineSheetSkeleton20260923.Plane)).fst =
        derivativeRangeProjection (fderiv ℝ affineSheetPlaneForward
          (x : VPSP.G2_2AffineSheetSkeleton20260923.Plane)) affineSheetPlaneTarget := by
    change derivativeRangeProjection (fderiv ℝ affineSheetPlaneForward
      (x : VPSP.G2_2AffineSheetSkeleton20260923.Plane))
      (affineSheetPlaneForward (x : VPSP.G2_2AffineSheetSkeleton20260923.Plane)) = _
    exact congrArg (derivativeRangeProjection (fderiv ℝ affineSheetPlaneForward
      (x : VPSP.G2_2AffineSheetSkeleton20260923.Plane)))
      ((affineSheetPlaneForward_eq_target_iff _).mpr x.property)
  refine ⟨half_pos hr, hbase, Metric.mem_closedBall_self (le_of_lt (half_pos hr)),
    Metric.mem_closedBall_self (le_of_lt (half_pos hr)), ?_, ?_, ?_, ?_⟩
  · exact isCompact_normalTangentClosedRectangle _ _
  · exact measurableSet_normalTangentClosedRectangle _ _
  · exact normalTangentClosedRectangle_subset_closedBall _ _
  · exact (normalTangentClosedRectangle_subset_closedBall _ _).trans htarget

end
end VPSP.G2_2AffineSheetProductRectangle20260923

#print axioms VPSP.G2_2AffineSheetProductRectangle20260923.normalTangentClosedRectangle_subset_closedBall
#print axioms VPSP.G2_2AffineSheetProductRectangle20260923.exists_affineSheet_normalTangent_productRectangle
