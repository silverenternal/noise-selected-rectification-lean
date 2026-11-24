import Research.NoiseSelectedRectification.G2_2AffineActualTangentUnitArea20260924

/-!
# Exact affine actual-tangent Jacobian

For the literal affine-sheet residual, the projected residual derivative is
constant.  Consequently, wherever the selected Euclidean local inverse has
the genuine inverse differential identity, its tangent block is exactly the
subtype inclusion of the frozen derivative kernel.  This computes the
`normalGramFactor` of the actual tangent map itself; it does not reuse the
different normal-restriction Gram calculation.
-/

namespace VPSP.G2_2AffineActualTangentJacobian20260924

open Filter Topology Set Metric MeasureTheory
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSEuclideanInverseDifferential
open VPSP.P2ActualFullRectangleDCT VPSP.P2ActualInverseTangentJacobian
open VPSP.P2ActualTangentSliceArea
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineActualTangentUnitArea20260924

noncomputable section
set_option maxHeartbeats 1600000

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The derivative of the literal affine projected residual is independent
of the evaluation point.  The centre `x` is retained because it selects the
range projection and hence the exact tangent subtype used downstream. -/
theorem fderiv_affineSheet_derivativeRangeResidual_eq_base
    (x z : Plane) :
    fderiv ℝ (derivativeRangeResidual affineSheetPlaneForward x) z =
      fderiv ℝ (derivativeRangeResidual affineSheetPlaneForward x) x := by
  let P := derivativeRangeProjection (fderiv ℝ affineSheetPlaneForward x)
  have hAt (y : Plane) : HasFDerivAt
      (derivativeRangeResidual affineSheetPlaneForward x)
      (P.comp affineSheetPlaneForwardLinear) y := by
    exact P.hasFDerivAt.comp y (hasFDerivAt_affineSheetPlaneForward y)
  exact (hAt z).fderiv.trans (hAt x).fderiv.symm

/-- At every point, the derivative of the exact affine Euclidean product
coordinate sends a frozen tangent vector to the literal pure tangent block.
This is the small linear-map identity from which the Jacobian computation
follows. -/
theorem fderiv_affineSheet_euclideanCoordinate_apply_tangent
    (x z : Plane)
    (k : (fderiv ℝ
      (derivativeRangeResidual affineSheetPlaneForward x) x).toLinearMap.ker) :
    fderiv ℝ (euclideanRankSelectedProductCoordinate affineSheetPlaneForward
      (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x) z
      (k : Plane) =
        euclideanProductInr
          ((fderiv ℝ affineSheetPlaneForward x).toLinearMap.range)
          ((fderiv ℝ
            (derivativeRangeResidual affineSheetPlaneForward x) x).toLinearMap.ker) k := by
  rw [fderiv_euclideanRankSelectedProductCoordinate]
  rw [fderiv_affineSheet_derivativeRangeResidual_eq_base x z]
  change (WithLp.prodContinuousLinearEquiv 2 ℝ
      ((fderiv ℝ affineSheetPlaneForward x).toLinearMap.range)
      ((fderiv ℝ
        (derivativeRangeResidual affineSheetPlaneForward x) x).toLinearMap.ker)).symm
      (orthogonalSubmersionChartDerivative
        (fderiv ℝ (derivativeRangeResidual affineSheetPlaneForward x) x)
        (k : Plane)) = _
  rw [orthogonalSubmersionChartDerivative_apply_tangent]
  rfl

/-- Minimal middleware: a left-inverse differential for the exact affine
coordinate forces the actual inverse tangent map to be the isometric subtype
inclusion.  The point `p`, centre `x`, coordinate map, and derivative kernel
are unchanged on both sides. -/
theorem affineSheet_actualTangentMap_eq_subtypeL_of_leftInverse
    (x : Plane) (p : RawCoordinate affineSheetNSRSSkeleton x)
    (hleft :
      (fderiv ℝ
        (euclideanRankSelectedProductCoordinateLocalInverse affineSheetPlaneForward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x)
        (WithLp.toLp 2 p)).comp
        (fderiv ℝ
          (euclideanRankSelectedProductCoordinate affineSheetPlaneForward
            (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x)
          (euclideanRankSelectedProductCoordinateLocalInverse affineSheetPlaneForward
            (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x
            (WithLp.toLp 2 p))) = ContinuousLinearMap.id ℝ Plane) :
    actualTangentMap affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility x p =
        (fderiv ℝ
          (derivativeRangeResidual affineSheetPlaneForward x) x).toLinearMap.ker.subtypeL := by
  apply ContinuousLinearMap.ext
  intro k
  have happly := congrArg
    (fun T : Plane →L[ℝ] Plane => T (k : Plane)) hleft
  change
    fderiv ℝ
      (euclideanRankSelectedProductCoordinateLocalInverse affineSheetPlaneForward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x)
      (WithLp.toLp 2 p)
      (euclideanProductInr
        ((fderiv ℝ affineSheetPlaneForward x).toLinearMap.range)
        ((fderiv ℝ
          (derivativeRangeResidual affineSheetPlaneForward x) x).toLinearMap.ker) k) =
      (k : Plane)
  rw [← fderiv_affineSheet_euclideanCoordinate_apply_tangent x
    (euclideanRankSelectedProductCoordinateLocalInverse affineSheetPlaneForward
      (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x
      (WithLp.toLp 2 p)) k]
  simpa [ContinuousLinearMap.comp_apply] using happly

/-- Exact Gram consequence of the preceding literal map identity. -/
theorem affineSheet_actualTangentMap_normalGram_eq_one_of_leftInverse
    (x : Plane) (p : RawCoordinate affineSheetNSRSSkeleton x)
    (hleft :
      (fderiv ℝ
        (euclideanRankSelectedProductCoordinateLocalInverse affineSheetPlaneForward
          (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x)
        (WithLp.toLp 2 p)).comp
        (fderiv ℝ
          (euclideanRankSelectedProductCoordinate affineSheetPlaneForward
            (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x)
          (euclideanRankSelectedProductCoordinateLocalInverse affineSheetPlaneForward
            (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x
            (WithLp.toLp 2 p))) = ContinuousLinearMap.id ℝ Plane) :
    normalGramFactor (actualTangentMap affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility x p) = 1 := by
  rw [affineSheet_actualTangentMap_eq_subtypeL_of_leftInverse x p hleft]
  change ((fderiv ℝ
    (derivativeRangeResidual affineSheetPlaneForward x) x).toLinearMap.ker.subtype).normDet = 1
  exact LinearMap.normDet_subtype _

/-- A positive closed tangent ball carries the unit Jacobian for the literal
`actualTangentMap`.  The ball is obtained from the owned differential ball of
the same strict Euclidean inverse, then restricted only in the tangent block;
the normal coordinate remains exactly the selected centre coordinate. -/
theorem exists_affineSheet_actualTangent_normalGram_eq_one_on_closedBall
    (x : affineSheetPlaneStratum ()) :
    let p0 := euclideanRankSelectedProductCoordinate affineSheetPlaneForward
      (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
      (x : Plane) (x : Plane)
    ∃ r > 0, ∀ t ∈ closedBall p0.snd r,
      normalGramFactor (actualTangentMap affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (x : Plane) (p0.fst, t)) = 1 := by
  let hf : ContDiff ℝ 1 affineSheetPlaneForward :=
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)
  let p0 := euclideanRankSelectedProductCoordinate affineSheetPlaneForward hf
    (x : Plane) (x : Plane)
  obtain ⟨R, hR, _htarget, hdiff⟩ :=
    exists_owned_euclideanLocalInverseDifferentialBall
      affineSheetNSRSSkeleton affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership () x.property
      (canonicalTargetToAmbient affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility (x : Plane))
  refine ⟨R / 2, half_pos hR, ?_⟩
  intro t ht
  let q := WithLp.toLp 2 (p0.fst, t)
  have heq : q - p0 = WithLp.toLp 2 (0, t - p0.snd) := by
    apply WithLp.ofLp_injective
    ext <;> simp [q]
  have hq : q ∈ ball p0 R := by
    rw [mem_ball, dist_eq_norm, heq, WithLp.norm_toLp_snd]
    have ht' : dist t p0.snd ≤ R / 2 := mem_closedBall.mp ht
    rw [dist_eq_norm] at ht'
    exact lt_of_le_of_lt ht' (half_lt_self hR)
  have hleft := (hdiff q hq).2.2.1
  exact affineSheet_actualTangentMap_normalGram_eq_one_of_leftInverse
    (x : Plane) (p0.fst, t) hleft

/-- Unconditional affine local area producer.  It intersects the exact unit
actual-tangent ball with the already-certified area-formula ball, so every
Borel subcell has source volume equal to ambient `H¹` of the image under the
same `actualZeroSlice` map. -/
theorem exists_local_affineActualZeroSlice_volume_eq_H1
    (x : affineSheetPlaneStratum ()) :
    let p0 := euclideanRankSelectedProductCoordinate affineSheetPlaneForward
      (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
      (x : Plane) (x : Plane)
    ∃ r > 0, ∀ cell ⊆ closedBall p0.snd r, MeasurableSet cell →
      volume cell = Measure.euclideanHausdorffMeasure 1
        (actualZeroSlice affineSheetNSRSSkeleton
          affineSheetNSRSSkeleton_hasCleanStratumCompatibility (x : Plane) '' cell) := by
  dsimp only
  obtain ⟨rA, hrA, harea⟩ :=
    exists_local_affineActualZeroSlice_volume_eq_H1_of_unitJacobian x
  obtain ⟨rJ, hrJ, hunit⟩ :=
    exists_affineSheet_actualTangent_normalGram_eq_one_on_closedBall x
  refine ⟨min rA rJ, lt_min hrA hrJ, ?_⟩
  intro cell hcell hmeas
  apply harea cell (hcell.trans (closedBall_subset_closedBall (min_le_left _ _))) hmeas
  intro t ht
  exact hunit t (closedBall_subset_closedBall (min_le_right _ _) (hcell ht))

end
end VPSP.G2_2AffineActualTangentJacobian20260924

#print axioms VPSP.G2_2AffineActualTangentJacobian20260924.fderiv_affineSheet_derivativeRangeResidual_eq_base
#print axioms VPSP.G2_2AffineActualTangentJacobian20260924.fderiv_affineSheet_euclideanCoordinate_apply_tangent
#print axioms VPSP.G2_2AffineActualTangentJacobian20260924.affineSheet_actualTangentMap_eq_subtypeL_of_leftInverse
#print axioms VPSP.G2_2AffineActualTangentJacobian20260924.affineSheet_actualTangentMap_normalGram_eq_one_of_leftInverse
#print axioms VPSP.G2_2AffineActualTangentJacobian20260924.exists_affineSheet_actualTangent_normalGram_eq_one_on_closedBall
#print axioms VPSP.G2_2AffineActualTangentJacobian20260924.exists_local_affineActualZeroSlice_volume_eq_H1
