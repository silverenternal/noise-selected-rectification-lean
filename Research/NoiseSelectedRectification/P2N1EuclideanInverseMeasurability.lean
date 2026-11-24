import Research.NoiseSelectedRectification.P2NSRSEuclideanInverseCOV

/-!
# Measurability on an owned Euclidean inverse cell

The square change-of-variables node supplies a compact Euclidean cell on
which the strict inverse is Lipschitz.  This small N1 middleware records the
analytic consequence needed before one can transport an integrable normal
coordinate density through that *same* inverse: the inverse is strongly
almost-everywhere measurable for the cell-restricted Euclidean volume.

It makes no coarea assertion and identifies no ambient determinant with a
fixed-level Hausdorff density.
-/

namespace VPSP.P2N1EuclideanInverseMeasurability

open MeasureTheory Set
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSEuclideanInverseCOV

noncomputable section

/-- One literal stratum point has a compact Borel Euclidean inverse cell for
which the strict inverse is strongly a.e.-measurable with respect to the
restriction of Euclidean volume to that cell.  The cell is exactly the one
already used by the genuine ambient square COV theorem. -/
theorem exists_compact_owned_euclideanLocalInverse_aestronglyMeasurableCell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d) :
    ∃ K : NNReal, ∃ r : ℝ, 0 < r ∧
      let q0 := euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x
      let C := Metric.closedBall q0 r
      IsCompact C ∧ MeasurableSet C ∧
      LipschitzOnWith K
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x) C ∧
      AEStronglyMeasurable
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x)
        ((volume : Measure (WithLp 2
          ((fderiv ℝ data.forward x).toLinearMap.range ×
            (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))).restrict C) := by
  rcases exists_compact_owned_euclideanLocalInverseCOVCell
      data hclean howner alpha hx target_to_ambient with
    ⟨K, r, hr, hcompact, hmeas, hlip, -, -, -⟩
  refine ⟨K, r, hr, hcompact, hmeas, hlip, ?_⟩
  exact hlip.continuousOn.aestronglyMeasurable hmeas

end

end VPSP.P2N1EuclideanInverseMeasurability

#print axioms VPSP.P2N1EuclideanInverseMeasurability.exists_compact_owned_euclideanLocalInverse_aestronglyMeasurableCell
