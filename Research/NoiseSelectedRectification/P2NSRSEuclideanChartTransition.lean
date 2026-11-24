import Research.NoiseSelectedRectification.P2NSRSEuclideanProductOwnership

/-!
# Physical-overlap transitions for NSR-S Euclidean inverse charts

Two rank-selected charts at different centres have dependent coordinate
spaces.  They nevertheless have the ordinary atlas transition obtained by
going through their common ambient space.  This file records exactly that
topological compatibility and nothing stronger: the transition domain is the
actual physical overlap of the two partial charts.

In particular, this does not identify normal coordinate spaces, preserve a
zero normal slice, give a common coordinate ball, or produce a saturated
physical allocation.
-/

namespace VPSP.P2NSRSEuclideanChartTransition

open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSEuclideanProductCoordinate

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The coordinate transition from the Euclidean rank-selected chart at `x`
to that at `y`, restricted exactly where the physical inverse of the first
chart lies in the source of the second chart. -/
noncomputable def euclideanRankSelectedChartTransition
    (f : E → F) (hf : ContDiff ℝ 1 f) (x y : E) :
    OpenPartialHomeomorph
      (WithLp 2 ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker))
      (WithLp 2 ((fderiv ℝ f y).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f y) y).toLinearMap.ker)) :=
  (euclideanRankSelectedProductChart f hf x).symm.trans
    (euclideanRankSelectedProductChart f hf y)

omit [FiniteDimensional ℝ F] in
/-- The transition source is precisely the first chart target restricted by
the physical source of the second chart. -/
theorem euclideanRankSelectedChartTransition_source
    (f : E → F) (hf : ContDiff ℝ 1 f) (x y : E) :
    (euclideanRankSelectedChartTransition f hf x y).source =
      (euclideanRankSelectedProductChart f hf x).target ∩
        (euclideanRankSelectedProductChart f hf x).symm ⁻¹'
          (euclideanRankSelectedProductChart f hf y).source := by
  exact OpenPartialHomeomorph.trans_source _ _

omit [FiniteDimensional ℝ F] in
/-- Every coordinate in the transition source has a physical representative
in the source of the second chart. -/
theorem euclideanRankSelectedChartTransition_physical_mem_source
    (f : E → F) (hf : ContDiff ℝ 1 f) (x y : E)
    {q : WithLp 2 ((fderiv ℝ f x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)}
    (hq : q ∈ (euclideanRankSelectedChartTransition f hf x y).source) :
    (euclideanRankSelectedProductChart f hf x).symm q ∈
      (euclideanRankSelectedProductChart f hf y).source := by
  rw [euclideanRankSelectedChartTransition_source] at hq
  exact hq.2

omit [FiniteDimensional ℝ F] in
/-- On its actual overlap domain, converting a coordinate to the second
chart and then inverting returns the same ambient point as the first chart
inverse.  This is the available ambient-overlap compatibility. -/
theorem euclideanRankSelectedChartTransition_inverse_apply
    (f : E → F) (hf : ContDiff ℝ 1 f) (x y : E)
    {q : WithLp 2 ((fderiv ℝ f x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)}
    (hq : q ∈ (euclideanRankSelectedChartTransition f hf x y).source) :
    (euclideanRankSelectedProductChart f hf y).symm
      (euclideanRankSelectedChartTransition f hf x y q) =
      (euclideanRankSelectedProductChart f hf x).symm q := by
  have hphysical := euclideanRankSelectedChartTransition_physical_mem_source f hf x y hq
  exact (euclideanRankSelectedProductChart f hf y).left_inv hphysical

end

end VPSP.P2NSRSEuclideanChartTransition

#print axioms VPSP.P2NSRSEuclideanChartTransition.euclideanRankSelectedChartTransition
#print axioms VPSP.P2NSRSEuclideanChartTransition.euclideanRankSelectedChartTransition_source
#print axioms VPSP.P2NSRSEuclideanChartTransition.euclideanRankSelectedChartTransition_physical_mem_source
#print axioms VPSP.P2NSRSEuclideanChartTransition.euclideanRankSelectedChartTransition_inverse_apply
