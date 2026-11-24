import Research.NoiseSelectedRectification.N1GenericClosedGridDerivativeOscillation20260925
import Research.NoiseSelectedRectification.P2ActualWeightedRectangleDCT
import Research.NoiseSelectedRectification.P2ActualTangentSliceArea
import Research.NoiseSelectedRectification.P2NSRSEuclideanInverseRescaling

/-!
# An actual inverse rectangle inside the derivative-strengthened ball

The finite-noise Gram comparison is valid on the physical ball selected by
the derivative-strengthened closed grid.  This file refines the already
constructed actual inverse rectangle, without changing its Euclidean chart,
until its entire physical image lies in that ball.  The same refinement also
places every zero-normal slice point used by the principal-charge caller in
the ball.
-/

namespace VPSP.N1GenericStrengthenedActualRectangleContainment20260925

open Filter Topology MeasureTheory Set Metric
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSLocalEvidenceLower VPSP.P2FullRectangleRescaledDCT
open VPSP.P2ActualFullRectangleDCT VPSP.P2ActualWeightedRectangleDCT
open VPSP.P2ActualTangentSliceArea VPSP.P2NSRSEuclideanInverseRescaling
open VPSP.N1GenericClosedGridDerivativeOscillation20260925

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The existing actual weighted rectangle can be chosen so that its whole
literal inverse image is contained in the derivative-strengthened physical
ball.  The radius is refined through continuity of the same strict Euclidean
local inverse at the same base coordinate; no chart or centre is replaced. -/
theorem exists_actualRectangle_weighted_limit_inside_strengthenedRadius
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let chart := euclideanRankSelectedProductChart data.forward hf x
    ∃ r : ℝ, 0 < r ∧
      (∀ p ∈ closedBall p0.fst r ×ˢ closedBall p0.snd r,
        WithLp.toLp 2 p ∈ chart.target ∧
        Xi (WithLp.toLp 2 p) = chart.symm (WithLp.toLp 2 p) ∧
        ContDiffAt ℝ 1 Xi (WithLp.toLp 2 p)) ∧
      (∀ p ∈ closedBall p0.fst r ×ˢ closedBall p0.snd r,
        Xi (WithLp.toLp 2 p) ∈
          ball x (closedGridDerivativeStrengthenedUsableRadius data hclean.1 x)) ∧
      ∀ psi : NSRSAmbient d → ℝ, Continuous psi →
      Integrable (fun p : RawCoordinate data x =>
        (closedBall p0.snd r).indicator (fun t =>
          (actualRawMultiplier hclean prior x (p0.fst, t) *
            psi (Xi (WithLp.toLp 2 (p0.fst, t)))) *
          Real.exp (-‖fderiv ℝ (actualRawResidual data hclean x)
            (p0.fst, t) (p.1, 0)‖ ^ 2 / 2)) p.2) volume ∧
      Tendsto (fun epsilon : ℝ => ∫ p : RawCoordinate data x,
        rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
          (actualRawResidual data hclean x)
          (fun p => actualRawMultiplier hclean prior x p *
            psi (Xi (WithLp.toLp 2 p))) epsilon p)
        (𝓝[>] (0 : ℝ)) (𝓝 (actualWeightedRectangleLimit hclean prior x r psi)) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let R := closedGridDerivativeStrengthenedUsableRadius data hclean.1 x
  have hR : 0 < R := closedGridDerivativeStrengthenedUsableRadius_pos data hclean.1 x
  have hXiContinuous : ContinuousAt Xi p0 := by
    exact (hasStrictFDerivAt_euclideanRankSelectedProductCoordinateLocalInverse
      data.forward hf x).continuousAt
  obtain ⟨delta, hdelta, hmap⟩ :=
    Metric.continuousAt_iff.mp hXiContinuous R hR
  have hcap : 0 < delta / 4 := by positivity
  obtain ⟨r, hr, hrcap, hgeom, hlimit⟩ :=
    exists_actualRectangle_fullNormal_tangent_weighted_integrable_limit_le
      hclean howner prior alpha hx hcap
  refine ⟨r, hr, hgeom, ?_, hlimit⟩
  intro p hp
  have hpdeltaClosed : WithLp.toLp 2 p ∈ closedBall p0 (delta / 2) := by
    apply mem_closedBall_of_coordinate_bounds p0 (WithLp.toLp 2 p)
      (by positivity)
    · exact hp.1.trans (by linarith)
    · exact hp.2.trans (by linarith)
  have hpdelta : WithLp.toLp 2 p ∈ ball p0 delta := by
    exact mem_ball.mpr ((mem_closedBall.mp hpdeltaClosed).trans_lt (by linarith))
  have hphysical := hmap hpdelta
  have hbase : Xi p0 = x := by
    simpa only [Xi, p0, hf] using
      (euclideanLocalInverse_apply_baseCoordinate data hclean x)
  rw [hbase] at hphysical
  exact mem_ball.mpr hphysical

/-- In particular, every same-tangent zero slice belonging to the refined
rectangle satisfies the exact strengthened-radius premise of the closed
finite-noise Gram caller. -/
theorem actualZeroSlice_mem_strengthenedRadius_of_mem_refinedRectangle
    {data : NSRSFibreSkeleton d m ι}
    (hclean : HasCleanStratumCompatibility data) (x : NSRSAmbient d)
    {r : ℝ}
    (hrectangle : ∀ p ∈
      closedBall
          (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) x x).fst r ×ˢ
        closedBall
          (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) x x).snd r,
      euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x (WithLp.toLp 2 p) ∈
        ball x (closedGridDerivativeStrengthenedUsableRadius data hclean.1 x))
    (t : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (ht : t ∈ closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd r) :
    actualZeroSlice data hclean x t ∈
      ball x (closedGridDerivativeStrengthenedUsableRadius data hclean.1 x) := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  have hr : 0 ≤ r :=
    dist_nonneg.trans (mem_closedBall.mp ht)
  apply hrectangle (p0.fst, t)
  exact ⟨mem_closedBall_self hr, ht⟩

end

end VPSP.N1GenericStrengthenedActualRectangleContainment20260925

#print axioms VPSP.N1GenericStrengthenedActualRectangleContainment20260925.exists_actualRectangle_weighted_limit_inside_strengthenedRadius
#print axioms VPSP.N1GenericStrengthenedActualRectangleContainment20260925.actualZeroSlice_mem_strengthenedRadius_of_mem_refinedRectangle
