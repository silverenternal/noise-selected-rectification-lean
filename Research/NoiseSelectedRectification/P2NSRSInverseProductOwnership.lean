import Research.NoiseSelectedRectification.P2NSRSStratumOwnership
import Research.NoiseSelectedRectification.P1RankSelectedInverseTubeDifferential

/-!
# Literal-stratum ownership on an inverse rank-selected product ball

The local NSR-S owner condition and the differentiable IFT inverse are joined
here without adding a second tube or chart datum.  Around every literal
stratum point, an actual range--kernel product ball is selected inside the
target of the existing rank-selected chart.  On that one ball, the inverse
chart maps the zero normal-coordinate slice exactly to the literal stratum.

This is a geometric/topological result.  It does not use, or claim, a
Hausdorff area/coarea formula.
-/

namespace VPSP.P2NSRSInverseProductOwnership

open Filter Set Topology
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RankSelectedInverseTubeDifferential
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSStratumOwnership

noncomputable section

/-- The actual inverse rank-selected chart has a literal-stratum-owned local
product ball.  The normal coordinate is the frozen derivative-range residual
at the selected base point; no projection surrogate or arbitrary measurable
fibre refinement survives in the conclusion. -/
theorem exists_owned_inverseProductBall
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    ∃ r : ℝ, 0 < r ∧
      (Metric.ball (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).1 r ×ˢ
        Metric.ball (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 r) ⊆
          (rankSelectedOrthogonalProductChart data.forward
            (hclean.1.of_le (by norm_num)) x).target ∧
      ∀ q ∈
        (Metric.ball (rankSelectedOrthogonalProductChart data.forward
            (hclean.1.of_le (by norm_num)) x x).1 r ×ˢ
          Metric.ball (rankSelectedOrthogonalProductChart data.forward
            (hclean.1.of_le (by norm_num)) x x).2 r),
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm q ∈ data.stratum alpha ↔
          q.1 = derivativeRangeProjection (fderiv ℝ data.forward x)
            (data.forward x) := by
  let chart := rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  rcases exists_local_stratum_recognition data hclean howner alpha hx with
    ⟨u, hu, _hu_source, hu_recognition⟩
  have hx_source : x ∈ chart.source :=
    mem_rankSelectedOrthogonalProductChart_source data.forward
      (hclean.1.of_le (by norm_num)) x
  have hx_target : chart x ∈ chart.target := chart.map_source hx_source
  have hinverse_continuous : ContinuousAt chart.symm (chart x) :=
    chart.continuousAt_symm hx_target
  have hinverse_base : chart.symm (chart x) = x := chart.left_inv hx_source
  have hu_at_inverse : u ∈ 𝓝 (chart.symm (chart x)) := by
    rw [hinverse_base]
    exact hu
  have hpreimage : chart.symm ⁻¹' u ∈ 𝓝 (chart x) :=
    hinverse_continuous hu_at_inverse
  have htarget : chart.target ∈ 𝓝 (chart x) :=
    chart.open_target.mem_nhds hx_target
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hpreimage htarget) with
    ⟨r, hr, hball⟩
  refine ⟨r, hr, ?_, ?_⟩
  · intro q hq
    rw [ball_prod_same] at hq
    exact (hball hq).2
  · intro q hq
    rw [ball_prod_same] at hq
    have hq_all := hball hq
    have hrec := hu_recognition hq_all.1
    rw [chart.right_inv hq_all.2] at hrec
    simpa only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true] using hrec

end

end VPSP.P2NSRSInverseProductOwnership

#print axioms VPSP.P2NSRSInverseProductOwnership.exists_owned_inverseProductBall
