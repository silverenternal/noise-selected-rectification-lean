import Research.NoiseSelectedRectification.P2NSRSStratumOwnership
import Research.NoiseSelectedRectification.P1RankSelectedProductChartRegularity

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
open scoped NNReal
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RankSelectedInverseTubeDifferential
open VPSP.P1RankSelectedProductCoV
open VPSP.P1RankSelectedProductChartRegularity
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSStratumOwnership

noncomputable section

/-- The two pointwise facts needed by downstream fixed-level and frozen-kernel
arguments are kept together: the actual ambientized chart determinant is
nonzero and the literal inverse chart is `C¹` at the same coordinate point.
This is derived evidence, not a chart regularity field supplied to NSR-S. -/
def HasOwnedInverseProductRegularity
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d)
    (q : ((fderiv ℝ data.forward x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) : Prop :=
  (fderiv ℝ
    (ambientizedRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x target_to_ambient)
    ((rankSelectedOrthogonalProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).symm q)).det ≠ 0 ∧
    ContDiffAt ℝ 1
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).symm q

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

/-- The literal-stratum-owned inverse product ball can be shrunk so that the
*same* inverse IFT chart is `C¹` at every target point in the ball.  The
regularity is derived from the actual ambientized chart determinant at the
corresponding source point, rather than extrapolated from the base-point IFT
derivative.  This is the pointwise-regularity half required before a
tangential metric-Jacobian field can be assembled; no area formula is used.
-/
theorem exists_owned_c1_inverseProductBall
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d) :
    ∃ r : ℝ, 0 < r ∧
      (Metric.ball (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).1 r ×ˢ
        Metric.ball (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 r) ⊆
          (rankSelectedOrthogonalProductChart data.forward
            (hclean.1.of_le (by norm_num)) x).target ∧
      (∀ q ∈
        (Metric.ball (rankSelectedOrthogonalProductChart data.forward
            (hclean.1.of_le (by norm_num)) x x).1 r ×ˢ
          Metric.ball (rankSelectedOrthogonalProductChart data.forward
            (hclean.1.of_le (by norm_num)) x x).2 r),
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm q ∈ data.stratum alpha ↔
          q.1 = derivativeRangeProjection (fderiv ℝ data.forward x)
            (data.forward x)) ∧
      ∀ q ∈
        (Metric.ball (rankSelectedOrthogonalProductChart data.forward
            (hclean.1.of_le (by norm_num)) x x).1 r ×ˢ
          Metric.ball (rankSelectedOrthogonalProductChart data.forward
            (hclean.1.of_le (by norm_num)) x x).2 r),
        HasOwnedInverseProductRegularity data hclean x target_to_ambient q := by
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
  have hrecognition_preimage : chart.symm ⁻¹' u ∈ 𝓝 (chart x) :=
    hinverse_continuous hu_at_inverse
  have hdet_source :
      {z | (fderiv ℝ
        (ambientizedRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x target_to_ambient) z).det ≠ 0} ∈ 𝓝 x :=
    eventually_det_fderiv_ambientizedRankSelectedProductChart_ne_zero data.forward
      (hclean.1.of_le (by norm_num)) x target_to_ambient
  have hdet_at_inverse :
      {z | (fderiv ℝ
        (ambientizedRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x target_to_ambient) z).det ≠ 0} ∈
        𝓝 (chart.symm (chart x)) := by
    rw [hinverse_base]
    exact hdet_source
  have hdet_preimage : chart.symm ⁻¹'
      {z | (fderiv ℝ
        (ambientizedRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x target_to_ambient) z).det ≠ 0} ∈
        𝓝 (chart x) := hinverse_continuous hdet_at_inverse
  have htarget : chart.target ∈ 𝓝 (chart x) :=
    chart.open_target.mem_nhds hx_target
  rcases Metric.mem_nhds_iff.mp
      (Filter.inter_mem (Filter.inter_mem hrecognition_preimage hdet_preimage) htarget) with
    ⟨r, hr, hball⟩
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · intro q hq
    rw [ball_prod_same] at hq
    exact (hball hq).2
  · intro q hq
    rw [ball_prod_same] at hq
    have hq_all := hball hq
    have hrec := hu_recognition hq_all.1.1
    rw [chart.right_inv hq_all.2] at hrec
    simpa only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true] using hrec
  · intro q hq
    rw [ball_prod_same] at hq
    have hq_all := hball hq
    exact ⟨hq_all.1.2,
      contDiffAt_rankSelectedOrthogonalProductChart_symm_of_ambientDet_ne_zero
        data.forward (hclean.1.of_le (by norm_num)) x target_to_ambient q hq_all.2 hq_all.1.2⟩

/-- The local inverse product coordinates can be made simultaneously compact,
Borel, Lipschitz, chart-valid, and literally stratum-owned.  This is the
maximal local package available before applying a nonlinear Hausdorff coarea
theorem: every geometric, topological, and ordinary Borel hypothesis is
derived from the residual and its existing IFT chart; the missing conclusion
is only the coarea disintegration itself. -/
theorem exists_compact_lipschitz_owned_inverseProductSubcell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    [MeasurableSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [BorelSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [MeasurableSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    [BorelSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)] :
    ∃ K : ℝ≥0, ∃ rho : ℝ, 0 < rho ∧
      (Metric.closedBall (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).1 rho ×ˢ
        Metric.closedBall (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 rho) ⊆
          (rankSelectedOrthogonalProductChart data.forward
            (hclean.1.of_le (by norm_num)) x).target ∧
      IsCompact
        (Metric.closedBall (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).1 rho ×ˢ
          Metric.closedBall (rankSelectedOrthogonalProductChart data.forward
            (hclean.1.of_le (by norm_num)) x x).2 rho) ∧
      MeasurableSet
        (Metric.closedBall (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).1 rho ×ˢ
          Metric.closedBall (rankSelectedOrthogonalProductChart data.forward
            (hclean.1.of_le (by norm_num)) x x).2 rho) ∧
      LipschitzOnWith K (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).symm
        (Metric.closedBall (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).1 rho ×ˢ
          Metric.closedBall (rankSelectedOrthogonalProductChart data.forward
            (hclean.1.of_le (by norm_num)) x x).2 rho) ∧
      ∀ q ∈
        (Metric.closedBall (rankSelectedOrthogonalProductChart data.forward
            (hclean.1.of_le (by norm_num)) x x).1 rho ×ˢ
          Metric.closedBall (rankSelectedOrthogonalProductChart data.forward
            (hclean.1.of_le (by norm_num)) x x).2 rho),
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm q ∈ data.stratum alpha ↔
          q.1 = derivativeRangeProjection (fderiv ℝ data.forward x)
            (data.forward x) := by
  rcases exists_owned_inverseProductBall data hclean howner alpha hx with
    ⟨r_owner, hr_owner, _htarget_owner, hslice_owner⟩
  rcases exists_compact_lipschitz_rankSelectedOrthogonalProductChart_symm_subcell
      data.forward (hclean.1.of_le (by norm_num)) x with
    ⟨K, rho_lip, hrho_lip, htarget_lip, _hcompact_lip, _hmeas_lip, hlip⟩
  let rho : ℝ := min (rho_lip / 2) (r_owner / 2)
  have hrho : 0 < rho := by
    dsimp [rho]
    exact lt_min (by linarith) (by linarith)
  have hrho_le_lip : rho ≤ rho_lip := by
    exact (min_le_left _ _).trans (by linarith)
  have hrho_lt_owner : rho < r_owner := by
    exact (min_le_right _ _).trans_lt (by linarith)
  have hsub_lip :
      (Metric.closedBall (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).1 rho ×ˢ
        Metric.closedBall (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 rho) ⊆
      (Metric.closedBall (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).1 rho_lip ×ˢ
        Metric.closedBall (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 rho_lip) := by
    intro q hq
    exact ⟨Metric.mem_closedBall.mpr
      ((Metric.mem_closedBall.mp hq.1).trans hrho_le_lip),
      Metric.mem_closedBall.mpr
        ((Metric.mem_closedBall.mp hq.2).trans hrho_le_lip)⟩
  have hsub_owner :
      (Metric.closedBall (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).1 rho ×ˢ
        Metric.closedBall (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 rho) ⊆
      (Metric.ball (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).1 r_owner ×ˢ
        Metric.ball (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 r_owner) := by
    intro q hq
    exact ⟨Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hq.1).trans_lt hrho_lt_owner),
      Metric.mem_ball.mpr
        ((Metric.mem_closedBall.mp hq.2).trans_lt hrho_lt_owner)⟩
  have hcompact : IsCompact
      (Metric.closedBall (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).1 rho ×ˢ
        Metric.closedBall (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 rho) := by
    exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hmeas : MeasurableSet
      (Metric.closedBall (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).1 rho ×ˢ
        Metric.closedBall (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 rho) := by
    exact (Metric.isClosed_closedBall.measurableSet).prod
      Metric.isClosed_closedBall.measurableSet
  refine ⟨K, rho, hrho, hsub_lip.trans htarget_lip, hcompact, hmeas,
    hlip.mono hsub_lip, ?_⟩
  intro q hq
  exact hslice_owner q (hsub_owner hq)

end

end VPSP.P2NSRSInverseProductOwnership

#print axioms VPSP.P2NSRSInverseProductOwnership.exists_owned_inverseProductBall
#print axioms VPSP.P2NSRSInverseProductOwnership.exists_owned_c1_inverseProductBall
#print axioms VPSP.P2NSRSInverseProductOwnership.exists_compact_lipschitz_owned_inverseProductSubcell
