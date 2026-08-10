import Research.NoiseSelectedRectification.P2NSRSEuclideanInverseRegularity

/-!
# Pointwise inverse differential for Euclidean NSR-S coordinates

The fixed-level cancellation calculation needs more than the base strict IFT
derivative: at an arbitrary point of an owned cell, the derivative of the
Euclidean coordinate and that of its strict inverse must compose to the
identity.  This module proves exactly that local identity from the actual
chart target and a germ equality with the literal chart inverse.  It does not
yet take exterior products or identify the determinant with the fibre density.
-/

namespace VPSP.P2NSRSEuclideanInverseDifferential

open Filter Topology
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSEuclideanProductCoordinate

noncomputable section

/-- At every target point where the strict Euclidean local inverse agrees as a
germ with the actual IFT inverse, its Fréchet derivative is a right inverse
to the derivative of the actual Euclidean residual/tangent coordinate.  The
proof differentiates the genuine local identity `Psi ∘ Xi = id`; no inverse
matrix is postulated. -/
theorem fderiv_euclideanCoordinate_comp_fderiv_localInverse_eq_id
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (q : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (hq : q ∈ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hlocal : euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x =ᶠ[𝓝 q]
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm)
    (hc1 : ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q) :
    (fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x)
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x q)).comp
      (fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x) q) =
        ContinuousLinearMap.id ℝ
          (WithLp 2 ((fderiv ℝ data.forward x).toLinearMap.range ×
            (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Psi := euclideanRankSelectedProductCoordinate data.forward hf x
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let chart := euclideanRankSelectedProductChart data.forward hf x
  have hXi_q : Xi q = chart.symm q := by
    exact hlocal.self_of_nhds
  have hPsi_at_Xi : HasFDerivAt Psi (fderiv ℝ Psi (Xi q)) (Xi q) := by
    exact (contDiff_euclideanRankSelectedProductCoordinate data.forward hf x).differentiable
      one_ne_zero (Xi q) |>.hasFDerivAt
  have hXi_at_q : HasFDerivAt Xi (fderiv ℝ Xi q) q :=
    hc1.differentiableAt_one.hasFDerivAt
  have hcomposition : HasFDerivAt (Psi ∘ Xi)
      ((fderiv ℝ Psi (Xi q)).comp (fderiv ℝ Xi q)) q := by
    exact hPsi_at_Xi.comp q hXi_at_q
  have htarget_nhds : chart.target ∈ 𝓝 q :=
    chart.open_target.mem_nhds hq
  have hidentity : Psi ∘ Xi =ᶠ[𝓝 q] id := by
    filter_upwards [hlocal, htarget_nhds] with t ht htarget
    change Psi (Xi t) = t
    change euclideanRankSelectedProductCoordinate data.forward hf x
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x t) = t
    rw [ht]
    rw [← euclideanRankSelectedProductChart_apply]
    exact chart.right_inv htarget
  have hid : HasFDerivAt (Psi ∘ Xi)
      (ContinuousLinearMap.id ℝ _) q := by
    exact (hasFDerivAt_id q).congr_of_eventuallyEq hidentity
  exact hcomposition.unique hid

/-- The preceding differential identity holds throughout one literal-owned
Euclidean ball, not only at its centre.  The radius is selected by intersecting
the independently derived owned C¹ ball with the genuine inverse/chart germ
agreement neighbourhood.  Hence the pointwise inverse relation remains tied
to the actual chart target and literal stratum ownership. -/
theorem exists_owned_euclideanLocalInverseDifferentialBall
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d) :
    ∃ r : ℝ, 0 < r ∧
      let q0 := euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x
      let U := Metric.ball q0 r
      U ⊆ (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).target ∧
      ∀ q ∈ U,
        ContDiffAt ℝ 1
          (euclideanRankSelectedProductCoordinateLocalInverse data.forward
            (hclean.1.of_le (by norm_num)) x) q ∧
        (fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x)
          (euclideanRankSelectedProductCoordinateLocalInverse data.forward
            (hclean.1.of_le (by norm_num)) x q)).comp
          (fderiv ℝ (euclideanRankSelectedProductCoordinateLocalInverse data.forward
            (hclean.1.of_le (by norm_num)) x) q) =
            ContinuousLinearMap.id ℝ
              (WithLp 2 ((fderiv ℝ data.forward x).toLinearMap.range ×
                (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) ∧
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x q ∈ data.stratum alpha ↔
          q.fst = derivativeRangeProjection (fderiv ℝ data.forward x)
            (data.forward x)) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  rcases VPSP.P2NSRSEuclideanInverseRegularity.exists_owned_euclideanLocalInverseC1Ball
      data hclean howner alpha hx target_to_ambient with
    ⟨r1, hr1, htarget1, hcell1⟩
  have hagree : {q |
      euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x q =
        (euclideanRankSelectedProductChart data.forward hf x).symm q} ∈ 𝓝 q0 := by
    exact eventuallyEq_euclideanLocalInverse_euclideanChart_symm data.forward hf x
  rcases Metric.mem_nhds_iff.mp hagree with ⟨ragree, hragree, hagreeBall⟩
  let r := min r1 (ragree / 2)
  have hr : 0 < r := lt_min hr1 (by linarith)
  have hr_le_r1 : r ≤ r1 := min_le_left _ _
  have hr_lt_agree : r < ragree := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨r, hr, ?_, ?_⟩
  · intro q hq
    exact htarget1 (Metric.ball_subset_ball hr_le_r1 hq)
  · intro q hq
    have hq1 : q ∈ Metric.ball q0 r1 :=
      Metric.ball_subset_ball hr_le_r1 hq
    have hc1 := (hcell1 q hq1).2.1
    have hlocal : euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x =ᶠ[𝓝 q]
        (euclideanRankSelectedProductChart data.forward hf x).symm := by
      apply Filter.mem_of_superset
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr
          (lt_trans (Metric.mem_ball.mp hq) hr_lt_agree)))
      exact hagreeBall
    refine ⟨hc1, ?_, (hcell1 q hq1).2.2⟩
    exact fderiv_euclideanCoordinate_comp_fderiv_localInverse_eq_id
      data hclean x q (htarget1 hq1) hlocal hc1

end

end VPSP.P2NSRSEuclideanInverseDifferential

#print axioms VPSP.P2NSRSEuclideanInverseDifferential.fderiv_euclideanCoordinate_comp_fderiv_localInverse_eq_id
#print axioms VPSP.P2NSRSEuclideanInverseDifferential.exists_owned_euclideanLocalInverseDifferentialBall
