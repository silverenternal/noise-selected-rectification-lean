import Research.NoiseSelectedRectification.P2NSRSFixedSourceCommonWindow
import Research.NoiseSelectedRectification.P2NSRSLocalChart

/-!
# Ambient neighbourhood inside a fixed-source coordinate common window

The fixed-source common window lives in Euclidean **coordinate** space.  This
atom takes its open coordinate interior back through the COV chart and
intersects it with the existing ambient COV-source ball.  It consequently
produces an ambient ball on which every literal zero-fibre point is represented
by the actual frozen-normal slice.  It makes no allocation or countable-cover
claim.
-/

namespace VPSP.G1_2CommonWindowAmbientNeighborhood20260921

open Filter Metric Set Topology
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1CleanStratumLocalGeometry VPSP.P1RankSelectedProductCoV
open VPSP.P1CleanStratumLocalRecognition VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSFixedSourceCommonWindow
open VPSP.P2NSRSLocalChart
open VPSP.P2ActualTangentSliceArea

noncomputable section

/-- The coordinate common window has a genuine ambient germ: after taking a
strict coordinate subball and intersecting the source radius supplied by the
COV chart, every literal zero-fibre point of the resulting ambient ball is an
`actualZeroSlice` value.  The image equality is only for this local fibre
restriction; no statement is made about an allocated ambient piece. -/
theorem exists_owned_ambient_ball_zeroFibre_subset_actualZeroSlice_image
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧
      Metric.ball x ε ⊆
        (rankSelectedOrthogonalProductChart data.forward hf x).source ∧
      Metric.ball x ε ⊆
        (euclideanRankSelectedProductChart data.forward hf x) ⁻¹'
          Metric.ball p0 r ∧
      (Metric.ball x ε ∩ data.zeroFibre) ⊆
        actualZeroSlice data hclean x ''
          {t | WithLp.toLp 2 (p0.fst, t) ∈ Metric.closedBall p0 r} := by
  dsimp only
  obtain ⟨r, hr, _hcompact, _hmeas, htarget, hcommon⟩ :=
    exists_owned_common_euclidean_topological_zeroSlice_window
      data hclean howner alpha hx
  obtain ⟨ρ, c, hρ, _hc, hsource, _hdet, hrecognition⟩ :=
    exists_local_targetFibreC1COVCell data hclean alpha hx
      (rankSelectedOrthogonalProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x).symm
  let chart := euclideanRankSelectedProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  have hp0 : chart x = p0 := by
    exact euclideanRankSelectedProductChart_apply data.forward
      (hclean.1.of_le (by norm_num)) x x
  have hnear : chart ⁻¹' Metric.ball p0 r ∈ 𝓝 x := by
    rw [← hp0]
    exact chart.continuousAt (hsource (Metric.mem_ball_self hρ)) |>.preimage_mem_nhds
      (Metric.ball_mem_nhds _ hr)
  obtain ⟨σ, hσ, hballσ⟩ := Metric.mem_nhds_iff.mp hnear
  let ε := min ρ σ
  have hε : 0 < ε := lt_min hρ hσ
  have hερ : ε ≤ ρ := min_le_left _ _
  have hεσ : ε ≤ σ := min_le_right _ _
  refine ⟨r, ε, hr, hε, ?_, ?_, ?_⟩
  · intro z hz
    exact hsource (Metric.ball_subset_ball hερ hz)
  · exact (Metric.ball_subset_ball hεσ).trans hballσ
  · rintro z ⟨hzball, hzzero⟩
    have hzsource : z ∈ chart.source := by
      exact hsource (Metric.ball_subset_ball hερ hzball)
    have hzcoord : chart z ∈ Metric.ball p0 r := by
      exact hballσ (Metric.ball_subset_ball hεσ hzball)
    have hzrange := (hrecognition z (Metric.ball_subset_ball hερ hzball)).mp
      (sub_eq_zero.mp hzzero)
    have hp0fst : p0.fst = derivativeRangeProjection
        (fderiv ℝ data.forward x) data.target := by
      change derivativeRangeProjection (fderiv ℝ data.forward x) (data.forward x) = _
      rw [forward_eq_target_of_mem_stratum data alpha hx]
    have hfst : (chart z).fst = p0.fst := by
      change (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x z).fst =
          derivativeRangeProjection (fderiv ℝ data.forward x) (data.forward x)
      exact hzrange.1
    let t := (chart z).snd
    have hcoord : WithLp.toLp 2 (p0.fst, t) = chart z := by
      apply WithLp.ofLp_injective
      change (p0.fst, t) = (chart z).ofLp
      apply Prod.ext
      · exact hfst.symm.trans (WithLp.ofLp_fst (chart z)).symm
      · change (chart z).snd = (chart z).ofLp.snd
        exact (WithLp.ofLp_snd (chart z)).symm
    have htC : WithLp.toLp 2 (p0.fst, t) ∈ Metric.closedBall p0 r := by
      rw [hcoord]
      exact Metric.mem_closedBall.mpr hzcoord.le
    refine ⟨t, ?_, ?_⟩
    · exact htC
    · rw [hcommon t htC |>.1, hcoord]
      exact chart.left_inv hzsource

end
end VPSP.G1_2CommonWindowAmbientNeighborhood20260921

#print axioms VPSP.G1_2CommonWindowAmbientNeighborhood20260921.exists_owned_ambient_ball_zeroFibre_subset_actualZeroSlice_image
