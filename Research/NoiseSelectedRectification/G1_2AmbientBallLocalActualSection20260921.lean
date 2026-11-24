import Research.NoiseSelectedRectification.G1_2CommonWindowAmbientNeighborhood20260921
import Research.NoiseSelectedRectification.G1_2FixedSourceLocalActualSection20260921

/-!
# Ambient zero-fibre ball as a local actual-slice certificate

For one owned clean-stratum centre, this atom chooses an ambient open ball
whose literal zero-fibre restriction is Borel and is exactly represented by a
measurable cell in the frozen normal coordinates.  The proof separately
shrinks the ambient radius for the chart source, the common coordinate closed
ball, and the smaller tangent ball on which the normal-Gram area identity is
available.  It is a one-centre result only.
-/

namespace VPSP.G1_2AmbientBallLocalActualSection20260921

open Filter Metric Set Topology MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P1CleanStratumLocalGeometry VPSP.P1RankSelectedProductCoV
open VPSP.P1CleanStratumLocalRecognition VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSFixedSourceCommonWindow VPSP.P2NSRSLocalChart
open VPSP.P2ActualTangentSliceArea VPSP.P2ActualInverseTangentJacobian
open VPSP.G1_2FixedSourceLocalActualSection20260921

noncomputable section

/-- An owned centre has one ambient open ball whose literal zero-fibre part is
Borel and has an exact measurable actual-slice realization with its established
normal-Gram area formula.  The coordinate closed-ball condition is retained in
the output because it is part of the downstream fixed-source certificate. -/
theorem exists_owned_ambient_ball_zeroFibre_local_section_graph_area
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    ∃ r s ε : ℝ, 0 < r ∧ 0 < s ∧ 0 < ε ∧
      let C := closedBall p0 r
      let B := Metric.ball x ε ∩ data.zeroFibre
      IsCompact C ∧ MeasurableSet C ∧
      C ⊆ (euclideanRankSelectedProductChart data.forward hf x).target ∧
      MeasurableSet B ∧
      ∃ cell : Set ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker),
        MeasurableSet cell ∧
        cell ⊆ closedBall p0.snd (min (r / 2) s) ∧
        (∀ t ∈ cell, WithLp.toLp 2 (p0.fst, t) ∈ C) ∧
        (∀ y ∈ B, ∃ t ∈ cell, actualZeroSlice data hclean x t = y) ∧
        (∀ t ∈ cell, actualZeroSlice data hclean x t ∈ B) ∧
        ContinuousOn (actualZeroSlice data hclean x) cell ∧
        Measure.euclideanHausdorffMeasure n (actualZeroSlice data hclean x '' cell) =
          ∫⁻ t in cell, ENNReal.ofReal
            (normalGramFactor (actualTangentMap data hclean x (p0.fst, t))) ∂
              (Measure.euclideanHausdorffMeasure n) := by
  dsimp only
  obtain ⟨r, s, hr, hs, hcompact, hC, htarget, hlocal⟩ :=
    exists_owned_local_actualZeroSlice_section_graph_area data hclean howner alpha hx
  obtain ⟨r0, hr0, _hcompact0, _hC0, _htarget0, hcommon⟩ :=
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
  let q := min (r / 2) s
  have hq : 0 < q := lt_min (half_pos hr) hs
  have hp0 : chart x = p0 := by
    exact euclideanRankSelectedProductChart_apply data.forward
      (hclean.1.of_le (by norm_num)) x x
  have hnear : chart ⁻¹' Metric.ball p0 (min r0 q) ∈ 𝓝 x := by
    rw [← hp0]
    exact chart.continuousAt (hsource (Metric.mem_ball_self hρ)) |>.preimage_mem_nhds
      (Metric.ball_mem_nhds _ (lt_min hr0 hq))
  obtain ⟨σ, hσ, hballσ⟩ := Metric.mem_nhds_iff.mp hnear
  let ε := min ρ σ
  have hε : 0 < ε := lt_min hρ hσ
  have hερ : ε ≤ ρ := min_le_left _ _
  have hεσ : ε ≤ σ := min_le_right _ _
  refine ⟨r, s, ε, hr, hs, hε, hcompact, hC, htarget, ?_, ?_⟩
  · have hballmeas : MeasurableSet (Metric.ball x ε) := Metric.isOpen_ball.measurableSet
    refine hballmeas.inter ?_
    rw [NSRSFibreSkeleton.zeroFibre_eq_iUnion]
    exact MeasurableSet.iUnion (fun beta => data.stratum_measurable beta)
  · refine hlocal (Metric.ball x ε ∩ data.zeroFibre) ?_ ?_
    · have hballmeas : MeasurableSet (Metric.ball x ε) := Metric.isOpen_ball.measurableSet
      refine hballmeas.inter ?_
      rw [NSRSFibreSkeleton.zeroFibre_eq_iUnion]
      exact MeasurableSet.iUnion (fun beta => data.stratum_measurable beta)
    rintro y ⟨hyball, hyzero⟩
    have hysource : y ∈ chart.source :=
      hsource (Metric.ball_subset_ball hερ hyball)
    have hycoord : chart y ∈ Metric.ball p0 (min r0 q) :=
      hballσ (Metric.ball_subset_ball hεσ hyball)
    have hyrange := (hrecognition y (Metric.ball_subset_ball hερ hyball)).mp
      (sub_eq_zero.mp hyzero)
    have hp0fst : p0.fst = derivativeRangeProjection
        (fderiv ℝ data.forward x) data.target := by
      change derivativeRangeProjection (fderiv ℝ data.forward x) (data.forward x) = _
      rw [forward_eq_target_of_mem_stratum data alpha hx]
    have hrawfst : (chart y).ofLp.fst = derivativeRangeProjection
        (fderiv ℝ data.forward x) (data.forward x) := by
      change (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x y).fst =
          derivativeRangeProjection (fderiv ℝ data.forward x) (data.forward x)
      exact Set.mem_singleton_iff.mp hyrange.1
    have hfst : (chart y).fst = p0.fst := by
      calc
        (chart y).fst = (chart y).ofLp.fst := (WithLp.ofLp_fst (chart y)).symm
        _ = derivativeRangeProjection (fderiv ℝ data.forward x) (data.forward x) := hrawfst
        _ = p0.fst := by
          rw [forward_eq_target_of_mem_stratum data alpha hx]
          exact hp0fst.symm
    let t := (chart y).snd
    have hcoord : WithLp.toLp 2 (p0.fst, t) = chart y := by
      apply WithLp.ofLp_injective
      change (p0.fst, t) = (chart y).ofLp
      apply Prod.ext
      · exact hfst.symm.trans (WithLp.ofLp_fst (chart y)).symm
      · change (chart y).snd = (chart y).ofLp.snd
        exact (WithLp.ofLp_snd (chart y)).symm
    have htq : t ∈ Metric.closedBall p0.snd q := by
      rw [Metric.mem_closedBall]
      have hp0pair : WithLp.toLp 2 (p0.fst, p0.snd) = p0 := by
        apply WithLp.ofLp_injective
        change (p0.fst, p0.snd) = p0.ofLp
        exact Prod.eta _
      have heq : WithLp.toLp 2 (p0.fst, t) - p0 =
          WithLp.toLp 2 (0, t - p0.snd) := by
        rw [← hp0pair, ← WithLp.toLp_sub]
        congr 1
        ext <;> simp
      have hdist : dist t p0.snd = dist (chart y) p0 := by
        rw [← hcoord, dist_eq_norm, dist_eq_norm, heq, WithLp.norm_toLp_snd]
      rw [hdist]
      exact hycoord.le.trans (min_le_right _ _)
    refine ⟨t, htq, ?_⟩
    rw [hcommon t ?_ |>.1, hcoord]
    exact chart.left_inv hysource
    rw [hcoord]
    exact Metric.mem_closedBall.mpr (hycoord.le.trans (min_le_left _ _))

end
end VPSP.G1_2AmbientBallLocalActualSection20260921

#print axioms VPSP.G1_2AmbientBallLocalActualSection20260921.exists_owned_ambient_ball_zeroFibre_local_section_graph_area
