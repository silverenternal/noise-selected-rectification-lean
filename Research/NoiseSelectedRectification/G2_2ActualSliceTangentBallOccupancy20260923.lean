import Research.NoiseSelectedRectification.G1_2AmbientBallRestrictedLocalActualSection20260921
import Research.NoiseSelectedRectification.P2NSRSEuclideanInverseRescaling

/-!
# Actual-slice tangent-ball occupancy at an owned anchor

The local inverse chart does give a positive tangent ball whose actual-slice
image remains inside any prescribed ambient ball around its anchor.  This is
an occupancy statement for the *preimage* of that ambient ball.  It does not
place that ball in a disjointified/canonical allocated subcell: such cells may
cut every neighbourhood of the anchor.
-/

namespace VPSP.G2_2ActualSliceTangentBallOccupancy20260923

open Filter Metric Set Topology MeasureTheory
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1CleanStratumLocalGeometry
open VPSP.P1RankSelectedInverseTubeDifferential VPSP.P1CleanStratumLocalRecognition
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSEuclideanInverseRescaling
open VPSP.P2ActualTangentSliceArea VPSP.P2NSRSFixedLevelSlice

noncomputable section

/-- Continuity at an anchored point sends a sufficiently small tangent ball
into a prescribed ambient ball. -/
theorem exists_tangentBall_subset_preimage_ambientBall
    {E X : Type*} [PseudoMetricSpace E] [PseudoMetricSpace X]
    (f : E → X) (t0 : E) (x : X) (ε : ℝ)
    (hf : ContinuousAt f t0) (hfx : f t0 = x) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball t0 ρ ⊆ f ⁻¹' Metric.ball x ε := by
  have hnear : f ⁻¹' Metric.ball x ε ∈ 𝓝 t0 := by
    have hball : Metric.ball (f t0) ε ∈ 𝓝 (f t0) := Metric.ball_mem_nhds _ hε
    have hpre := hf.preimage_mem_nhds hball
    rw [hfx] at hpre
    exact hpre
  exact Metric.mem_nhds_iff.mp hnear

/-- The actual frozen-normal slice takes its tangent base coordinate back to
its ambient anchor. -/
theorem actualZeroSlice_apply_tangentBase
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) :
    actualZeroSlice data hclean x
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd = x := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  change euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x (WithLp.toLp 2 (p0.fst, p0.snd)) = x
  have hp0 : WithLp.toLp 2 (p0.fst, p0.snd) = p0 := by
    apply WithLp.ofLp_injective
    change (p0.fst, p0.snd) = p0.ofLp
    exact Prod.eta _
  rw [hp0]
  exact euclideanLocalInverse_apply_baseCoordinate data hclean x

/-- The actual Euclidean frozen-normal slice is continuous at its tangent
base, directly from the strict local inverse. -/
theorem continuousAt_actualZeroSlice_tangentBase
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) :
    ContinuousAt (actualZeroSlice data hclean x)
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  change ContinuousAt (fun t => Xi (WithLp.toLp 2 (p0.fst, t))) p0.snd
  have hXi : ContinuousAt Xi p0 :=
    (hasStrictFDerivAt_euclideanRankSelectedProductCoordinateLocalInverse
      data.forward hf x).continuousAt
  have hp0 : WithLp.toLp 2 (p0.fst, p0.snd) = p0 := by
    apply WithLp.ofLp_injective
    change (p0.fst, p0.snd) = p0.ofLp
    exact Prod.eta _
  rw [← hp0] at hXi
  have hto : ContinuousAt (@WithLp.toLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
      (p0.fst, p0.snd) :=
    (WithLp.homeomorphProd 2
      (fderiv ℝ data.forward x).toLinearMap.range
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker).symm.continuous.continuousAt
  have hins : ContinuousAt (fun t => (p0.fst, t)) p0.snd :=
    continuousAt_const.prodMk continuousAt_id
  exact (hXi.comp hto).comp hins

/-- Every owned stratum anchor has a genuine tangent ball whose actual slice
lies in the literal zero fibre and in any given positive-radius ambient ball
around that anchor.  This is the strongest occupancy supplied by local chart
regularity alone; it concerns no canonical allocated child. -/
theorem exists_actualSlice_tangentBall_inside_ambientBall_zeroFibre
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (ε : ℝ) (hε : 0 < ε) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    ∃ ρ : ℝ, 0 < ρ ∧
      Metric.ball p0.snd ρ ⊆
        (actualZeroSlice data hclean x) ⁻¹' (Metric.ball x ε ∩ data.zeroFibre) := by
  dsimp only
  obtain ⟨ρ, hρ, hball⟩ := exists_tangentBall_subset_preimage_ambientBall
    (actualZeroSlice data hclean x)
    (euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x).snd x ε
    (continuousAt_actualZeroSlice_tangentBase data hclean x)
    (actualZeroSlice_apply_tangentBase data hclean x) hε
  obtain ⟨rD, hrD, hagree⟩ :=
    exists_owned_ball_actualZeroSlice_derivative data hclean x howner alpha hx
  obtain ⟨rS, hrS, hstratum⟩ :=
    exists_owned_c1_inverseTangentSlice_ball data hclean howner alpha hx
      (rankSelectedOrthogonalProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x).symm
  let r := min ρ (min rD rS)
  have hr : 0 < r := lt_min hρ (lt_min hrD hrS)
  refine ⟨r, hr, ?_⟩
  intro t ht
  refine ⟨hball (Metric.ball_subset_ball (min_le_left _ _) ht), ?_⟩
  have htD : t ∈ Metric.ball
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd rD :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) ht
  have htS : t ∈ Metric.ball
      (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x x).snd rS := by
    have hbase : (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x x).snd =
        (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).snd := by
      have hp := congrFun (rankSelectedProductCoordinate_eq_chart data.forward
        (hclean.1.of_le (by norm_num)) x) x
      exact congrArg Prod.snd hp |>.symm
    rw [hbase]
    exact Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) ht
  change data.forward (actualZeroSlice data hclean x t) - data.target = 0
  rw [(hagree t htD).1]
  rw [forward_eq_target_of_mem_stratum data alpha (hstratum t htS).1]
  exact sub_self _

end
end VPSP.G2_2ActualSliceTangentBallOccupancy20260923

#print axioms VPSP.G2_2ActualSliceTangentBallOccupancy20260923.exists_tangentBall_subset_preimage_ambientBall
#print axioms VPSP.G2_2ActualSliceTangentBallOccupancy20260923.actualZeroSlice_apply_tangentBase
#print axioms VPSP.G2_2ActualSliceTangentBallOccupancy20260923.continuousAt_actualZeroSlice_tangentBase
#print axioms VPSP.G2_2ActualSliceTangentBallOccupancy20260923.exists_actualSlice_tangentBall_inside_ambientBall_zeroFibre
