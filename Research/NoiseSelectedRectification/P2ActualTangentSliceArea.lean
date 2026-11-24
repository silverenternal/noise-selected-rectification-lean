import Research.NoiseSelectedRectification.P2ActualInverseTangentJacobian
import Research.NoiseSelectedRectification.P2FixedChartAreaFormula

namespace VPSP.P2ActualTangentSliceArea

open Filter Topology MeasureTheory Set Metric
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1RankSelectedInverseTubeDifferential
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSEuclideanInverseRegularity
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2ActualFullRectangleDCT VPSP.P2ActualInverseTangentJacobian
open VPSP.P2NSRSFixedLevelSlice VPSP.P2FixedChartAreaFormula

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)

/-- The actual Euclidean inverse with the normal coordinate frozen at its
base value. -/
def actualZeroSlice
    (t : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) :
    NSRSAmbient d :=
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x (WithLp.toLp 2 (p0.fst, t))

theorem fderiv_actualZeroSlice
    (t : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (hc1 : DifferentiableAt ℝ
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x)
      (WithLp.toLp 2 ((euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).fst, t))) :
    fderiv ℝ (actualZeroSlice data hclean x) t =
      actualTangentMap data hclean x
        ((euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).fst, t) := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  have hins : HasFDerivAt (fun u => WithLp.toLp 2 (p0.fst, u))
      (euclideanProductInr _ _) t := by
    have h := ((WithLp.prodContinuousLinearEquiv 2 ℝ
      (fderiv ℝ data.forward x).toLinearMap.range
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker).symm.hasFDerivAt).comp
        t ((hasFDerivAt_const p0.fst t).prodMk (hasFDerivAt_id t))
    convert h using 1 <;> rfl
  exact (hc1.hasFDerivAt.comp t hins).fderiv

theorem exists_owned_ball_actualZeroSlice_derivative
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (hx : x ∈ data.stratum alpha) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    ∃ r > 0, ∀ t ∈ ball p0.snd r,
      actualZeroSlice data hclean x t = inverseTangentSlice data hclean x t ∧
      fderiv ℝ (actualZeroSlice data hclean x) t =
        actualTangentMap data hclean x (p0.fst, t) ∧
      normalGramFactor (actualTangentMap data hclean x (p0.fst, t)) =
        inverseTangentSliceMetricJacobian data hclean x t := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  obtain ⟨r, hr, _, hC1⟩ := exists_owned_euclideanLocalInverseC1Ball
    data hclean howner alpha hx (canonicalTargetToAmbient data hclean x)
  have hin : ∀ t ∈ ball p0.snd r, WithLp.toLp 2 (p0.fst, t) ∈ ball p0 r := by
    intro t ht
    have heq : WithLp.toLp 2 (p0.fst, t) - p0 =
        WithLp.toLp 2 (0, t - p0.snd) := by
      apply WithLp.ofLp_injective
      ext <;> simp
    rw [mem_ball, dist_eq_norm, heq, WithLp.norm_toLp_snd]
    exact mem_ball.mp ht
  have hagree : ∀ t ∈ ball p0.snd r,
      actualZeroSlice data hclean x t = inverseTangentSlice data hclean x t := by
    intro t ht
    have h := (hC1 _ (hin t ht)).1
    change actualZeroSlice data hclean x t = _ at h
    rw [euclideanRankSelectedProductChart_symm_apply] at h
    simpa only [inverseTangentSlice, p0, euclideanRankSelectedProductCoordinate,
      WithLp.toLp_fst, derivativeRangeResidual,
      rankSelectedOrthogonalProductChart_fst] using h
  refine ⟨r, hr, ?_⟩
  intro t ht
  have hd := fderiv_actualZeroSlice data hclean x t
    ((hC1 _ (hin t ht)).2.1.differentiableAt_one)
  have heq : actualZeroSlice data hclean x =ᶠ[𝓝 t] inverseTangentSlice data hclean x :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds ht) hagree
  refine ⟨hagree t ht, hd, ?_⟩
  rw [← hd, heq.fderiv_eq]
  rfl

/-- The true Euclidean zero-slice has the checked Hausdorff area identity
with `actualTangentMap` as its density, on every measurable subcell of one
positive closed tangent ball. -/
theorem exists_owned_actualZeroSlice_area_formula
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (hx : x ∈ data.stratum alpha) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    ∃ r > 0,
      (∀ t ∈ closedBall p0.snd r,
        fderiv ℝ (actualZeroSlice data hclean x) t =
          actualTangentMap data hclean x (p0.fst, t)) ∧
      ∀ cell ⊆ closedBall p0.snd r, MeasurableSet cell →
        (∀ t ∈ cell, actualZeroSlice data hclean x t ∈ data.stratum alpha) ∧
        Measure.euclideanHausdorffMeasure n (actualZeroSlice data hclean x '' cell) =
          ∫⁻ t in cell, ENNReal.ofReal
            (normalGramFactor (actualTangentMap data hclean x (p0.fst, t)))
            ∂(Measure.euclideanHausdorffMeasure n) := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  obtain ⟨rD, hrD, hD⟩ := exists_owned_ball_actualZeroSlice_derivative
    data hclean x howner alpha hx
  obtain ⟨rA, hrA, hA⟩ := exists_owned_inverseTangentSlice_area_formula
    data hclean howner alpha hx (canonicalTargetToAmbient data hclean x)
  have hbase : (rankSelectedOrthogonalProductChart data.forward
      (hclean.1.of_le (by norm_num)) x x).2 = p0.snd := by
    have hp : WithLp.ofLp p0 = rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x x :=
      congrFun (rankSelectedProductCoordinate_eq_chart data.forward
        (hclean.1.of_le (by norm_num)) x) x
    exact (congrArg Prod.snd hp).symm
  rw [hbase] at hA
  have hpos : 0 < min rD rA := lt_min hrD hrA
  have hsubD : closedBall p0.snd (min rD rA / 2) ⊆ ball p0.snd rD :=
    closedBall_subset_ball ((half_lt_self hpos).trans_le (min_le_left _ _))
  have hsubA : closedBall p0.snd (min rD rA / 2) ⊆ closedBall p0.snd rA :=
    closedBall_subset_closedBall ((half_le_self hpos.le).trans (min_le_right _ _))
  refine ⟨min rD rA / 2, half_pos hpos, fun t ht => (hD t (hsubD ht)).2.1, ?_⟩
  intro cell hcell hmeas
  obtain ⟨howned, harea⟩ := hA cell (hcell.trans hsubA) hmeas
  have hagree : ∀ t ∈ cell,
      actualZeroSlice data hclean x t = inverseTangentSlice data hclean x t :=
    fun t ht => (hD t (hsubD (hcell ht))).1
  refine ⟨fun t ht => (hagree t ht).symm ▸ howned t ht, ?_⟩
  rw [Set.image_congr hagree, harea]
  apply setLIntegral_congr_fun hmeas
  intro t ht
  exact congrArg ENNReal.ofReal (hD t (hsubD (hcell ht))).2.2.symm

#print axioms fderiv_actualZeroSlice
#print axioms exists_owned_ball_actualZeroSlice_derivative
#print axioms exists_owned_actualZeroSlice_area_formula

end
end VPSP.P2ActualTangentSliceArea
