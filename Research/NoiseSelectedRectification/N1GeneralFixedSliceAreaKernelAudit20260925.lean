import Research.NoiseSelectedRectification.P2ActualTangentSliceArea
import Research.NoiseSelectedRectification.P2N1FixedSliceCompactBorelAtom

/-!
# General N1 fixed-slice area kernel audit

This file records the literal compact-cell instantiation of the injective
nonlinear Euclidean area formula.  The parametrisation is the actual local
inverse with its normal coordinate frozen at the base value; the source cell
is one positive-radius closed ball in the tangent kernel.  This is only a
fixed-slice statement and contains no coarea or tube-volume assertion.
-/

namespace VPSP.N1GeneralFixedSliceAreaKernelAudit20260925

open Filter MeasureTheory Set Metric Topology
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1RankSelectedInverseTubeDifferential
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSEuclideanInverseRegularity
open VPSP.P2NSRSFixedLevelSlice VPSP.P2ActualInverseTangentJacobian
open VPSP.P2ActualTangentSliceArea VPSP.P2FixedChartAreaFormula

noncomputable section

/-- The general N1 actual inverse tangent slice satisfies all hypotheses and
the conclusion of the injective rectangular Hausdorff area formula on one
literal compact Borel tangent cell. -/
theorem exists_actualZeroSlice_compact_cell_area_certificate
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    ∃ r > 0,
      IsCompact (closedBall p0.snd r) ∧
      MeasurableSet (closedBall p0.snd r) ∧
      ContinuousOn (actualZeroSlice data hclean x) (closedBall p0.snd r) ∧
      InjOn (actualZeroSlice data hclean x) (closedBall p0.snd r) ∧
      (∀ t ∈ closedBall p0.snd r,
        HasStrictFDerivAt (actualZeroSlice data hclean x)
          (fderiv ℝ (actualZeroSlice data hclean x) t) t) ∧
      (∀ t ∈ closedBall p0.snd r,
        Function.Injective (fderiv ℝ (actualZeroSlice data hclean x) t)) ∧
      (∀ t ∈ closedBall p0.snd r,
        actualZeroSlice data hclean x t ∈ data.stratum alpha) ∧
      Measure.euclideanHausdorffMeasure n
          (actualZeroSlice data hclean x '' closedBall p0.snd r) =
        ∫⁻ t in closedBall p0.snd r, ENNReal.ofReal
          (normalGramFactor (actualTangentMap data hclean x (p0.fst, t)))
          ∂(Measure.euclideanHausdorffMeasure n) := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  obtain ⟨rA, hrA, _, hA⟩ := exists_owned_actualZeroSlice_area_formula
    data hclean x howner alpha hx
  obtain ⟨rI, hrI, hI⟩ := exists_owned_inverseTangentSlice_injective_area_interface
    data hclean howner alpha hx (canonicalTargetToAmbient data hclean x)
  obtain ⟨rD, hrD, hD⟩ := exists_owned_ball_actualZeroSlice_derivative
    data hclean x howner alpha hx
  have hbase : (rankSelectedOrthogonalProductChart data.forward
      (hclean.1.of_le (by norm_num)) x x).2 = p0.snd := by
    have hp : WithLp.ofLp p0 = rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x x :=
      congrFun (rankSelectedProductCoordinate_eq_chart data.forward
        (hclean.1.of_le (by norm_num)) x) x
    exact (congrArg Prod.snd hp).symm
  rw [hbase] at hI
  let r := min rA (min rI rD) / 2
  have hmin : 0 < min rA (min rI rD) := lt_min hrA (lt_min hrI hrD)
  have hr : 0 < r := half_pos hmin
  have hsubA : closedBall p0.snd r ⊆ closedBall p0.snd rA :=
    closedBall_subset_closedBall ((half_le_self hmin.le).trans (min_le_left _ _))
  have hsubI : closedBall p0.snd r ⊆ closedBall p0.snd rI :=
    closedBall_subset_closedBall
      ((half_le_self hmin.le).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsubD : closedBall p0.snd r ⊆ ball p0.snd rD :=
    closedBall_subset_ball
      ((half_lt_self hmin).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hmeas : MeasurableSet (closedBall p0.snd r) := isClosed_closedBall.measurableSet
  obtain ⟨hcontI, hinjI, hstrictI, hinjDI, _, _⟩ := hI _ hsubI hmeas
  have hagree : ∀ t ∈ closedBall p0.snd r,
      actualZeroSlice data hclean x t = inverseTangentSlice data hclean x t :=
    fun t ht => (hD t (hsubD ht)).1
  have hstrictA : ∀ t ∈ closedBall p0.snd r,
      HasStrictFDerivAt (actualZeroSlice data hclean x)
        (fderiv ℝ (actualZeroSlice data hclean x) t) t := by
    intro t ht
    have heq : inverseTangentSlice data hclean x =ᶠ[𝓝 t]
        actualZeroSlice data hclean x :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds (hsubD ht))
        (fun u hu => (hD u hu).1.symm)
    have hs := (hstrictI t ht).congr_of_eventuallyEq heq
    exact hs.congr_fderiv hs.hasFDerivAt.fderiv.symm
  have hinjDA : ∀ t ∈ closedBall p0.snd r,
      Function.Injective (fderiv ℝ (actualZeroSlice data hclean x) t) := by
    intro t ht
    have heq : inverseTangentSlice data hclean x =ᶠ[𝓝 t]
        actualZeroSlice data hclean x :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds (hsubD ht))
        (fun u hu => (hD u hu).1.symm)
    have hs := (hstrictI t ht).congr_of_eventuallyEq heq
    rw [hs.hasFDerivAt.fderiv]
    exact hinjDI t ht
  have hactual := hA (closedBall p0.snd r) hsubA hmeas
  refine ⟨r, hr, isCompact_closedBall _ _, hmeas,
    hcontI.congr (fun t ht => hagree t ht), ?_, hstrictA, hinjDA,
    hactual.1, hactual.2⟩
  intro u hu v hv huv
  apply hinjI hu hv
  rw [← hagree u hu, ← hagree v hv, huv]

#print axioms exists_actualZeroSlice_compact_cell_area_certificate

end
end VPSP.N1GeneralFixedSliceAreaKernelAudit20260925
