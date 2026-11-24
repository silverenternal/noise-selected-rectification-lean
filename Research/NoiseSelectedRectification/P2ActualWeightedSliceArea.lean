import Research.NoiseSelectedRectification.P2ActualTangentSliceArea

namespace VPSP.P2ActualWeightedSliceArea

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
open VPSP.P1CleanStratumLocalGeometry VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RankSelectedInverseTubeDifferential VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSFixedLevelSlice
open VPSP.P2ActualInverseTangentJacobian VPSP.P2ActualTangentSliceArea

noncomputable section

private theorem map_density_of_subcell_area
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (mu : Measure X) (nu : Measure Y) (f : X → Y) (J : X → ℝ≥0∞)
    {C : Set X} (hC : MeasurableSet C) (hfc : ContinuousOn f C) (y0 : Y)
    (harea : ∀ B ⊆ C, MeasurableSet B → nu (f '' B) = ∫⁻ t in B, J t ∂mu) :
    Measure.map f ((mu.restrict C).withDensity J) = nu.restrict (f '' C) := by
  classical
  let g := C.piecewise f (fun _ => y0)
  have hg : Measurable g := hfc.measurable_piecewise continuousOn_const hC
  have heq : f =ᵐ[(mu.restrict C).withDensity J] g := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem hC] with t ht
    exact (piecewise_eq_of_mem C f (fun _ => y0) ht).symm
  rw [Measure.map_congr heq]
  ext S hS
  rw [Measure.map_apply hg hS, withDensity_apply _ (hS.preimage hg),
    Measure.restrict_restrict (hS.preimage hg),
    ← harea (g ⁻¹' S ∩ C) inter_subset_right ((hS.preimage hg).inter hC),
    Measure.restrict_apply hS]
  congr 1
  ext y
  constructor
  · rintro ⟨t, ⟨htS, htC⟩, rfl⟩
    exact ⟨by simpa [g, htC] using htS, ⟨t, htC, rfl⟩⟩
  · rintro ⟨hyS, t, htC, rfl⟩
    exact ⟨t, ⟨by simpa [g, htC] using hyS, htC⟩, rfl⟩

private theorem weighted_of_map_density
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (mu : Measure X) (nu : Measure Y) (f : X → Y) (J : X → ℝ≥0∞)
    (hf : AEMeasurable f mu) (hJ : AEMeasurable J mu)
    (hmap : Measure.map f (mu.withDensity J) = nu)
    (w : Y → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ z, w z ∂nu) = ∫⁻ t, J t * w (f t) ∂mu := by
  rw [← hmap, lintegral_map' hw.aemeasurable
    (hf.mono' (withDensity_absolutelyContinuous _ _))]
  exact lintegral_withDensity_eq_lintegral_mul₀ hJ (hw.comp_aemeasurable hf)

variable {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)

theorem exists_actualSlice_continuous_density_ball
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (hx : x ∈ data.stratum alpha) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    ∃ r > 0, ContinuousOn (actualZeroSlice data hclean x) (closedBall p0.snd r) ∧
      ContinuousOn (fun t => normalGramFactor (actualTangentMap data hclean x (p0.fst, t)))
        (closedBall p0.snd r) := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  obtain ⟨rD, hrD, hD⟩ := exists_owned_ball_actualZeroSlice_derivative
    data hclean x howner alpha hx
  obtain ⟨rC, hrC, hC⟩ := exists_owned_c1_inverseTangentSlice_ball
    data hclean howner alpha hx (canonicalTargetToAmbient data hclean x)
  obtain ⟨rJ, hrJ, _, hJ⟩ := exists_owned_continuousOn_inverseTangentSliceMetricJacobian_ball
    data hclean howner alpha hx (canonicalTargetToAmbient data hclean x)
  have hbase : (rankSelectedOrthogonalProductChart data.forward
      (hclean.1.of_le (by norm_num)) x x).2 = p0.snd := by
    have hp : WithLp.ofLp p0 = rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x x :=
      congrFun (rankSelectedProductCoordinate_eq_chart data.forward
        (hclean.1.of_le (by norm_num)) x) x
    exact (congrArg Prod.snd hp).symm
  rw [hbase] at hC hJ
  let r := min rD (min rC rJ) / 2
  have hpos : 0 < min rD (min rC rJ) := lt_min hrD (lt_min hrC hrJ)
  have hsub : closedBall p0.snd r ⊆ ball p0.snd (min rD (min rC rJ)) :=
    closedBall_subset_ball (half_lt_self hpos)
  have hsubD : closedBall p0.snd r ⊆ ball p0.snd rD :=
    hsub.trans (ball_subset_ball (min_le_left _ _))
  have hsubC : closedBall p0.snd r ⊆ ball p0.snd rC :=
    hsub.trans (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))
  have hsubJ : closedBall p0.snd r ⊆ ball p0.snd rJ :=
    hsub.trans (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨r, half_pos hpos, ?_, ?_⟩
  · have hc : ContinuousOn (inverseTangentSlice data hclean x) (closedBall p0.snd r) :=
      fun t ht => (hC t (hsubC ht)).2.continuousAt.continuousWithinAt
    exact hc.congr (fun t ht => (hD t (hsubD ht)).1)
  · exact (hJ.mono hsubJ).congr (fun t ht => (hD t (hsubD ht)).2.2)

/-- A single positive radius supports both the actual Hausdorff pushforward
and every nonnegative measurable weighted area identity on all Borel subcells. -/
theorem exists_owned_actualZeroSlice_weighted_area
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (hx : x ∈ data.stratum alpha) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    let J := fun t => ENNReal.ofReal
      (normalGramFactor (actualTangentMap data hclean x (p0.fst, t)))
    ∃ r > 0, ∀ cell ⊆ closedBall p0.snd r, MeasurableSet cell →
      (∀ t ∈ cell, actualZeroSlice data hclean x t ∈ data.stratum alpha) ∧
      Measure.map (actualZeroSlice data hclean x)
        (((Measure.euclideanHausdorffMeasure n).restrict cell).withDensity J) =
          (Measure.euclideanHausdorffMeasure n).restrict (actualZeroSlice data hclean x '' cell) ∧
      ∀ w : NSRSAmbient d → ℝ≥0∞, Measurable w →
        (∫⁻ z in actualZeroSlice data hclean x '' cell, w z
          ∂(Measure.euclideanHausdorffMeasure n)) =
        ∫⁻ t in cell, J t * w (actualZeroSlice data hclean x t)
          ∂(Measure.euclideanHausdorffMeasure n) := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  obtain ⟨rA, hrA, _, hA⟩ := exists_owned_actualZeroSlice_area_formula
    data hclean x howner alpha hx
  obtain ⟨rC, hrC, hfc, hJC⟩ := exists_actualSlice_continuous_density_ball
    data hclean x howner alpha hx
  have hsubA : closedBall p0.snd (min rA rC) ⊆ closedBall p0.snd rA :=
    closedBall_subset_closedBall (min_le_left _ _)
  have hsubC : closedBall p0.snd (min rA rC) ⊆ closedBall p0.snd rC :=
    closedBall_subset_closedBall (min_le_right _ _)
  refine ⟨min rA rC, lt_min hrA hrC, ?_⟩
  intro cell hcell hmeas
  have hc := hfc.mono (hcell.trans hsubC)
  have hj := ENNReal.continuous_ofReal.comp_continuousOn (hJC.mono (hcell.trans hsubC))
  have hmap := map_density_of_subcell_area
    (Measure.euclideanHausdorffMeasure (Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (Measure.euclideanHausdorffMeasure (Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
    (actualZeroSlice data hclean x)
    (fun t => ENNReal.ofReal (normalGramFactor (actualTangentMap data hclean x (p0.fst, t))))
    hmeas hc (0 : NSRSAmbient d)
    (fun B hB hBm => (hA B (hB.trans (hcell.trans hsubA)) hBm).2)
  refine ⟨(hA cell (hcell.trans hsubA) hmeas).1, hmap, ?_⟩
  intro w hw
  exact weighted_of_map_density _ _ _ _ (hc.aemeasurable hmeas) (hj.aemeasurable hmeas)
    hmap w hw

#print axioms exists_owned_actualZeroSlice_weighted_area

end
end VPSP.P2ActualWeightedSliceArea
