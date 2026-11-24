import Research.NoiseSelectedRectification.P2NSRSFixedLevelHausdorffBounds

/-!
# Area-squeeze neighborhoods stable under subdivision

The previous area-squeeze interface exports an arbitrary compact cell. This
module exports a positive-radius closed ball and estimates on all of its
measurable restrictions. It supplies a nonvacuous input for a later covering
argument, not a nonlinear area formula.
-/

namespace VPSP.P2NSRSAreaSqueezeNeighborhood

open Filter MeasureTheory Module Set Topology
open scoped ENNReal MeasureTheory NNReal
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSFixedLevelSlice
open VPSP.P2NSRSFixedLevelHausdorffBounds
open VPSP.P2NSRSStratumOwnership

noncomputable section

/-- A positive lower secant makes every restriction injective. -/
theorem injOn_of_pos_lower_secant
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : E → F} {s : Set E} {c : ℝ} (hc : 0 < c)
    (h : ∀ u ∈ s, ∀ v ∈ s, c * ‖u - v‖ ≤ ‖f u - f v‖) :
    Set.InjOn f s := by
  intro u hu v hv huv
  have hle : c * ‖u - v‖ ≤ 0 := by simpa [huv] using h u hu v hv
  have hz : ‖u - v‖ = 0 := by nlinarith [norm_nonneg (u - v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- One positive tangent radius preserves the remainder and the live
Jacobian window. Unlike an existential compact-cell statement, this exports
the neighborhood property needed for covering the fixed slice. -/
theorem exists_posRadius_owned_areaSqueeze_neighborhood
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    [MeasurableSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    [BorelSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d)
    (delta : ℝ) (hdelta : 0 < delta) (hdelta_lt_one : delta < 1) :
    let base := (rankSelectedOrthogonalProductChart data.forward
      (hclean.1.of_le (by norm_num)) x x).2
    ∃ r > 0,
      Metric.closedBall base r ∈ 𝓝 base ∧
      IsCompact (Metric.closedBall base r) ∧
      MeasurableSet (Metric.closedBall base r) ∧
      Set.InjOn (inverseTangentSlice data hclean x) (Metric.closedBall base r) ∧
      (∀ u ∈ Metric.closedBall base r,
        inverseTangentSlice data hclean x u ∈ data.stratum alpha ∧
        0 < inverseTangentSliceMetricJacobian data hclean x u ∧
        |inverseTangentSliceMetricJacobian data hclean x u - 1| < delta) ∧
      ContinuousOn (inverseTangentSliceMetricJacobian data hclean x)
        (Metric.closedBall base r) ∧
      inverseTangentSliceRemainderBound data hclean x delta (Metric.closedBall base r) := by
  dsimp only
  let base := (rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x x).2
  rcases exists_closedBall_inverseTangentSlice_remainder data hclean x delta hdelta with
    ⟨r₁, hr₁, hrem⟩
  rcases exists_owned_closedBall_inverseTangentSliceMetricJacobian_continuous_window
      data hclean howner alpha hx target_to_ambient delta hdelta with
    ⟨r₂, hr₂, hwindow, hcont⟩
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hsub₁ : Metric.closedBall base r ⊆ Metric.closedBall base r₁ :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hsub₂ : Metric.closedBall base r ⊆ Metric.closedBall base r₂ :=
    Metric.closedBall_subset_closedBall (min_le_right _ _)
  have hrem' : inverseTangentSliceRemainderBound data hclean x delta
      (Metric.closedBall base r) := by
    intro u hu v hv
    exact hrem u (hsub₁ hu) v (hsub₁ hv)
  refine ⟨r, hr, Metric.closedBall_mem_nhds _ hr, isCompact_closedBall _ _,
    Metric.isClosed_closedBall.measurableSet, ?_, ?_, hcont.mono hsub₂, hrem'⟩
  · exact injOn_of_pos_lower_secant (sub_pos.mpr hdelta_lt_one)
      (lower_secant_of_inverseTangentSlice_remainder data hclean x delta _ hrem')
  · intro u hu
    have hw := hwindow u (hsub₂ hu)
    exact ⟨hw.1, inverseTangentSliceMetricJacobian_pos_of_window
      data hclean x u delta hdelta_lt_one hw.2, hw.2⟩

/-- Every Borel subdivision of one positive-radius neighborhood inherits
the image-mass and Jacobian-integral squeezes. The radius is chosen before
the subcell, so this statement may be used after a disjoint refinement. -/
theorem exists_posRadius_areaSqueeze_on_all_measurable_subcells
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    [MeasurableSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    [BorelSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d)
    (delta : ℝ) (hdelta : 0 < delta) (hdelta_lt_one : delta < 1) :
    let base := (rankSelectedOrthogonalProductChart data.forward
      (hclean.1.of_le (by norm_num)) x x).2
    let n := finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    let μ := Measure.euclideanHausdorffMeasure n (X :=
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    let ν := Measure.euclideanHausdorffMeasure n (X := NSRSAmbient d)
    ∃ r > 0, Metric.closedBall base r ∈ 𝓝 base ∧
      ∀ cell ⊆ Metric.closedBall base r, MeasurableSet cell →
        Set.InjOn (inverseTangentSlice data hclean x) cell ∧
        (∀ u ∈ cell, inverseTangentSlice data hclean x u ∈ data.stratum alpha) ∧
        μ cell ≤ (Real.toNNReal (1 - delta)⁻¹ : ℝ≥0∞) ^ (n : ℝ) *
          ν ((inverseTangentSlice data hclean x) '' cell) ∧
        ν ((inverseTangentSlice data hclean x) '' cell) ≤
          (Real.toNNReal (1 + delta) : ℝ≥0∞) ^ (n : ℝ) * μ cell ∧
        AEMeasurable (fun u => ENNReal.ofReal
          (inverseTangentSliceMetricJacobian data hclean x u)) (μ.restrict cell) ∧
        ENNReal.ofReal (1 - delta) * μ cell ≤
          ∫⁻ u in cell, ENNReal.ofReal (inverseTangentSliceMetricJacobian data hclean x u) ∂μ ∧
        (∫⁻ u in cell, ENNReal.ofReal (inverseTangentSliceMetricJacobian data hclean x u) ∂μ) ≤
          ENNReal.ofReal (1 + delta) * μ cell := by
  dsimp only
  rcases exists_posRadius_owned_areaSqueeze_neighborhood data hclean howner alpha hx
      target_to_ambient delta hdelta hdelta_lt_one with
    ⟨r, hr, hnhds, _, _, hinj, howned, hcont, hrem⟩
  refine ⟨r, hr, hnhds, ?_⟩
  intro cell hsub hmeas
  have hinj' := hinj.mono hsub
  have hrem' : inverseTangentSliceRemainderBound data hclean x delta cell := by
    intro u hu v hv
    exact hrem u (hsub hu) v (hsub hv)
  have hwindow : ∀ u ∈ cell,
      |inverseTangentSliceMetricJacobian data hclean x u - 1| < delta := by
    intro u hu
    exact (howned u (hsub hu)).2.2
  have hupper := upper_secant_of_inverseTangentSlice_remainder data hclean x delta cell hrem'
  have hlip : LipschitzOnWith (Real.toNNReal (1 + delta))
      (inverseTangentSlice data hclean x) cell := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u hu v hv
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal (1 + delta) (by linarith)]
    exact hupper u hu v hv
  refine ⟨hinj', (fun u hu => (howned u (hsub hu)).1), ?_, ?_, ?_, ?_⟩
  · exact euclideanHausdorffMeasure_inverseTangentSlice_domain_le_image_of_lower_secant
      data hclean x cell (1 - delta) (sub_pos.mpr hdelta_lt_one) hinj'
      (lower_secant_of_inverseTangentSlice_remainder data hclean x delta cell hrem')
  · exact euclideanHausdorffMeasure_inverseTangentSlice_image_le_of_lipschitz
      data hclean x _ cell hlip
  · exact ((hcont.mono hsub).aemeasurable hmeas).ennreal_ofReal
  · constructor
    · rw [← MeasureTheory.setLIntegral_const]
      apply MeasureTheory.lintegral_mono_ae
      filter_upwards [MeasureTheory.ae_restrict_mem hmeas] with u hu
      apply ENNReal.ofReal_le_ofReal
      exact (inverseTangentSliceMetricJacobian_bounds_of_window
        data hclean x u delta (hwindow u hu)).1.le
    · rw [← MeasureTheory.setLIntegral_const]
      apply MeasureTheory.lintegral_mono_ae
      filter_upwards [MeasureTheory.ae_restrict_mem hmeas] with u hu
      apply ENNReal.ofReal_le_ofReal
      exact (inverseTangentSliceMetricJacobian_bounds_of_window
        data hclean x u delta (hwindow u hu)).2.le

end
end VPSP.P2NSRSAreaSqueezeNeighborhood

#print axioms VPSP.P2NSRSAreaSqueezeNeighborhood.exists_posRadius_owned_areaSqueeze_neighborhood
#print axioms VPSP.P2NSRSAreaSqueezeNeighborhood.exists_posRadius_areaSqueeze_on_all_measurable_subcells
