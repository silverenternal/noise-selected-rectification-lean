import Research.NoiseSelectedRectification.P2FixedChartLinearImageComparison
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

namespace VPSP.P2ContinuousJacobianComparison
open Filter MeasureTheory Set Module Topology
open scoped ENNReal NNReal
open VPSP.P2FixedChartLinearImageComparison
noncomputable section

/-- Continuity of a positive density gives a relative integral window on
all measurable subcells of one radius chosen before the subcell. -/
theorem exists_closedBall_relative_integral_window
    {E : Type*} [MetricSpace E] [MeasurableSpace E] {μ : Measure E}
    {J : E → ℝ} {x : E} (hc : ContinuousAt J x) (hJ : 0 < J x)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ r > 0, ∀ s ⊆ Metric.closedBall x r, MeasurableSet s →
      ENNReal.ofReal (1 - δ) * (ENNReal.ofReal (J x) * μ s) ≤
        ∫⁻ u in s, ENNReal.ofReal (J u) ∂μ ∧
      (∫⁻ u in s, ENNReal.ofReal (J u) ∂μ) ≤
        ENNReal.ofReal (1 + δ) * (ENNReal.ofReal (J x) * μ s) := by
  have hnear : J ⁻¹' Metric.ball (J x) (δ * J x) ∈ 𝓝 x :=
    hc.preimage_mem_nhds (Metric.ball_mem_nhds _ (mul_pos hδ hJ))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro s hs hmeas
  have hw : ∀ u ∈ s, (1 - δ) * J x ≤ J u ∧ J u ≤ (1 + δ) * J x := by
    intro u hu
    have hu' : u ∈ Metric.ball x r :=
      Metric.mem_ball.mpr ((hs hu).trans_lt (half_lt_self hr))
    have hh := hball hu'
    rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at hh
    have hab := abs_lt.mp hh
    constructor <;> nlinarith
  constructor
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith : 0 ≤ 1 - δ),
      ← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hmeas] with u hu
    exact ENNReal.ofReal_le_ofReal (hw u hu).1
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith : 0 ≤ 1 + δ),
      ← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hmeas] with u hu
    exact ENNReal.ofReal_le_ofReal (hw u hu).2

/-- Combine the proved frozen derivative image bounds with continuity of
its actual Jacobian field; no nonlinear area equality is assumed. -/
theorem exists_closedBall_image_integral_comparison
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    {f : E → F} {x : E}
    (h : HasStrictFDerivAt f (fderiv ℝ f x) x)
    (hinj : Function.Injective (fderiv ℝ f x))
    (hc : ContinuousAt (fun u => (fderiv ℝ f u).toLinearMap.normDet) x)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ r > 0, ∀ s ⊆ Metric.closedBall x r, MeasurableSet s →
      μHE[finrank ℝ E] (f '' s) ≤
        ((Real.toNNReal (1 + δ) : ℝ≥0∞) ^ (finrank ℝ E : ℝ) *
          (ENNReal.ofReal (1 - δ))⁻¹) *
          (∫⁻ u in s, ENNReal.ofReal (fderiv ℝ f u).toLinearMap.normDet
            ∂(Measure.euclideanHausdorffMeasure (finrank ℝ E))) ∧
      (∫⁻ u in s, ENNReal.ofReal (fderiv ℝ f u).toLinearMap.normDet
        ∂(Measure.euclideanHausdorffMeasure (finrank ℝ E))) ≤
        (ENNReal.ofReal (1 + δ) *
          (Real.toNNReal (1 - δ)⁻¹ : ℝ≥0∞) ^ (finrank ℝ E : ℝ)) *
          μHE[finrank ℝ E] (f '' s) := by
  have hJne : (fderiv ℝ f x).toLinearMap.normDet ≠ 0 :=
    (((fderiv ℝ f x).toLinearMap.normDet_ne_zero_tfae).out 0 4).mpr hinj
  have hJ : 0 < (fderiv ℝ f x).toLinearMap.normDet :=
    lt_of_le_of_ne (LinearMap.normDet_nonneg _) (Ne.symm hJne)
  obtain ⟨r₁, hr₁, hmass⟩ := exists_closedBall_frozenJacobian_bounds h hinj hδ hδ₁
  obtain ⟨r₂, hr₂, hint⟩ := exists_closedBall_relative_integral_window
    (μ := Measure.euclideanHausdorffMeasure (finrank ℝ E)) hc hJ hδ hδ₁
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  intro s hs hmeas
  have hm := hmass s (hs.trans (Metric.closedBall_subset_closedBall (min_le_left _ _)))
  have hi := hint s (hs.trans (Metric.closedBall_subset_closedBall (min_le_right _ _))) hmeas
  have ha₀ : ENNReal.ofReal (1 - δ) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
  have hcanc := ENNReal.inv_mul_cancel_left ha₀ ENNReal.ofReal_ne_top
    (b := ENNReal.ofReal (fderiv ℝ f x).toLinearMap.normDet * μHE[finrank ℝ E] s)
  constructor
  · calc
      _ ≤ _ := hm.2.1
      _ ≤ (Real.toNNReal (1 + δ) : ℝ≥0∞) ^ (finrank ℝ E : ℝ) *
          ((ENNReal.ofReal (1 - δ))⁻¹ *
            (∫⁻ u in s, ENNReal.ofReal (fderiv ℝ f u).toLinearMap.normDet
              ∂(Measure.euclideanHausdorffMeasure (finrank ℝ E)))) := by
        apply mul_le_mul_right
        rw [← hcanc]
        exact mul_le_mul_right hi.1 _
      _ = _ := by rw [mul_assoc]
  · calc
      _ ≤ _ := hi.2
      _ ≤ ENNReal.ofReal (1 + δ) *
          ((Real.toNNReal (1 - δ)⁻¹ : ℝ≥0∞) ^ (finrank ℝ E : ℝ) *
            μHE[finrank ℝ E] (f '' s)) := mul_le_mul_right hm.2.2 _
      _ = _ := by rw [mul_assoc]

open VPSP.P1CleanStratumLocalGeometry VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSCleanStratumCompatibility VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSFixedLevelSlice VPSP.P2NSRSStratumOwnership

/-- A fixed actual owned slice has local image/integral comparisons at every
point of a single open domain. Its Jacobian is derived from that same slice. -/
theorem exists_owned_fixedChart_everyPoint_image_integral_comparison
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
          NSRSAmbient d) :
    let base := (rankSelectedOrthogonalProductChart data.forward
      (hclean.1.of_le (by norm_num)) x x).2
    let n := finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    let μ := Measure.euclideanHausdorffMeasure n (X :=
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    ∃ r > 0, ∀ u ∈ Metric.ball base r,
      inverseTangentSlice data hclean x u ∈ data.stratum alpha ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ ρ > 0,
        ∀ s ⊆ Metric.closedBall u ρ, MeasurableSet s →
          μHE[n] (inverseTangentSlice data hclean x '' s) ≤
            ((Real.toNNReal (1 + δ) : ℝ≥0∞) ^ (n : ℝ) *
              (ENNReal.ofReal (1 - δ))⁻¹) *
              (∫⁻ v in s, ENNReal.ofReal (inverseTangentSliceMetricJacobian data hclean x v) ∂μ) ∧
          (∫⁻ v in s, ENNReal.ofReal (inverseTangentSliceMetricJacobian data hclean x v) ∂μ) ≤
            (ENNReal.ofReal (1 + δ) *
              (Real.toNNReal (1 - δ)⁻¹ : ℝ≥0∞) ^ (n : ℝ)) *
                μHE[n] (inverseTangentSlice data hclean x '' s) := by
  dsimp only
  obtain ⟨r₁, hr₁, hc1⟩ := exists_owned_c1_inverseTangentSlice_ball
    data hclean howner alpha hx target_to_ambient
  obtain ⟨r₂, hr₂, _, hcont⟩ := exists_owned_continuousOn_inverseTangentSliceMetricJacobian_ball
    data hclean howner alpha hx target_to_ambient
  obtain ⟨r₃, hr₃, hwindow⟩ := exists_owned_closedBall_inverseTangentSliceMetricJacobian_window
    data hclean howner alpha hx target_to_ambient (1 / 2) (by norm_num)
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), ?_⟩
  intro u hu
  have hu₁ := Metric.ball_subset_ball (min_le_left r₁ (min r₂ r₃)) hu
  have hu₂ := Metric.ball_subset_ball
    ((min_le_right r₁ (min r₂ r₃)).trans (min_le_left r₂ r₃)) hu
  have hu₃ := Metric.ball_subset_closedBall (Metric.ball_subset_ball
    ((min_le_right r₁ (min r₂ r₃)).trans (min_le_right r₂ r₃)) hu)
  refine ⟨(hc1 u hu₁).1, ?_⟩
  intro δ hδ hδ₁
  have hstrict := (hc1 u hu₁).2.hasStrictFDerivAt (by norm_num)
  have hpos := inverseTangentSliceMetricJacobian_pos_of_window data hclean x u
    (1 / 2) (by norm_num) (hwindow u hu₃).2
  have hinj : Function.Injective (fderiv ℝ (inverseTangentSlice data hclean x) u) :=
    (((fderiv ℝ (inverseTangentSlice data hclean x) u).toLinearMap.normDet_ne_zero_tfae).out
      0 4).mp (ne_of_gt hpos)
  have hcat := hcont.continuousAt (Metric.isOpen_ball.mem_nhds hu₂)
  exact exists_closedBall_image_integral_comparison hstrict hinj hcat hδ hδ₁

end
end VPSP.P2ContinuousJacobianComparison
#print axioms VPSP.P2ContinuousJacobianComparison.exists_closedBall_image_integral_comparison

#print axioms VPSP.P2ContinuousJacobianComparison.exists_owned_fixedChart_everyPoint_image_integral_comparison
