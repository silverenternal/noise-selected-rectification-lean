import Research.NoiseSelectedRectification.P2NSRSFixedLevelHausdorffBounds
import Research.NoiseSelectedRectification.P2StrictDerivativeMetricCell

/-! # Fixed-chart local comparison with the derivative image

The nonlinear chart stays fixed. We compare its image with the image under
its injective derivative, whose rectangular volume is already known.
This is a local bound, not a nonlinear area equality.
-/
namespace VPSP.P2FixedChartLinearImageComparison

open Filter MeasureTheory Module Set Topology
open scoped ENNReal NNReal
open VPSP.P2NSRSFixedLevelHausdorffBounds

noncomputable section

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Relative linearization at any point of a fixed immersion. -/
theorem exists_closedBall_relative_secant_remainder [FiniteDimensional ℝ E]
    {f : E → F} {L : E →L[ℝ] F} {x : E}
    (h : HasStrictFDerivAt f L x) (hL : Function.Injective L)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ u ∈ Metric.closedBall x r, ∀ v ∈ Metric.closedBall x r,
      ‖f u - f v - L (u - v)‖ ≤ δ * ‖L (u - v)‖ := by
  obtain ⟨K, hK, hanti⟩ := L.toLinearMap.injective_iff_antilipschitz.mp hL
  have hKreal : 0 < (K : ℝ) := hK
  obtain ⟨r, hr, hrem⟩ :=
    VPSP.P2StrictDerivativeMetricCell.HasStrictFDerivAt.exists_closedBall_secant_remainder
      h (δ / K) (div_pos hδ hKreal)
  refine ⟨r, hr, ?_⟩
  intro u hu v hv
  have hnorm : ‖u - v‖ ≤ (K : ℝ) * ‖L (u - v)‖ := by
    have hd : dist u v ≤ (K : ℝ) * dist (L u) (L v) := hanti.le_mul_dist u v
    simpa only [dist_eq_norm, map_sub] using hd
  calc
    _ ≤ (δ / K) * ‖u - v‖ := hrem u hu v hv
    _ ≤ (δ / K) * ((K : ℝ) * ‖L (u - v)‖) :=
      mul_le_mul_of_nonneg_left hnorm (div_nonneg hδ.le hKreal.le)
    _ = δ * ‖L (u - v)‖ := by field_simp

/-- The secant comparison is with the fixed derivative, not an isometry. -/
theorem relative_secants_of_remainder
    {f : E → F} {L : E →L[ℝ] F} {s : Set E} {δ : ℝ}
    (hrem : ∀ u ∈ s, ∀ v ∈ s,
      ‖f u - f v - L (u - v)‖ ≤ δ * ‖L (u - v)‖) :
    ∀ u ∈ s, ∀ v ∈ s,
      (1 - δ) * ‖L (u - v)‖ ≤ ‖f u - f v‖ ∧
      ‖f u - f v‖ ≤ (1 + δ) * ‖L (u - v)‖ := by
  intro u hu v hv
  have hr := hrem u hu v hv
  have hupper := norm_sub_le (f u - f v - L (u - v)) (-L (u - v))
  have hlower := norm_sub_le (f u - f v) (f u - f v - L (u - v))
  simp only [sub_neg_eq_add, sub_add_cancel, norm_neg, sub_sub_cancel] at hupper hlower
  constructor <;> linarith

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Transfer between literal images using a secant comparison. -/
theorem hausdorffMeasure_image_le_of_relative_secant
    [MeasurableSpace F] [BorelSpace F]
    (f g : E → F) (s : Set E) (hg : Set.InjOn g s) (K : ℝ≥0)
    (hbound : ∀ u ∈ s, ∀ v ∈ s, ‖f u - f v‖ ≤ K * ‖g u - g v‖)
    {n : ℝ} (hn : 0 ≤ n) :
    μH[n] (f '' s) ≤ (K : ℝ≥0∞) ^ n * μH[n] (g '' s) := by
  let q := fun y => f (selectedInverseOnImage g s y)
  have hq : LipschitzOnWith K q (g '' s) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro y ⟨u, hu, rfl⟩ z ⟨v, hv, rfl⟩
    dsimp only [q]
    rw [selectedInverseOnImage_apply_image g s hg hu,
      selectedInverseOnImage_apply_image g s hg hv, dist_eq_norm, dist_eq_norm]
    exact hbound u hu v hv
  have himage : q '' (g '' s) = f '' s := by
    ext z
    constructor
    · rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨u, hu, ?_⟩
      dsimp only [q]
      rw [selectedInverseOnImage_apply_image g s hg hu]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨g u, ⟨u, hu, rfl⟩, ?_⟩
      dsimp only [q]
      rw [selectedInverseOnImage_apply_image g s hg hu]
  simpa only [himage] using hq.hausdorffMeasure_image_le hn

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- The same image comparison in the project's Euclidean normalization. -/
theorem euclideanHausdorffMeasure_image_le_of_relative_secant
    [MeasurableSpace F] [BorelSpace F]
    (f g : E → F) (s : Set E) (hg : Set.InjOn g s) (K : ℝ≥0)
    (hbound : ∀ u ∈ s, ∀ v ∈ s, ‖f u - f v‖ ≤ K * ‖g u - g v‖)
    (n : ℕ) :
    μHE[n] (f '' s) ≤ (K : ℝ≥0∞) ^ (n : ℝ) * μHE[n] (g '' s) := by
  have hraw := hausdorffMeasure_image_le_of_relative_secant f g s hg K hbound
    (n := (n : ℝ)) (by positivity)
  rw [Measure.euclideanHausdorffMeasure_def]
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  calc
    _ ≤ Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[(n : ℝ)] *
        ((K : ℝ≥0∞) ^ (n : ℝ) * μH[(n : ℝ)] (g '' s)) :=
      mul_le_mul_right hraw _
    _ = _ := by ac_rfl

/-- Every strict immersion germ has a radius chosen before the subcell and
retains the frozen rectangular Jacobian in both bounds. -/
theorem exists_closedBall_frozenJacobian_bounds
    {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]
    {f : U → V} {L : U →L[ℝ] V} {x : U}
    (h : HasStrictFDerivAt f L x) (hL : Function.Injective L)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ r > 0, ∀ s ⊆ Metric.closedBall x r,
      Set.InjOn f s ∧
      μHE[finrank ℝ U] (f '' s) ≤
        (Real.toNNReal (1 + δ) : ℝ≥0∞) ^ (finrank ℝ U : ℝ) *
          (ENNReal.ofReal L.toLinearMap.normDet * μHE[finrank ℝ U] s) ∧
      ENNReal.ofReal L.toLinearMap.normDet * μHE[finrank ℝ U] s ≤
        (Real.toNNReal (1 - δ)⁻¹ : ℝ≥0∞) ^ (finrank ℝ U : ℝ) *
          μHE[finrank ℝ U] (f '' s) := by
  obtain ⟨r, hr, hrem⟩ := exists_closedBall_relative_secant_remainder h hL hδ
  have hsec := relative_secants_of_remainder hrem
  refine ⟨r, hr, ?_⟩
  intro s hs
  have hLinj : Set.InjOn L s := hL.injOn
  have hfinj : Set.InjOn f s := by
    intro u hu v hv huv
    have hh := (hsec u (hs hu) v (hs hv)).1
    rw [huv, sub_self, norm_zero] at hh
    have hz : ‖L (u - v)‖ = 0 := by nlinarith [norm_nonneg (L (u - v))]
    apply hL
    exact sub_eq_zero.mp (by simpa only [map_sub] using norm_eq_zero.mp hz)
  refine ⟨hfinj, ?_, ?_⟩
  · have hbound : ∀ u ∈ s, ∀ v ∈ s,
        ‖f u - f v‖ ≤ (Real.toNNReal (1 + δ) : ℝ) * ‖L u - L v‖ := by
      intro u hu v hv
      rw [Real.coe_toNNReal _ (by linarith), ← map_sub]
      exact (hsec u (hs hu) v (hs hv)).2
    have hh := euclideanHausdorffMeasure_image_le_of_relative_secant
      f L s hLinj (Real.toNNReal (1 + δ)) hbound (finrank ℝ U)
    rw [show L '' s = L.toLinearMap '' s from rfl,
      LinearMap.euclideanHausdorffMeasure_image] at hh
    exact hh
  · have hbound : ∀ u ∈ s, ∀ v ∈ s,
        ‖L u - L v‖ ≤ (Real.toNNReal (1 - δ)⁻¹ : ℝ) * ‖f u - f v‖ := by
      intro u hu v hv
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr (by linarith)), ← map_sub]
      have hh := (hsec u (hs hu) v (hs hv)).1
      exact (le_inv_mul_iff₀ (by linarith : 0 < 1 - δ)).mpr hh
    have hh := euclideanHausdorffMeasure_image_le_of_relative_secant
      L f s hfinj (Real.toNNReal (1 - δ)⁻¹) hbound (finrank ℝ U)
    rw [show L '' s = L.toLinearMap '' s from rfl,
      LinearMap.euclideanHausdorffMeasure_image] at hh
    exact hh

open VPSP.P1CleanStratumLocalGeometry VPSP.P1ProjectedDerivativeRankChart VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSFixedLevelSlice VPSP.P2NSRSStratumOwnership

/-- One actual owned chart has frozen-Jacobian comparisons at every point of
one fixed open neighborhood. The chart itself is never recentered. -/
theorem exists_owned_fixedChart_everyPoint_frozenJacobian_bounds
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
    ∃ r > 0, ∀ u ∈ Metric.ball base r,
      inverseTangentSlice data hclean x u ∈ data.stratum alpha ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ ρ > 0, ∀ s ⊆ Metric.closedBall u ρ,
        Set.InjOn (inverseTangentSlice data hclean x) s ∧
        μHE[n] (inverseTangentSlice data hclean x '' s) ≤
          (Real.toNNReal (1 + δ) : ℝ≥0∞) ^ (n : ℝ) *
            (ENNReal.ofReal (inverseTangentSliceMetricJacobian data hclean x u) * μHE[n] s) ∧
        ENNReal.ofReal (inverseTangentSliceMetricJacobian data hclean x u) * μHE[n] s ≤
          (Real.toNNReal (1 - δ)⁻¹ : ℝ≥0∞) ^ (n : ℝ) *
            μHE[n] (inverseTangentSlice data hclean x '' s) := by
  dsimp only
  obtain ⟨r₁, hr₁, hc1⟩ := exists_owned_c1_inverseTangentSlice_ball
    data hclean howner alpha hx target_to_ambient
  obtain ⟨r₂, hr₂, hwindow⟩ := exists_owned_closedBall_inverseTangentSliceMetricJacobian_window
    data hclean howner alpha hx target_to_ambient (1 / 2) (by norm_num)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  intro u hu
  have hu₁ := Metric.ball_subset_ball (min_le_left r₁ r₂) hu
  have hu₂ := Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_right r₁ r₂) hu)
  refine ⟨(hc1 u hu₁).1, ?_⟩
  intro δ hδ hδ₁
  have hstrict := (hc1 u hu₁).2.hasStrictFDerivAt (by norm_num)
  have hpos := inverseTangentSliceMetricJacobian_pos_of_window data hclean x u
    (1 / 2) (by norm_num) (hwindow u hu₂).2
  have hinj : Function.Injective (fderiv ℝ (inverseTangentSlice data hclean x) u) :=
    (((fderiv ℝ (inverseTangentSlice data hclean x) u).toLinearMap.normDet_ne_zero_tfae).out
      0 4).mp (ne_of_gt hpos)
  exact exists_closedBall_frozenJacobian_bounds hstrict hinj hδ hδ₁

end
end VPSP.P2FixedChartLinearImageComparison

#print axioms VPSP.P2FixedChartLinearImageComparison.exists_closedBall_frozenJacobian_bounds


#print axioms VPSP.P2FixedChartLinearImageComparison.exists_owned_fixedChart_everyPoint_frozenJacobian_bounds
