import Research.NoiseSelectedRectification.R7LiteralWeightedNormalFibreMap20260923

/-! Finite-mass discharge for the literal R7 weighted normal fibre. -/
namespace VPSP.R7LiteralWeightedNormalFibreMap20260923
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
open VPSP.R7LogTailScalarGaussianNormalizer
open VPSP.R7FiniteNormalScaleMap20260923
noncomputable section

lemma scalarStandardGaussianDensity_integrable :
    Integrable scalarStandardGaussianDensity volume := by
  unfold scalarStandardGaussianDensity
  have h := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  apply h.congr
  filter_upwards [] with x
  ring_nf

lemma scalarLogTailFibreLikelihood_le_one (a eps y : ℝ) :
    scalarLogTailFibreLikelihood a eps y ≤ 1 := by
  unfold scalarLogTailFibreLikelihood
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg (sq_nonneg (a / eps)) (sq_nonneg y)))
    (show (0 : ℝ) ≤ 2 by norm_num)

lemma literalFibreWeight_integrable (a eps : ℝ) :
    Integrable (literalFibreWeight a eps) volume := by
  refine scalarStandardGaussianDensity_integrable.mono'
    (measurable_literalFibreWeight a eps).aestronglyMeasurable ?_
  filter_upwards [] with y
  rw [Real.norm_eq_abs, abs_of_nonneg (literalFibreWeight_nonneg a eps y)]
  exact mul_le_of_le_one_right (by
    unfold scalarStandardGaussianDensity
    positivity) (scalarLogTailFibreLikelihood_le_one a eps y)

lemma literal_weightedSource_finite (a eps : ℝ) (J : Set ℝ) :
    IsFiniteMeasure (weightedSource a eps (literalFibreWeight a eps) J) := by
  unfold weightedSource
  letI : IsFiniteMeasure (volume.withDensity fun y => ENNReal.ofReal (literalFibreWeight a eps y)) :=
    isFiniteMeasure_withDensity_ofReal (literalFibreWeight_integrable a eps).hasFiniteIntegral
  infer_instance

lemma literal_weightedTarget_finite (a eps : ℝ) (ha : 0 < a) (heps : 0 < eps) (J : Set ℝ) :
    IsFiniteMeasure (weightedTarget a eps (literalFibreWeight a eps) J) := by
  have hscale : eps / a ≠ 0 := ne_of_gt (div_pos heps ha)
  have hint : Integrable (fun u : ℝ => (eps / a) * literalFibreWeight a eps (eps / a * u)) volume := by
    exact ((integrable_comp_mul_left_iff (literalFibreWeight a eps) hscale).mpr
      (literalFibreWeight_integrable a eps)).const_mul (eps / a)
  unfold weightedTarget
  letI : IsFiniteMeasure (volume.withDensity fun u =>
      ENNReal.ofReal ((eps / a) * literalFibreWeight a eps (eps / a * u))) :=
    isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral
  infer_instance

/-- The literal R7 Gaussian-likelihood fibre has an unconditional finite-window
`ENNReal` normal-coordinate pushforward formula. -/
theorem map_literalFibre_normalScale_eq_target (a eps : ℝ) (J : Set ℝ)
    (ha : 0 < a) (heps : 0 < eps) (hJ : MeasurableSet J) :
    Measure.map (normalScaleMap a eps) (weightedSource a eps (literalFibreWeight a eps) J) =
      weightedTarget a eps (literalFibreWeight a eps) J := by
  apply map_literalFibre_normalScale_eq_target_of_finite a eps J ha heps hJ
  · exact (literal_weightedSource_finite a eps J).measure_univ_lt_top.ne
  · exact (literal_weightedTarget_finite a eps ha heps J).measure_univ_lt_top.ne
end
end VPSP.R7LiteralWeightedNormalFibreMap20260923
#print axioms VPSP.R7LiteralWeightedNormalFibreMap20260923.map_literalFibre_normalScale_eq_target
