import Research.NoiseSelectedRectification.P2CompactCellGaussianScaling

namespace VPSP.P2RectangleGaussianLower

open MeasureTheory Set Metric

noncomputable section

variable {E A T : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [MeasurableSpace T] [BorelSpace T]

omit [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A] in
/-- On the noise-radius normal ball the Gaussian has a fixed positive lower
bound, including zero scale L and zero-dimensional normal spaces. -/
theorem gaussian_lower_on_noise_ball
    (a0 a : A) {L epsilon : ℝ} (hL : 0 ≤ L) (hepsilon : 0 < epsilon)
    (ha : a ∈ closedBall a0 epsilon) :
    Real.exp (-(L ^ 2 / 2)) ≤
      Real.exp (-((L * ‖a - a0‖) ^ 2) / (2 * epsilon ^ 2)) := by
  have hnorm : ‖a - a0‖ ≤ epsilon := by simpa [mem_closedBall, dist_eq_norm] using ha
  have hsq : (L * ‖a - a0‖) ^ 2 ≤ (L * epsilon) ^ 2 := by
    apply (sq_le_sq₀ (mul_nonneg hL (norm_nonneg _)) (mul_nonneg hL hepsilon.le)).mpr
    exact mul_le_mul_of_nonneg_left hnorm hL
  have hdiv := div_le_div_of_nonneg_right hsq (show 0 ≤ 2 * epsilon ^ 2 by positivity)
  have heq : (L * epsilon) ^ 2 / (2 * epsilon ^ 2) = L ^ 2 / 2 := by
    field_simp
  rw [heq] at hdiv
  apply Real.exp_le_exp.mpr
  simpa only [neg_div] using neg_le_neg hdiv

/-- The normal Gaussian integral on a fixed ball has a derived positive
coefficient times the exact rank power for every smaller positive noise. -/
theorem normalGaussian_integral_ge_noise_pow
    (a0 : A) {r L epsilon : ℝ} (_hr : 0 < r) (hL : 0 ≤ L)
    (hepsilon : 0 < epsilon) (hsmall : epsilon ≤ r) :
    Real.exp (-(L ^ 2 / 2)) * volume.real (ball (0 : A) 1) *
        epsilon ^ Module.finrank ℝ A ≤
      ∫ a in closedBall a0 r,
        Real.exp (-((L * ‖a - a0‖) ^ 2) / (2 * epsilon ^ 2)) := by
  let g := fun a : A => Real.exp (-((L * ‖a - a0‖) ^ 2) / (2 * epsilon ^ 2))
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hmono : (∫ a in closedBall a0 epsilon, g a) ≤ ∫ a in closedBall a0 r, g a :=
    setIntegral_mono_set (hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _))
      (Filter.Eventually.of_forall (closedBall_subset_closedBall hsmall))
  have hlower : (∫ _a in closedBall a0 epsilon, Real.exp (-(L ^ 2 / 2))) ≤
      ∫ a in closedBall a0 epsilon, g a := by
    apply integral_mono_ae
      (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with a ha
    exact gaussian_lower_on_noise_ball a0 a hL hepsilon ha
  have hvolume : volume.real (closedBall a0 epsilon) =
      epsilon ^ Module.finrank ℝ A * volume.real (ball (0 : A) 1) := by
    rw [Measure.real, Measure.addHaar_closedBall volume a0 hepsilon.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hepsilon.le _)]
    rfl
  rw [setIntegral_const, smul_eq_mul, hvolume] at hlower
  calc
    _ = (epsilon ^ Module.finrank ℝ A * volume.real (ball (0 : A) 1)) *
        Real.exp (-(L ^ 2 / 2)) := by ring
    _ ≤ ∫ a in closedBall a0 epsilon, g a := hlower
    _ ≤ _ := hmono

/-- The linear-coordinate rectangle Gaussian integral has a strictly
positive derived lower coefficient, with no prescribed integral bound. -/
theorem exists_rectangleGaussian_integral_ge_noise_pow
    (e : E ≃L[ℝ] A × T) (a0 : A) (t0 : T)
    {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ r →
      c * epsilon ^ Module.finrank ℝ A ≤
        ∫ w in e ⁻¹' (closedBall a0 r ×ˢ closedBall t0 r),
          Real.exp (-((L * ‖(e w).fst - a0‖) ^ 2) / (2 * epsilon ^ 2)) := by
  letI : (volume : Measure (A × T)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let h : NNReal := ((volume : Measure E).map e).addHaarScalarFactor
    (volume : Measure (A × T))
  have hmap : (volume : Measure E).map e = h • (volume : Measure (A × T)) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have hh : 0 < (h : ℝ) := by
    exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
      ((volume : Measure E).map e) (volume : Measure (A × T))
  have hnormal : 0 < volume.real (ball (0 : A) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne'
      (measure_ball_lt_top.ne)
  have htangent : 0 < volume.real (closedBall t0 r) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume t0 hr).ne'
      (measure_closedBall_lt_top.ne)
  let c := (h : ℝ) * (Real.exp (-(L ^ 2 / 2)) * volume.real (ball (0 : A) 1)) *
    volume.real (closedBall t0 r)
  refine ⟨c, mul_pos (mul_pos hh (mul_pos (Real.exp_pos _) hnormal)) htangent, ?_⟩
  intro epsilon hepsilon hsmall
  let g := fun a : A => Real.exp (-((L * ‖a - a0‖) ^ 2) / (2 * epsilon ^ 2))
  have htransport : (∫ w in e ⁻¹' (closedBall a0 r ×ˢ closedBall t0 r), g (e w).fst) =
      (h : ℝ) * ((∫ a in closedBall a0 r, g a) * volume.real (closedBall t0 r)) := by
    have hm := e.toHomeomorph.measurableEmbedding.setIntegral_map
      (μ := (volume : Measure E)) (fun p => g p.fst) (closedBall a0 r ×ˢ closedBall t0 r)
    change (∫ p in closedBall a0 r ×ˢ closedBall t0 r, g p.fst ∂Measure.map e volume) =
      ∫ w in e ⁻¹' (closedBall a0 r ×ˢ closedBall t0 r), g (e w).fst at hm
    rw [hmap, Measure.restrict_smul, integral_smul_nnreal_measure] at hm
    rw [← hm]
    congr 1
    simpa only [mul_one, integral_const, smul_eq_mul, mul_one,
      Measure.real, Measure.restrict_apply_univ, Measure.volume_eq_prod] using
      (setIntegral_prod_mul g (fun _ : T => (1 : ℝ)) (closedBall a0 r) (closedBall t0 r)
        (μ := (volume : Measure A)) (ν := (volume : Measure T)))
  rw [htransport]
  have hnormal_bound := normalGaussian_integral_ge_noise_pow a0 hr hL hepsilon hsmall
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hnormal_bound htangent.le) hh.le
  simpa only [c, g, mul_assoc, mul_comm, mul_left_comm] using hmul

end
end VPSP.P2RectangleGaussianLower

#print axioms VPSP.P2RectangleGaussianLower.gaussian_lower_on_noise_ball
#print axioms VPSP.P2RectangleGaussianLower.normalGaussian_integral_ge_noise_pow
#print axioms VPSP.P2RectangleGaussianLower.exists_rectangleGaussian_integral_ge_noise_pow
