import Research.NoiseSelectedRectification.P2RectangleGaussianLower

/-!
# Moving normal-slab product-volume lower bound

This is the finite-dimensional volume half of the R2 moving-slab argument.
It works in the actual ambient coordinates transported by an arbitrary
continuous linear equivalence, keeps a fixed tangent ball, and restricts the
normal coordinate to the noise-radius ball.  Consequently its lower order is
exactly the normal dimension.  It does not assert that such a moving product
set is an owned nonlinear inverse cell.
-/

namespace VPSP.R2MovingNormalSlabProductVolume

open MeasureTheory Set Metric
open VPSP.P2RectangleGaussianLower

noncomputable section

variable {E A T : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [MeasurableSpace T] [BorelSpace T]

/-- A fixed tangent ball times the noise-radius normal ball has a positive
Gaussian lower profile of precisely the normal rank, even after transport by
an arbitrary continuous linear equivalence. -/
theorem exists_movingNormalSlab_gaussianIntegral_ge_noise_pow
    (e : E ≃L[ℝ] A × T) (a0 : A) (t0 : T) {s L : ℝ}
    (hs : 0 < s) (hL : 0 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ s →
      c * epsilon ^ Module.finrank ℝ A ≤
        ∫ w in e ⁻¹' (closedBall a0 epsilon ×ˢ closedBall t0 s),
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
      measure_ball_lt_top.ne
  have htangent : 0 < volume.real (closedBall t0 s) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume t0 hs).ne'
      measure_closedBall_lt_top.ne
  let c := (h : ℝ) * (Real.exp (-(L ^ 2 / 2)) * volume.real (ball (0 : A) 1)) *
    volume.real (closedBall t0 s)
  refine ⟨c, mul_pos (mul_pos hh (mul_pos (Real.exp_pos _) hnormal)) htangent, ?_⟩
  intro epsilon hepsilon hsmall
  let g := fun a : A => Real.exp (-((L * ‖a - a0‖) ^ 2) / (2 * epsilon ^ 2))
  have htransport :
      (∫ w in e ⁻¹' (closedBall a0 epsilon ×ˢ closedBall t0 s), g (e w).fst) =
        (h : ℝ) * ((∫ a in closedBall a0 epsilon, g a) *
          volume.real (closedBall t0 s)) := by
    have hm := e.toHomeomorph.measurableEmbedding.setIntegral_map
      (μ := (volume : Measure E)) (fun p => g p.fst)
        (closedBall a0 epsilon ×ˢ closedBall t0 s)
    change (∫ p in closedBall a0 epsilon ×ˢ closedBall t0 s, g p.fst ∂Measure.map e volume) =
      ∫ w in e ⁻¹' (closedBall a0 epsilon ×ˢ closedBall t0 s), g (e w).fst at hm
    rw [hmap, Measure.restrict_smul, integral_smul_nnreal_measure] at hm
    rw [← hm]
    congr 1
    simpa only [mul_one, integral_const, smul_eq_mul, mul_one,
      Measure.real, Measure.restrict_apply_univ, Measure.volume_eq_prod] using
      (setIntegral_prod_mul g (fun _ : T => (1 : ℝ))
        (closedBall a0 epsilon) (closedBall t0 s)
        (μ := (volume : Measure A)) (ν := (volume : Measure T)))
  rw [htransport]
  have hnormal_bound := normalGaussian_integral_ge_noise_pow a0 hepsilon hL
    hepsilon (le_refl epsilon)
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hnormal_bound htangent.le) hh.le
  simpa only [c, g, mul_assoc, mul_comm, mul_left_comm] using hmul

end
end VPSP.R2MovingNormalSlabProductVolume

#print axioms VPSP.R2MovingNormalSlabProductVolume.exists_movingNormalSlab_gaussianIntegral_ge_noise_pow
