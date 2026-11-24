import Research.NoiseSelectedRectification.P3FiniteNoiseCenteredSource

/-! Finite-noise energy estimates supplying the centered-source interface.
The derivative majorant retains its explicit inverse-square noise factor. -/

namespace VPSP.P3FiniteNoiseEnergyDomination

open Filter Topology MeasureTheory Set
open VPSP.P3FiniteNoiseCenteredSource

noncomputable section

theorem norm_timeEnergyLikelihood_le_one
    {α : Type*} {E : ℝ → α → ℝ} {ε t : ℝ} {x : α}
    (hE : 0 ≤ E t x) : ‖timeEnergyLikelihood E ε t x‖ ≤ 1 := by
  rw [timeEnergyLikelihood, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hE)
    (mul_nonneg (by norm_num) (sq_nonneg ε)))

theorem norm_timeEnergyLikelihoodDerivative_le
    {α : Type*} {E E' : ℝ → α → ℝ} {ε t : ℝ} {x : α} {A : ℝ}
    (hε : 0 < ε) (hE : 0 ≤ E t x) (hE' : ‖E' t x‖ ≤ A) :
    ‖timeEnergyLikelihoodDerivative E E' ε t x‖ ≤ A / (2 * ε ^ 2) := by
  have hd : 0 < 2 * ε ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hε)
  rw [timeEnergyLikelihoodDerivative, norm_mul, norm_div, norm_neg,
    Real.norm_eq_abs (2 * ε ^ 2), abs_of_pos hd]
  calc
    ‖timeEnergyLikelihood E ε t x‖ * (‖E' t x‖ / (2 * ε ^ 2)) ≤
        1 * (‖E' t x‖ / (2 * ε ^ 2)) :=
      mul_le_mul_of_nonneg_right (norm_timeEnergyLikelihood_le_one hE)
        (div_nonneg (norm_nonneg _) hd.le)
    _ ≤ A / (2 * ε ^ 2) := by
      simpa using div_le_div_of_nonneg_right hE' hd.le

/-- On a finite nonzero reference measure, a measurable nonnegative energy
has finite and strictly positive evidence at every fixed noise scale. -/
theorem integrable_and_integral_pos_timeEnergyLikelihood
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] [NeZero μ]
    {E : ℝ → α → ℝ} {ε t : ℝ}
    (hEmeas : AEStronglyMeasurable (E t) μ)
    (hE : ∀ᵐ x ∂μ, 0 ≤ E t x) :
    Integrable (timeEnergyLikelihood E ε t) μ ∧
      0 < ∫ x, timeEnergyLikelihood E ε t x ∂μ := by
  have hmeas : AEStronglyMeasurable (timeEnergyLikelihood E ε t) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable (hEmeas.neg.div₀ aestronglyMeasurable_const)
  have hint : Integrable (timeEnergyLikelihood E ε t) μ := by
    apply (integrable_const (1 : ℝ)).mono' hmeas
    filter_upwards [hE] with x hx
    exact norm_timeEnergyLikelihood_le_one hx
  exact ⟨hint, integral_exp_pos hint⟩

/-- Nonnegative energy and a local integrable bound on its temporal derivative
supply the finite-noise centered-source formula and time continuity. The
evidence positivity and likelihood-derivative majorant are conclusions of the
energy estimates, rather than independent posterior assumptions. -/
theorem normalizedEnergyLikelihood_centered_and_continuousAt
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] [NeZero μ]
    {E E' : ℝ → α → ℝ} {ε t : ℝ} {s : Set ℝ} {A φ : α → ℝ} {C : ℝ}
    (hε : 0 < ε) (hs : s ∈ 𝓝 t)
    (hEmeas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (E r) μ)
    (hE'meas : AEStronglyMeasurable (E' t) μ)
    (hEnonneg : ∀ᵐ x ∂μ, ∀ r ∈ s, 0 ≤ E r x)
    (hE'bound : ∀ᵐ x ∂μ, ∀ r ∈ s, ‖E' r x‖ ≤ A x)
    (hA : Integrable A μ)
    (hderiv : ∀ᵐ x ∂μ, ∀ r ∈ s, HasDerivAt (fun u => E u x) (E' r x) r)
    (hφ : AEStronglyMeasurable φ μ) (hC : 0 ≤ C)
    (hφbound : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) :
    let W := timeEnergyLikelihood E ε
    let D := timeEnergyLikelihoodDerivative E E' ε
    let P := fun r => (∫ x, φ x * W r x ∂μ) / (∫ x, W r x ∂μ)
    0 < (∫ x, W t x ∂μ) ∧
      Integrable (fun x => (φ x - P t) * D t x) μ ∧
      HasDerivAt P ((∫ x, (φ x - P t) * D t x ∂μ) / (∫ x, W t x ∂μ)) t ∧
      ContinuousAt P t := by
  dsimp only
  have hst : t ∈ s := mem_of_mem_nhds hs
  have hWmeas : ∀ᶠ r in 𝓝 t,
      AEStronglyMeasurable (timeEnergyLikelihood E ε r) μ := by
    filter_upwards [hEmeas] with r hr
    exact Real.continuous_exp.comp_aestronglyMeasurable (hr.neg.div₀ aestronglyMeasurable_const)
  have hEt : ∀ᵐ x ∂μ, 0 ≤ E t x := hEnonneg.mono fun x hx => hx t hst
  obtain ⟨hWint, hZpos⟩ := integrable_and_integral_pos_timeEnergyLikelihood μ
    (hEmeas.self_of_nhds) hEt (ε := ε)
  have hDmeas : AEStronglyMeasurable (timeEnergyLikelihoodDerivative E E' ε t) μ :=
    (hWmeas.self_of_nhds).mul (hE'meas.neg.div₀ aestronglyMeasurable_const)
  have hbound : ∀ᵐ x ∂μ, ∀ r ∈ s,
      ‖timeEnergyLikelihoodDerivative E E' ε r x‖ ≤ A x / (2 * ε ^ 2) := by
    filter_upwards [hEnonneg, hE'bound] with x hx hx'
    intro r hr
    exact norm_timeEnergyLikelihoodDerivative_le hε (hx r hr) (hx' r hr)
  obtain ⟨hcenter, hsource⟩ := hasDerivAt_normalizedEnergyLikelihood_centered μ
    hs hWmeas hWint hDmeas hbound (hA.div_const _) hderiv hφ hC hφbound hZpos.ne'
  exact ⟨hZpos, hcenter, hsource, hsource.continuousAt⟩

end

end VPSP.P3FiniteNoiseEnergyDomination

#print axioms VPSP.P3FiniteNoiseEnergyDomination.norm_timeEnergyLikelihood_le_one
#print axioms VPSP.P3FiniteNoiseEnergyDomination.norm_timeEnergyLikelihoodDerivative_le
#print axioms VPSP.P3FiniteNoiseEnergyDomination.integrable_and_integral_pos_timeEnergyLikelihood
#print axioms VPSP.P3FiniteNoiseEnergyDomination.normalizedEnergyLikelihood_centered_and_continuousAt
