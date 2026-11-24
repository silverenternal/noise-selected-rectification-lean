import Research.NoiseSelectedRectification.P3FiniteNoiseEnergyDomination

namespace VPSP.P3FiniteNoiseObservableComposition

open Filter Topology MeasureTheory Set
open VPSP.P3FiniteNoiseEnergyDomination
open VPSP.P3FiniteNoiseCenteredSource

noncomputable section

/-- Finite-noise observable composition combined with the energy domination
-- bound: under the standard hypotheses of `normalizedEnergyLikelihood_centered_and_continuousAt`,
-- the centered integrand `(φ x - P t) * D t x` is dominated in L¹ by an
-- explicit constant depending only on `C`, `A`, `ε`, and the numerator bound.
-- This stays purely local: no uniform-in-noise or global-time conclusion is
-- inferred, and every factor in the majorant is already witnessed in the
-- underlying module. -/
theorem finiteNoiseObservable_energyDomination_bound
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
    (0 < (∫ x, W t x ∂μ)) ∧
      (Integrable (fun x => (φ x - P t) * D t x) μ) ∧
      (∀ᵐ x ∂μ, ‖(φ x - P t) * D t x‖ ≤ (C + |P t|) * (A x / (2 * ε ^ 2))) := by
  intro W D P
  obtain ⟨hZpos, hInt, _, _⟩ :=
    normalizedEnergyLikelihood_centered_and_continuousAt μ hε hs hEmeas hE'meas
      hEnonneg hE'bound hA hderiv hφ hC hφbound
  have hst : t ∈ s := mem_of_mem_nhds hs
  refine ⟨hZpos, hInt, ?_⟩
  filter_upwards [hEnonneg, hE'bound, hφbound] with x hxEn hxE' hxφ
  have hD : ‖D t x‖ ≤ A x / (2 * ε ^ 2) :=
    norm_timeEnergyLikelihoodDerivative_le hε (hxEn t hst) (hxE' t hst)
  have hφc : ‖φ x - P t‖ ≤ C + |P t| := by
    calc
      ‖φ x - P t‖ ≤ ‖φ x‖ + ‖(P t : ℝ)‖ := norm_sub_le _ _
      _ ≤ C + |P t| := by
        simpa [Real.norm_eq_abs] using add_le_add hxφ (le_rfl : (|P t| : ℝ) ≤ |P t|)
  calc
    ‖(φ x - P t) * D t x‖
        = ‖φ x - P t‖ * ‖D t x‖ := by
          simp [norm_mul]
    _ ≤ (C + |P t|) * (A x / (2 * ε ^ 2)) :=
      mul_le_mul hφc hD (norm_nonneg _) (by positivity)

/-- Affine post-processing preserves the finite-noise normalized observable
source formula. This is a purely local composition atom: all hypotheses on the
underlying normalized observable remain explicit, and no uniform-in-noise or
global-time conclusion is inferred. -/
theorem affine_normalizedEnergyLikelihood_centered_and_continuousAt
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] [NeZero μ]
    {E E' : ℝ → α → ℝ} {ε t : ℝ} {s : Set ℝ} {A φ : α → ℝ} {C : ℝ}
    {a b : ℝ}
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
      HasDerivAt (fun r => a * P r + b)
        (a * ((∫ x, (φ x - P t) * D t x ∂μ) / (∫ x, W t x ∂μ))) t ∧
      ContinuousAt (fun r => a * P r + b) t := by
  dsimp only
  obtain ⟨hZ, hInt, hP, hCont⟩ :=
    normalizedEnergyLikelihood_centered_and_continuousAt μ hε hs hEmeas hE'meas
      hEnonneg hE'bound hA hderiv hφ hC hφbound
  refine ⟨hZ, hInt, ?_, ?_⟩
  · simpa only [smul_eq_mul] using (hP.const_mul a).add_const b
  · exact (continuousAt_const.mul hCont).add continuousAt_const

end

end VPSP.P3FiniteNoiseObservableComposition

#print axioms VPSP.P3FiniteNoiseObservableComposition.affine_normalizedEnergyLikelihood_centered_and_continuousAt
#print axioms VPSP.P3FiniteNoiseObservableComposition.finiteNoiseObservable_energyDomination_bound
