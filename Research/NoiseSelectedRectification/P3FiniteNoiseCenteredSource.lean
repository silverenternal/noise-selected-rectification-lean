import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Centered source of a finite-noise normalized kernel

Local domination is explicit. This file does not assert that its bounds are
uniform as noise vanishes or instantiate a time-dependent NSR-S fibre.
-/

namespace VPSP.P3FiniteNoiseCenteredSource

open Filter Topology MeasureTheory Set

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- A bounded observable of a locally dominated differentiable kernel has a
finite centered-source derivative after normalization. Neither the numerator
integral derivative nor the normalized derivative is assumed. -/
theorem hasDerivAt_normalizedIntegral_centered
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {W D : ℝ → α → ℝ} {t : ℝ} {s : Set ℝ} {B φ : α → ℝ} {C : ℝ}
    (hs : s ∈ 𝓝 t)
    (hWmeas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (W r) μ)
    (hWint : Integrable (W t) μ)
    (hDmeas : AEStronglyMeasurable (D t) μ)
    (hbound : ∀ᵐ x ∂μ, ∀ r ∈ s, ‖D r x‖ ≤ B x)
    (hB : Integrable B μ)
    (hderiv : ∀ᵐ x ∂μ, ∀ r ∈ s, HasDerivAt (fun u => W u x) (D r x) r)
    (hφ : AEStronglyMeasurable φ μ) (hC : 0 ≤ C)
    (hφbound : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C)
    (hZ : (∫ x, W t x ∂μ) ≠ 0) :
    Integrable (fun x => (φ x - (∫ y, φ y * W t y ∂μ) / (∫ y, W t y ∂μ)) *
      D t x) μ ∧
    HasDerivAt
      (fun r => (∫ x, φ x * W r x ∂μ) / (∫ x, W r x ∂μ))
      ((∫ x, (φ x - (∫ y, φ y * W t y ∂μ) / (∫ y, W t y ∂μ)) *
        D t x ∂μ) / (∫ x, W t x ∂μ)) t := by
  have hboundedMul : ∀ {f : α → ℝ}, Integrable f μ →
      Integrable (fun x => φ x * f x) μ := by
    intro f hf
    refine (hf.norm.const_mul C).mono' (hφ.mul hf.aestronglyMeasurable) ?_
    filter_upwards [hφbound] with x hx
    simpa only [norm_mul] using mul_le_mul_of_nonneg_right hx (norm_nonneg (f x))
  obtain ⟨hDint, hZD⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hWmeas hWint hDmeas hbound hB hderiv
  have hNWmeas : ∀ᶠ r in 𝓝 t,
      AEStronglyMeasurable (fun x => φ x * W r x) μ :=
    hWmeas.mono fun r hr => hφ.mul hr
  have hNbound : ∀ᵐ x ∂μ, ∀ r ∈ s, ‖φ x * D r x‖ ≤ C * B x := by
    filter_upwards [hφbound, hbound] with x hx hDx
    intro r hr
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hDx r hr) hC)
  have hNderiv : ∀ᵐ x ∂μ, ∀ r ∈ s,
      HasDerivAt (fun u => φ x * W u x) (φ x * D r x) r := by
    filter_upwards [hderiv] with x hx
    intro r hr
    exact (hx r hr).const_mul (φ x)
  obtain ⟨hNDint, hND⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hNWmeas (hboundedMul hWint) (hφ.mul hDmeas) hNbound (hB.const_mul C) hNderiv
  let A := (∫ x, φ x * W t x ∂μ) / (∫ x, W t x ∂μ)
  have hcenter : Integrable (fun x => (φ x - A) * D t x) μ := by
    convert hNDint.sub (hDint.const_mul A) using 1
    ext x
    exact sub_mul (φ x) A (D t x)
  refine ⟨hcenter, ?_⟩
  have hsource : (∫ x, (φ x - A) * D t x ∂μ) =
      (∫ x, φ x * D t x ∂μ) - A * (∫ x, D t x ∂μ) := by
    simp_rw [sub_mul]
    rw [integral_sub hNDint (hDint.const_mul A), integral_const_mul]
  have hquot := hND.div hZD hZ
  convert hquot using 1 <;> try rfl
  rw [hsource]
  dsimp [A]
  field_simp

/-- Exact pointwise derivative of the finite-noise energy likelihood. The
noise parameter is held fixed. Downstream Gaussian estimates use positive
noise; Lean's total division also makes this scalar identity valid at zero. -/
theorem hasDerivAt_energyLikelihood
    {E : ℝ → ℝ} {E' t ε : ℝ} (hE : HasDerivAt E E' t) :
    HasDerivAt (fun r => Real.exp (-E r / (2 * ε ^ 2)))
      (Real.exp (-E t / (2 * ε ^ 2)) * (-E' / (2 * ε ^ 2))) t := by
  simpa only [Pi.neg_apply] using (hE.neg.div_const (2 * ε ^ 2)).exp


/-- Physical energy likelihood at a fixed noise scale. -/
def timeEnergyLikelihood {α : Type*} (E : ℝ → α → ℝ) (ε t : ℝ) (x : α) : ℝ :=
  Real.exp (-E t x / (2 * ε ^ 2))

/-- Its pointwise temporal derivative, retaining the explicit noise factor. -/
def timeEnergyLikelihoodDerivative {α : Type*}
    (E E' : ℝ → α → ℝ) (ε t : ℝ) (x : α) : ℝ :=
  timeEnergyLikelihood E ε t x * (-E' t x / (2 * ε ^ 2))

/-- The normalized finite-noise energy posterior has a finite centered weak
source once the displayed derivative admits a local integrable majorant.
The factor `ε⁻²` remains visible in `timeEnergyLikelihoodDerivative`; no
bound uniform in noise is inferred. -/
theorem hasDerivAt_normalizedEnergyLikelihood_centered
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {E E' : ℝ → α → ℝ} {ε t : ℝ} {s : Set ℝ} {B φ : α → ℝ} {C : ℝ}
    (hs : s ∈ 𝓝 t)
    (hWmeas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (timeEnergyLikelihood E ε r) μ)
    (hWint : Integrable (timeEnergyLikelihood E ε t) μ)
    (hDmeas : AEStronglyMeasurable (timeEnergyLikelihoodDerivative E E' ε t) μ)
    (hbound : ∀ᵐ x ∂μ, ∀ r ∈ s, ‖timeEnergyLikelihoodDerivative E E' ε r x‖ ≤ B x)
    (hB : Integrable B μ)
    (hE : ∀ᵐ x ∂μ, ∀ r ∈ s, HasDerivAt (fun u => E u x) (E' r x) r)
    (hφ : AEStronglyMeasurable φ μ) (hC : 0 ≤ C)
    (hφbound : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C)
    (hZ : (∫ x, timeEnergyLikelihood E ε t x ∂μ) ≠ 0) :
    let W := timeEnergyLikelihood E ε
    let D := timeEnergyLikelihoodDerivative E E' ε
    Integrable (fun x => (φ x - (∫ y, φ y * W t y ∂μ) / (∫ y, W t y ∂μ)) *
      D t x) μ ∧
    HasDerivAt
      (fun r => (∫ x, φ x * W r x ∂μ) / (∫ x, W r x ∂μ))
      ((∫ x, (φ x - (∫ y, φ y * W t y ∂μ) / (∫ y, W t y ∂μ)) *
        D t x ∂μ) / (∫ x, W t x ∂μ)) t := by
  apply hasDerivAt_normalizedIntegral_centered μ hs hWmeas hWint hDmeas
    hbound hB _ hφ hC hφbound hZ
  filter_upwards [hE] with x hx
  intro r hr
  exact hasDerivAt_energyLikelihood (hx r hr)

end

end VPSP.P3FiniteNoiseCenteredSource

#print axioms VPSP.P3FiniteNoiseCenteredSource.hasDerivAt_normalizedIntegral_centered
#print axioms VPSP.P3FiniteNoiseCenteredSource.hasDerivAt_energyLikelihood

#print axioms VPSP.P3FiniteNoiseCenteredSource.hasDerivAt_normalizedEnergyLikelihood_centered
