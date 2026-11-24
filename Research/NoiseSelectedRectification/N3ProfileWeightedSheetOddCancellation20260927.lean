import Research.NoiseSelectedRectification.N2ProfileClassSheetSecondOrder20260927

/-! The two formal first-variation terms of a weighted physical profile
sheet are odd in the rescaled normal coordinate.  Integrability is explicit;
the weighted difference-quotient DCT is a separate theorem still required. -/

namespace VPSP.N3ProfileWeightedSheetOddCancellation20260927

open Filter MeasureTheory
open VPSP.P1PeriodicCleanFibreClass
open VPSP.N2ProfileClassSheetSecondOrder20260927
open VPSP.N2PeriodicExplicitSheetSecondOrderAtoms20260927

noncomputable section

/-- The linear normal Gaussian moment vanishes for every real coefficient,
including the profile-dependent positive coefficient. -/
theorem integral_gaussian_linear_odd_zero (b : ℝ) :
    (∫ u : ℝ, Real.exp (-(b * u ^ 2)) * u ∂volume) = 0 := by
  let f : ℝ → ℝ := fun u => Real.exp (-(b * u ^ 2)) * u
  have hneg : (∫ u : ℝ, f (-u) ∂volume) = ∫ u : ℝ, f u ∂volume := by
    exact integral_neg_eq_self (f := f) volume
  have hodd : (fun u : ℝ => f (-u)) = fun u => -f u := by
    funext u
    simp [f]
  rw [hodd, integral_neg] at hneg
  change -(∫ u : ℝ, f u ∂volume) = (∫ u : ℝ, f u ∂volume) at hneg
  linarith

/-- The kernel-variation term remains odd after multiplying by any tangent
trace `f₀(s)`.  Absolute integrability is an explicit caller obligation. -/
theorem integral_sheetVariation_mul_tangentTrace_eq_zero
    (profile : PeriodicSimpleRootProfile) (f₀ : ℝ → ℝ)
    (hint : Integrable (fun p : ℝ × ℝ =>
      sheetVariation profile p * f₀ p.1) volume) :
    (∫ p : ℝ × ℝ, sheetVariation profile p * f₀ p.1 ∂volume) = 0 := by
  rw [Measure.volume_eq_prod]
  rw [integral_prod _ (by simpa only [Measure.volume_eq_prod] using hint)]
  have hinner : ∀ s : ℝ,
      (∫ u : ℝ, sheetVariation profile (s, u) * f₀ s ∂volume) = 0 := by
    intro s
    simp_rw [sheetVariation, sheetLimit_explicit]
    have hnorm : (fun u : ℝ =>
        (Real.exp (-(s ^ 2) / 2) *
          Real.exp (-(u ^ 2 * (profile.g s ^ 2 + 1)) / 2) * u ^ 3) * f₀ s) =
        (fun u : ℝ => (Real.exp (-(s ^ 2) / 2) * f₀ s) *
          (Real.exp (-(((profile.g s ^ 2 + 1) / 2) * u ^ 2)) * u ^ 3)) := by
      funext u
      have hexp : -(u ^ 2 * (profile.g s ^ 2 + 1)) / 2 =
          -(((profile.g s ^ 2 + 1) / 2) * u ^ 2) := by ring
      rw [hexp]
      ring
    rw [hnorm, integral_const_mul, integral_gaussian_cubic_odd_zero, mul_zero]
  simp [hinner]

/-- The normal derivative of the test contributes an odd linear normal
moment.  It therefore cannot create an order-ε² sheet coefficient. -/
theorem integral_sheetLimit_normal_mul_tangentTrace_eq_zero
    (profile : PeriodicSimpleRootProfile) (f₁ : ℝ → ℝ)
    (hint : Integrable (fun p : ℝ × ℝ =>
      sheetLimit profile p * p.2 * f₁ p.1) volume) :
    (∫ p : ℝ × ℝ, sheetLimit profile p * p.2 * f₁ p.1 ∂volume) = 0 := by
  rw [Measure.volume_eq_prod]
  rw [integral_prod _ (by simpa only [Measure.volume_eq_prod] using hint)]
  have hinner : ∀ s : ℝ,
      (∫ u : ℝ, sheetLimit profile (s, u) * u * f₁ s ∂volume) = 0 := by
    intro s
    simp_rw [sheetLimit_explicit]
    have hnorm : (fun u : ℝ =>
        (Real.exp (-(s ^ 2) / 2) *
          Real.exp (-(u ^ 2 * (profile.g s ^ 2 + 1)) / 2) * u) * f₁ s) =
        (fun u : ℝ => (Real.exp (-(s ^ 2) / 2) * f₁ s) *
          (Real.exp (-(((profile.g s ^ 2 + 1) / 2) * u ^ 2)) * u)) := by
      funext u
      have hexp : -(u ^ 2 * (profile.g s ^ 2 + 1)) / 2 =
          -(((profile.g s ^ 2 + 1) / 2) * u ^ 2) := by ring
      rw [hexp]
      ring
    rw [hnorm, integral_const_mul, integral_gaussian_linear_odd_zero, mul_zero]
  simp [hinner]

/-- Both possible weighted sheet first-variation terms cancel together.
This does not assert convergence of the finite-noise weighted quotient. -/
theorem integral_formal_weighted_sheet_firstVariation_eq_zero
    (profile : PeriodicSimpleRootProfile) (f₀ f₁ : ℝ → ℝ)
    (h₀ : Integrable (fun p : ℝ × ℝ =>
      sheetVariation profile p * f₀ p.1) volume)
    (h₁ : Integrable (fun p : ℝ × ℝ =>
      sheetLimit profile p * p.2 * f₁ p.1) volume) :
    (∫ p : ℝ × ℝ,
      sheetVariation profile p * f₀ p.1 +
        sheetLimit profile p * p.2 * f₁ p.1 ∂volume) = 0 := by
  rw [integral_add h₀ h₁,
    integral_sheetVariation_mul_tangentTrace_eq_zero profile f₀ h₀,
    integral_sheetLimit_normal_mul_tangentTrace_eq_zero profile f₁ h₁,
    add_zero]

end
end VPSP.N3ProfileWeightedSheetOddCancellation20260927

#print axioms VPSP.N3ProfileWeightedSheetOddCancellation20260927.integral_gaussian_linear_odd_zero
#print axioms VPSP.N3ProfileWeightedSheetOddCancellation20260927.integral_formal_weighted_sheet_firstVariation_eq_zero
