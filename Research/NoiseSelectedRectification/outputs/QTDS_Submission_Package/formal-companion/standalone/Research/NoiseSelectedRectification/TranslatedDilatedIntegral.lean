import Research.NoiseSelectedRectification.TranslatedDilatedGaussianMass

/-!
# Translated-dilated Bochner integrals on the terminal chart

This file upgrades the scalar mass scaling to an exact change-of-variables
identity for arbitrary finite-dimensional Bochner-valued integrands.  It is
the measure-theoretic bridge needed to compare posterior numerators and
denominators on one fixed rescaled `xiBox`.
-/

namespace VPSP.TranslatedDilatedIntegral

open Set MeasureTheory
open VPSP.TranslatedDilatedGaussianMass
open VPSP.GaussianRadialTwistDifferential

noncomputable section

local instance : Measure.IsAddHaarMeasure volume (G := ℝ × ℝ) :=
  Measure.prod.instIsAddHaarMeasure _ _

private theorem measurableSet_xiBox (R : ℝ) : MeasurableSet (xiBox R) :=
  measurableSet_Icc.prod measurableSet_Icc

/-- Exact two-dimensional source-chart formula for a Bochner integral over a
translated box.  No integrability assumption is hidden: Mathlib's integral
convention and Haar change of variables make the identity unconditional. -/
theorem integral_localBox_eq_smul
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (ℝ × ℝ) → F) {ε : ℝ} (hε : 0 < ε)
    (x0 : ℝ × ℝ) (R : ℝ) :
    (∫ y in localBox x0 ε R, f y ∂volume) =
      ε ^ 2 • ∫ ξ in xiBox R, f (x0 + ε • ξ) ∂volume := by
  let h : (ℝ × ℝ) → F := fun y => (localBox x0 ε R).indicator f y
  let q : (ℝ × ℝ) → F := fun u => h (x0 + u)
  have htranslate : (∫ u, q u ∂volume) = ∫ y, h y ∂volume := by
    exact integral_add_left_eq_self h x0
  have hscale := Measure.integral_comp_smul volume q ε
  have hfinrank : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [hfinrank] at hscale
  have hinv : |(ε ^ 2)⁻¹| = (ε ^ 2)⁻¹ :=
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ε))
  rw [hinv] at hscale
  have hscaled : (∫ u, q u ∂volume) =
      ε ^ 2 • ∫ ξ, q (ε • ξ) ∂volume := by
    rw [hscale, smul_smul]
    simp [ne_of_gt hε]
  have hpoint : (fun ξ => q (ε • ξ)) =
      (fun ξ => (xiBox R).indicator (fun ξ => f (x0 + ε • ξ)) ξ) := by
    funext ξ
    have hmem : x0 + ε • ξ ∈ localBox x0 ε R ↔ ξ ∈ xiBox R :=
      add_smul_mem_localBox_iff hε
    by_cases hξ : ξ ∈ xiBox R
    · have hy : x0 + ε • ξ ∈ localBox x0 ε R := hmem.mpr hξ
      simp [q, h, hξ, hy]
    · have hy : x0 + ε • ξ ∉ localBox x0 ε R := fun h' => hξ (hmem.mp h')
      simp [q, h, hξ, hy]
  rw [← integral_indicator (measurableSet_localBox x0 ε R)]
  change (∫ y, h y ∂volume) = _
  rw [← htranslate, hscaled, hpoint]
  rw [integral_indicator (measurableSet_xiBox R)]

/-- Exact translated-dilated formula with the standard Gaussian source
measure retained as its true density. -/
theorem integral_localBox_standardGaussian_eq_smul
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (ℝ × ℝ) → F) {ε : ℝ} (hε : 0 < ε)
    (x0 : ℝ × ℝ) (R : ℝ) :
    (∫ y in localBox x0 ε R, f y ∂standardGaussianMeasure) =
      ε ^ 2 • ∫ ξ in xiBox R,
        (standardGaussianDensity (x0 + ε • ξ)).toReal •
          f (x0 + ε • ξ) ∂volume := by
  rw [standardGaussianMeasure]
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    standardGaussianDensity_measurable]
  · exact integral_localBox_eq_smul
      (fun y => (standardGaussianDensity y).toReal • f y) hε x0 R
  · filter_upwards with y
    exact ENNReal.ofReal_lt_top
  · exact measurableSet_localBox x0 ε R

end

end VPSP.TranslatedDilatedIntegral

#print axioms VPSP.TranslatedDilatedIntegral.integral_localBox_eq_smul
#print axioms VPSP.TranslatedDilatedIntegral.integral_localBox_standardGaussian_eq_smul
