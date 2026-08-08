import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Research.NoiseSelectedRectification.GaussianAngle

/-!
# First-Hermite skew multiplier

The scalar below is the multiplier obtained by the handwritten first variation
of exact Gaussian rectification on a skew-symmetric linear perturbation.  This
file proves that the explicit multiplier is strictly between zero and one.

It does not formalize the conditional-expectation/endpoint-ODE calculation
that identifies this scalar with the derivative of the full map operator.
-/

namespace VPSP.GaussianLinearSkewMultiplier

/-- Candidate finite-noise multiplier on a linear skew/rearrangement mode. -/
noncomputable def skewMultiplier (r : ℝ) : ℝ :=
  r * Real.arccos r / Real.sqrt (1 - r ^ 2)

theorem skewMultiplier_pos (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    0 < skewMultiplier r := by
  have harccos : 0 < Real.arccos r := Real.arccos_pos.mpr hr1
  have hradicand : 0 < 1 - r ^ 2 := by nlinarith
  rw [skewMultiplier]
  positivity

theorem skewMultiplier_lt_one (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    skewMultiplier r < 1 := by
  have harccos0 : 0 < Real.arccos r := Real.arccos_pos.mpr hr1
  have harccosHalf : Real.arccos r < Real.pi / 2 :=
    Real.arccos_lt_pi_div_two.mpr hr0
  have hcos : Real.cos (Real.arccos r) = r :=
    Real.cos_arccos (by linarith) hr1.le
  have htan := Real.lt_tan harccos0 harccosHalf
  rw [Real.tan_eq_sin_div_cos, hcos] at htan
  have hnumerator : r * Real.arccos r < Real.sin (Real.arccos r) := by
    have := (lt_div_iff₀ hr0).mp htan
    nlinarith
  rw [Real.sin_arccos] at hnumerator
  have hdenominator : 0 < Real.sqrt (1 - r ^ 2) := by
    rw [Real.sqrt_pos]
    nlinarith
  rw [skewMultiplier, div_lt_one hdenominator]
  exact hnumerator

theorem skewMultiplier_mem_Ioo (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    skewMultiplier r ∈ Set.Ioo 0 1 :=
  ⟨skewMultiplier_pos r hr0 hr1, skewMultiplier_lt_one r hr0 hr1⟩

/-- The skew multiplier is the exact derivative of the planar endpoint angle
at the Brenier angle.  This connects the scalar contraction theorem to the
already derived rectification angle map without using a formal Taylor series. -/
theorem hasDerivAt_phi_zero (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt (fun θ : ℝ => GaussianAngle.phi r θ) (skewMultiplier r) 0 := by
  have hrNeg : r ≠ -1 := by linarith
  have hrOne : r ≠ 1 := ne_of_lt hr1
  have hsin : HasDerivAt (fun θ : ℝ => r * Real.sin θ) r 0 := by
    simpa using (Real.hasDerivAt_sin 0).const_mul r
  have harg : HasDerivAt (fun θ : ℝ => r * Real.cos θ) 0 0 := by
    simpa using (Real.hasDerivAt_cos 0).const_mul r
  have hacos : HasDerivAt (fun θ : ℝ => Real.arccos (r * Real.cos θ)) 0 0 := by
    have houter : HasDerivAt Real.arccos
        (-(1 / Real.sqrt (1 - r ^ 2))) r :=
      Real.hasDerivAt_arccos hrNeg hrOne
    have houterAt : HasDerivAt Real.arccos
        (-(1 / Real.sqrt (1 - r ^ 2))) (r * Real.cos 0) := by
      simpa using houter
    change HasDerivAt (Real.arccos ∘ fun θ : ℝ => r * Real.cos θ) 0 0
    simpa only [mul_zero] using houterAt.comp 0 harg
  have hnum : HasDerivAt
      (fun θ : ℝ => r * Real.sin θ * Real.arccos (r * Real.cos θ))
      (r * Real.arccos r) 0 := by
    change HasDerivAt
      ((fun θ : ℝ => r * Real.sin θ) * fun θ : ℝ => Real.arccos (r * Real.cos θ))
      (r * Real.arccos r) 0
    simpa using hsin.mul hacos
  have hradicand : HasDerivAt
      (fun θ : ℝ => 1 - (r * Real.cos θ) ^ 2) 0 0 := by
    simpa using HasDerivAt.const_sub 1 (harg.pow 2)
  have hden : HasDerivAt
      (fun θ : ℝ => Real.sqrt (1 - (r * Real.cos θ) ^ 2)) 0 0 := by
    have hpositive : 1 - (r * Real.cos 0) ^ 2 ≠ 0 := by
      simp only [Real.cos_zero, mul_one]
      nlinarith
    simpa using hradicand.sqrt hpositive
  have hden_ne : Real.sqrt (1 - (r * Real.cos 0) ^ 2) ≠ 0 := by
    rw [Real.cos_zero, mul_one, Real.sqrt_ne_zero']
    nlinarith
  have hquotient := hnum.div hden hden_ne
  have hsqrt_ne : Real.sqrt (1 - r ^ 2) ≠ 0 := by
    rw [Real.sqrt_ne_zero']
    nlinarith
  unfold GaussianAngle.phi skewMultiplier
  have hfun :
      (fun θ : ℝ =>
        r * Real.sin θ * Real.arccos (r * Real.cos θ) /
          Real.sqrt (1 - r ^ 2 * Real.cos θ ^ 2)) =
      ((fun θ : ℝ => r * Real.sin θ * Real.arccos (r * Real.cos θ)) /
        fun θ : ℝ => Real.sqrt (1 - (r * Real.cos θ) ^ 2)) := by
    funext θ
    rw [show 1 - r ^ 2 * Real.cos θ ^ 2 = 1 - (r * Real.cos θ) ^ 2 by ring]
    rfl
  have hderiv :
      r * Real.arccos r / Real.sqrt (1 - r ^ 2) =
        (r * Real.arccos r * Real.sqrt (1 - (r * Real.cos 0) ^ 2) -
          r * Real.sin 0 * Real.arccos (r * Real.cos 0) * 0) /
          Real.sqrt (1 - (r * Real.cos 0) ^ 2) ^ 2 := by
    simp only [Real.sin_zero, mul_zero, zero_mul, sub_zero, Real.cos_zero, mul_one]
    field_simp [hsqrt_ne]
  rw [hfun, hderiv]
  exact hquotient

end VPSP.GaussianLinearSkewMultiplier

#print axioms VPSP.GaussianLinearSkewMultiplier.skewMultiplier_pos
#print axioms VPSP.GaussianLinearSkewMultiplier.skewMultiplier_lt_one
#print axioms VPSP.GaussianLinearSkewMultiplier.hasDerivAt_phi_zero
