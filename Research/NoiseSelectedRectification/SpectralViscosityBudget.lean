import Research.NoiseSelectedRectification.HermiteHodgeSpectrum

/-!
# Theorem-derived spectral viscosity budget

Assuming the rectification/Hodge bridge, a degree-`n` coexact amplitude evolves
as `E * exp (-spectralRate n * τ)`.  This file solves the inverse problem
exactly: how much accumulated viscosity is required to reduce a positive
amplitude `E` to a positive target `δ`?

The result is deliberately separated from FlowA runtime code.  It is a proved
scalar consequence of the candidate spectral law, but must not control an
experiment until the analytic bridge identifies that law with the real
rectification operator.
-/

namespace VPSP.SpectralViscosityBudget

open VPSP.HermiteHodgeSpectrum

/-- Accumulated slow time needed to reduce band amplitude `E` to `δ`. -/
noncomputable def requiredTime (n : ℕ) (E δ : ℝ) : ℝ :=
  Real.log (E / δ) / spectralRate n

/-- Predicted residual band amplitude after accumulated viscosity `τ`. -/
noncomputable def residualAmplitude (n : ℕ) (E τ : ℝ) : ℝ :=
  E * modeAmplitude n τ

theorem rate_ne_zero (n : ℕ) : spectralRate n ≠ 0 :=
  ne_of_gt (spectralRate_pos n)

/-- The inverse budget is exact, rather than a tunable upper bound. -/
theorem residualAmplitude_requiredTime_eq {n : ℕ} {E δ : ℝ}
    (hE : 0 < E) (hδ : 0 < δ) :
    residualAmplitude n E (requiredTime n E δ) = δ := by
  have hratio : 0 < E / δ := div_pos hE hδ
  have hrate := rate_ne_zero n
  unfold residualAmplitude modeAmplitude requiredTime
  have hexponent :
      -spectralRate n * (Real.log (E / δ) / spectralRate n) =
        -Real.log (E / δ) := by
    field_simp
  rw [hexponent, Real.exp_neg, Real.exp_log hratio]
  field_simp

/-- Any larger accumulated viscosity meets the same target. -/
theorem residualAmplitude_le_target {n : ℕ} {E δ τ : ℝ}
    (hE : 0 < E) (hδ : 0 < δ) (hbudget : requiredTime n E δ ≤ τ) :
    residualAmplitude n E τ ≤ δ := by
  have hrate : 0 < spectralRate n := spectralRate_pos n
  have hexp :
      Real.exp (-spectralRate n * τ) ≤
        Real.exp (-spectralRate n * requiredTime n E δ) := by
    rw [Real.exp_le_exp]
    nlinarith
  calc
    residualAmplitude n E τ = E * Real.exp (-spectralRate n * τ) := rfl
    _ ≤ E * Real.exp (-spectralRate n * requiredTime n E δ) :=
      mul_le_mul_of_nonneg_left hexp hE.le
    _ = residualAmplitude n E (requiredTime n E δ) := rfl
    _ = δ := residualAmplitude_requiredTime_eq hE hδ

/-- For a fixed error ratio, high-frequency modes require strictly less slow
time than low-frequency modes. -/
theorem requiredTime_strictly_decreases_degree {n m : ℕ} {E δ : ℝ}
    (hnm : n < m) (hδ : 0 < δ) (hδE : δ < E) :
    requiredTime m E δ < requiredTime n E δ := by
  have hlog : 0 < Real.log (E / δ) := by
    exact Real.log_pos ((one_lt_div hδ).mpr hδE)
  unfold requiredTime
  exact div_lt_div_of_pos_left hlog (spectralRate_pos n)
    (spectralRate_strictMono hnm)

end VPSP.SpectralViscosityBudget

#print axioms VPSP.SpectralViscosityBudget.residualAmplitude_requiredTime_eq
#print axioms VPSP.SpectralViscosityBudget.residualAmplitude_le_target
#print axioms VPSP.SpectralViscosityBudget.requiredTime_strictly_decreases_degree
