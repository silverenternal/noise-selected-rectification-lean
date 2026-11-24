import Research.NoiseSelectedRectification.R7NonlinearQuarticPhaseCutoff
import Research.NoiseSelectedRectification.R7AffineFixedMatrixSmallNoiseStability

/-!
# Small-noise disappearance of a quartic normal correction

In standard normal coordinates, take `εₙ = (n+1)⁻¹` and the nonlinear phase
`b*u² + c*εₙ²*u⁴`.  This file proves that its full unnormalised mass converges
to the quadratic Gaussian mass.  It is a literal dominated-convergence result:
the quartic correction is nonnegative and the fixed Gaussian core is the
integrable majorant.

It remains a one-dimensional fixed local model.  No claim is made here about
identifying a general R7 phase, branches with moving charts, or TV convergence.
-/

namespace VPSP.R7NonlinearQuarticPhaseSmallNoise

open MeasureTheory Filter Topology
open VPSP.R7NonlinearQuarticPhaseCutoff
open VPSP.R7AffineFixedMatrixSmallNoiseStability

noncomputable section

/-- The concrete reciprocal small-noise schedule. -/
def reciprocalNoise (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- A nonlinear quartic phase after normal-coordinate small-noise scaling. -/
def scaledQuarticPhaseDensity (b c : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  quarticPhaseDensity b (c * reciprocalNoise n ^ 2) u

theorem tendsto_reciprocalNoiseSq_zero :
    Tendsto (fun n : ℕ => reciprocalNoise n ^ 2) atTop (𝓝 0) := by
  simpa [reciprocalNoise] using
    (tendsto_reciprocalNoise_zero.pow 2 :
      Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 (0 ^ 2)))

/-- At every fixed normal coordinate, the scaled nonlinear density tends to
its quadratic Gaussian core. -/
theorem tendsto_scaledQuarticPhaseDensity_quadratic {b c u : ℝ} :
    Tendsto (fun n : ℕ => scaledQuarticPhaseDensity b c n u)
      atTop (𝓝 (Real.exp (-b * u ^ 2))) := by
  have hcoeff : Tendsto (fun n : ℕ => c * reciprocalNoise n ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c)).mul
      tendsto_reciprocalNoiseSq_zero)
  have hexp := Real.continuous_exp.tendsto (-(b * u ^ 2))
  have hphase : Tendsto (fun n : ℕ =>
      -(b * u ^ 2 + (c * reciprocalNoise n ^ 2) * u ^ 4))
      atTop (𝓝 (-(b * u ^ 2))) := by
    simpa using (tendsto_const_nhds.add (hcoeff.mul tendsto_const_nhds)).neg
  simpa [scaledQuarticPhaseDensity, quarticPhaseDensity, Function.comp_def] using hexp.comp hphase

/-- The scaled nonlinear densities are all dominated by their common quadratic
Gaussian core. -/
theorem norm_scaledQuarticPhaseDensity_le_quadratic {b c : ℝ} (hc : 0 ≤ c)
    (n : ℕ) (u : ℝ) :
    ‖scaledQuarticPhaseDensity b c n u‖ ≤ Real.exp (-b * u ^ 2) := by
  have heps : 0 ≤ reciprocalNoise n ^ 2 := sq_nonneg _
  have hpow : 0 ≤ u ^ 4 := by positivity
  have hnonneg : 0 ≤ (c * reciprocalNoise n ^ 2) * u ^ 4 := mul_nonneg (mul_nonneg hc heps) hpow
  have hle : -(b * u ^ 2 + (c * reciprocalNoise n ^ 2) * u ^ 4) ≤ -b * u ^ 2 := by
    linarith
  unfold scaledQuarticPhaseDensity quarticPhaseDensity
  change |Real.exp (-(b * u ^ 2 + (c * reciprocalNoise n ^ 2) * u ^ 4))| ≤ _
  rw [abs_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr hle

/-- The complete unnormalised nonlinear normal mass converges under the
reciprocal small-noise schedule to the exact quadratic Gaussian mass. -/
theorem tendsto_integral_scaledQuarticPhaseDensity_quadratic {b c : ℝ}
    (hb : 0 < b) (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ => ∫ u : ℝ, scaledQuarticPhaseDensity b c n u)
      atTop (𝓝 (∫ u : ℝ, Real.exp (-b * u ^ 2))) := by
  let g : ℝ → ℝ := fun u => Real.exp (-b * u ^ 2)
  have hg : Integrable g := by
    simpa [g] using (integrable_exp_neg_mul_sq hb)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (scaledQuarticPhaseDensity b c n) := by
    intro n
    unfold scaledQuarticPhaseDensity quarticPhaseDensity
    exact (by fun_prop : Continuous (fun u : ℝ =>
      Real.exp (-(b * u ^ 2 + (c * reciprocalNoise n ^ 2) * u ^ 4)))).aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∀ᵐ u : ℝ, ‖scaledQuarticPhaseDensity b c n u‖ ≤ g u := by
    intro n
    filter_upwards with u
    simpa [g] using norm_scaledQuarticPhaseDensity_le_quadratic hc n u
  have hlim : ∀ᵐ u : ℝ, Tendsto (fun n : ℕ => scaledQuarticPhaseDensity b c n u)
      atTop (𝓝 (g u)) := by
    filter_upwards with u
    simpa [g] using (tendsto_scaledQuarticPhaseDensity_quadratic (b := b) (c := c) (u := u))
  simpa only using tendsto_integral_filter_of_dominated_convergence
    g (Filter.Eventually.of_forall hmeas) (Filter.Eventually.of_forall hbound) hg hlim

end
end VPSP.R7NonlinearQuarticPhaseSmallNoise

#print axioms VPSP.R7NonlinearQuarticPhaseSmallNoise.tendsto_scaledQuarticPhaseDensity_quadratic
#print axioms VPSP.R7NonlinearQuarticPhaseSmallNoise.tendsto_integral_scaledQuarticPhaseDensity_quadratic
