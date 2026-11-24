import Research.NoiseSelectedRectification.R7NonlinearQuarticPhaseSmallNoiseBranches

/-!
# L¹ (and total variation) convergence for a fixed quartic local phase

This is deliberately restricted to a single fixed one-dimensional phase.
-/

namespace VPSP.R7NonlinearQuarticPhaseTV

open MeasureTheory Filter Topology
open VPSP.R7NonlinearQuarticPhaseCutoff
open VPSP.R7NonlinearQuarticPhaseSmallNoise
open VPSP.R7NonlinearQuarticPhaseSmallNoiseBranches

noncomputable section

def quadraticDensity (b : ℝ) (u : ℝ) : ℝ := Real.exp (-b * u ^ 2)

def scaledDensity (b c : ℝ) (n : ℕ) : ℝ → ℝ :=
  scaledQuarticPhaseDensity b c n

def quadraticMass (b : ℝ) : ℝ := ∫ u : ℝ, quadraticDensity b u

def scaledMass (b c : ℝ) (n : ℕ) : ℝ := ∫ u : ℝ, scaledDensity b c n u

/-- The unnormalised fixed quartic densities converge in `L¹`. -/
theorem tendsto_integral_norm_scaledDensity_sub_quadraticDensity {b c : ℝ}
    (hb : 0 < b) (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ => ∫ u : ℝ, ‖scaledDensity b c n u - quadraticDensity b u‖)
      atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun u => quadraticDensity b u
  have hg : Integrable g := by
    simpa [g, quadraticDensity] using (integrable_exp_neg_mul_sq hb)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun u : ℝ =>
      ‖scaledDensity b c n u - quadraticDensity b u‖) := by
    intro n
    apply AEStronglyMeasurable.norm
    apply AEStronglyMeasurable.sub
    · unfold scaledDensity scaledQuarticPhaseDensity quarticPhaseDensity
      exact (by fun_prop : Continuous (fun u : ℝ =>
        Real.exp (-(b * u ^ 2 + (c * reciprocalNoise n ^ 2) * u ^ 4)))).aestronglyMeasurable
    · unfold quadraticDensity
      exact (by fun_prop : Continuous (fun u : ℝ => Real.exp (-b * u ^ 2))).aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∀ᵐ u : ℝ, ‖‖scaledDensity b c n u - quadraticDensity b u‖‖ ≤ 2 * g u := by
    intro n
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    refine norm_sub_le _ _ |>.trans ?_
    have h1 : ‖scaledDensity b c n u‖ ≤ g u := by
      simpa [scaledDensity, g, quadraticDensity] using
        norm_scaledQuarticPhaseDensity_le_quadratic hc n u
    have h2 : ‖quadraticDensity b u‖ = g u := by
      simp [g, quadraticDensity, abs_of_nonneg (Real.exp_nonneg _)]
    rw [h2]
    linarith
  have hlim : ∀ᵐ u : ℝ, Tendsto (fun n : ℕ =>
      ‖scaledDensity b c n u - quadraticDensity b u‖) atTop (𝓝 0) := by
    filter_upwards with u
    have h := tendsto_scaledQuarticPhaseDensity_quadratic (b := b) (c := c) (u := u)
    have hd := h.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => quadraticDensity b u)
      atTop (𝓝 (quadraticDensity b u)))
    simpa [scaledDensity, quadraticDensity] using hd.norm
  have h2g : Integrable (fun u : ℝ => 2 * g u) := hg.const_mul 2
  simpa using tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => 2 * g u) (Filter.Eventually.of_forall hmeas)
    (Filter.Eventually.of_forall hbound) h2g hlim

/-- The normalized density of the fixed rescaled quartic local model. -/
def normalizedScaledDensity (b c : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  scaledDensity b c n u / scaledMass b c n

/-- The normalized limiting quadratic density. -/
def normalizedQuadraticDensity (b : ℝ) (u : ℝ) : ℝ :=
  quadraticDensity b u / quadraticMass b

/-- **Fixed local `L¹` small-noise theorem.**  After normalizing each density
by its exact Lebesgue mass, the quartic local model converges in `L¹` to its
quadratic Gaussian core. -/
theorem tendsto_integral_norm_normalizedScaledDensity_sub_normalizedQuadraticDensity
    {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ => ∫ u : ℝ,
      ‖normalizedScaledDensity b c n u - normalizedQuadraticDensity b u‖)
      atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun u => quadraticDensity b u
  let m : ℝ := quadraticMass b
  have hg : Integrable g := by
    simpa [g, quadraticDensity] using (integrable_exp_neg_mul_sq hb)
  have hm_pos : 0 < m := by
    simpa [m, quadraticMass, quadraticDensity] using quadraticGaussianMass_pos hb
  have hm_ne : m ≠ 0 := ne_of_gt hm_pos
  have hmass : Tendsto (scaledMass b c) atTop (𝓝 m) := by
    change Tendsto (fun n : ℕ => ∫ u : ℝ, scaledQuarticPhaseDensity b c n u)
      atTop (𝓝 (∫ u : ℝ, Real.exp (-b * u ^ 2)))
    exact tendsto_integral_scaledQuarticPhaseDensity_quadratic hb hc
  have hlow : ∀ᶠ n : ℕ in atTop, m / 2 < scaledMass b c n := by
    apply (tendsto_order.1 hmass).1
    linarith
  have hmeas : ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable (fun u : ℝ =>
      ‖normalizedScaledDensity b c n u - normalizedQuadraticDensity b u‖) := by
    filter_upwards with n
    apply AEStronglyMeasurable.norm
    apply AEStronglyMeasurable.sub
    · unfold normalizedScaledDensity scaledDensity scaledQuarticPhaseDensity quarticPhaseDensity
      have h : AEStronglyMeasurable (fun u : ℝ =>
          Real.exp (-(b * u ^ 2 + (c * reciprocalNoise n ^ 2) * u ^ 4))) := by fun_prop
      simpa [div_eq_mul_inv] using h.mul_const (scaledMass b c n)⁻¹
    · unfold normalizedQuadraticDensity quadraticDensity
      have h : AEStronglyMeasurable (fun u : ℝ => Real.exp (-b * u ^ 2)) := by fun_prop
      simpa [div_eq_mul_inv] using h.mul_const (quadraticMass b)⁻¹
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ᵐ u : ℝ,
      ‖‖normalizedScaledDensity b c n u - normalizedQuadraticDensity b u‖‖ ≤ (3 / m) * g u := by
    filter_upwards [hlow] with n hn
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hsn_pos : 0 < scaledMass b c n := lt_trans (by linarith) hn
    have hfn_nonneg : 0 ≤ scaledDensity b c n u := by
      unfold scaledDensity scaledQuarticPhaseDensity quarticPhaseDensity
      exact Real.exp_nonneg _
    have hq_nonneg : 0 ≤ quadraticDensity b u := by
      unfold quadraticDensity
      exact Real.exp_nonneg _
    have hfn_le : scaledDensity b c n u ≤ g u := by
      have := norm_scaledQuarticPhaseDensity_le_quadratic (b := b) hc n u
      calc
        scaledDensity b c n u ≤ ‖scaledDensity b c n u‖ := by
          rw [Real.norm_eq_abs]
          exact le_abs_self _
        _ ≤ g u := by simpa [scaledDensity, g, quadraticDensity] using this
    have hfirst : scaledDensity b c n u / scaledMass b c n ≤ (2 / m) * g u := by
      apply (div_le_iff₀ hsn_pos).2
      have hcoef : 1 ≤ (2 / m) * scaledMass b c n := by
        rw [div_eq_mul_inv]
        have hmi : m * m⁻¹ = 1 := mul_inv_cancel₀ hm_ne
        nlinarith
      calc
        scaledDensity b c n u ≤ g u := hfn_le
        _ ≤ ((2 / m) * g u) * scaledMass b c n := by
          have hg0 : 0 ≤ g u := by simpa [g] using hq_nonneg
          nlinarith
        _ = (2 / m) * g u * scaledMass b c n := by ring
    have hsecond : quadraticDensity b u / m ≤ (1 / m) * g u := by
      change g u / m ≤ (1 / m) * g u
      rw [div_eq_mul_inv]
      simpa [one_div, mul_comm]
    calc
      ‖normalizedScaledDensity b c n u - normalizedQuadraticDensity b u‖
          ≤ ‖normalizedScaledDensity b c n u‖ + ‖normalizedQuadraticDensity b u‖ := norm_sub_le _ _
      _ = scaledDensity b c n u / scaledMass b c n + quadraticDensity b u / m := by
        unfold normalizedScaledDensity normalizedQuadraticDensity
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hfn_nonneg hsn_pos.le),
          Real.norm_eq_abs, abs_of_nonneg (div_nonneg hq_nonneg hm_pos.le)]
      _ ≤ (2 / m) * g u + (1 / m) * g u := add_le_add hfirst hsecond
      _ = (3 / m) * g u := by ring
  have hlim : ∀ᵐ u : ℝ, Tendsto (fun n : ℕ =>
      ‖normalizedScaledDensity b c n u - normalizedQuadraticDensity b u‖) atTop (𝓝 0) := by
    filter_upwards with u
    have hnum := tendsto_scaledQuarticPhaseDensity_quadratic (b := b) (c := c) (u := u)
    have hdiv : Tendsto (fun n : ℕ => scaledDensity b c n u / scaledMass b c n)
        atTop (𝓝 (quadraticDensity b u / m)) := by
      exact hnum.div hmass hm_ne
    simpa [normalizedScaledDensity, normalizedQuadraticDensity] using
      (hdiv.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => quadraticDensity b u / m)
        atTop (𝓝 (quadraticDensity b u / m)))).norm
  have hbound_int : Integrable (fun u : ℝ => (3 / m) * g u) := hg.const_mul _
  simpa using tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => (3 / m) * g u) hmeas hbound hbound_int hlim

/-- The total-variation distance of two explicitly displayed real densities,
written as one half of their `L¹` distance. -/
def normalizedQuarticTotalVariation (b c : ℝ) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∫ u : ℝ,
    ‖normalizedScaledDensity b c n u - normalizedQuadraticDensity b u‖

/-- The fixed normalized quartic local model converges in total variation to
its normalized quadratic Gaussian core. -/
theorem tendsto_normalizedQuarticTotalVariation_zero {b c : ℝ}
    (hb : 0 < b) (hc : 0 ≤ c) :
    Tendsto (normalizedQuarticTotalVariation b c) atTop (𝓝 0) := by
  unfold normalizedQuarticTotalVariation
  simpa using
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2))).mul
      (tendsto_integral_norm_normalizedScaledDensity_sub_normalizedQuadraticDensity hb hc))

end
end VPSP.R7NonlinearQuarticPhaseTV

#print axioms VPSP.R7NonlinearQuarticPhaseTV.tendsto_integral_norm_scaledDensity_sub_quadraticDensity
#print axioms VPSP.R7NonlinearQuarticPhaseTV.tendsto_integral_norm_normalizedScaledDensity_sub_normalizedQuadraticDensity
#print axioms VPSP.R7NonlinearQuarticPhaseTV.tendsto_normalizedQuarticTotalVariation_zero
