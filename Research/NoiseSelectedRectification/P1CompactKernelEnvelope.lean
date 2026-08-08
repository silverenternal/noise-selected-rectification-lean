import Research.NoiseSelectedRectification.P1EscapingPosteriorModel

/-!
# A reusable compact-kernel envelope for the P1 posterior

This module isolates the remaining analytic interface for the compact
numerator of the escaping-posterior construction.  A future compact geometry
proof must supply a positive local residual slope and a pointwise likelihood
envelope.  The result below then gives the uniform integral bound from the
normalized Gaussian kernel exactly, rather than hiding it in a proxy or an
unstated change of variables.
-/

namespace VPSP.P1CompactKernelEnvelope

open MeasureTheory ProbabilityTheory
open scoped NNReal
open VPSP.P1EscapingPosteriorCounterexample
open VPSP.P1EscapingPosteriorModel

noncomputable section

/-- A linear residual change of variables integrates a normalized Gaussian
likelihood to the reciprocal slope. -/
theorem linear_likelihood_integral {epsilon b : ℝ}
    (hepsilon : 0 < epsilon) (hb : 0 < b) :
    ∫ x : ℝ, escapingLikelihood epsilon (b * x) = b⁻¹ := by
  unfold escapingLikelihood
  rw [Measure.integral_comp_mul_left]
  rw [integral_gaussianPDFReal_eq_one]
  · simp [abs_of_pos hb, smul_eq_mul]
  · intro hzero
    have hsq : epsilon ^ 2 = 0 := congrArg NNReal.toReal hzero
    exact (sq_pos_of_pos hepsilon).ne' hsq

theorem linear_likelihood_integrable {epsilon b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => escapingLikelihood epsilon (b * x)) := by
  apply (integrable_comp_mul_left_iff (escapingLikelihood epsilon) hb.ne').mpr
  unfold escapingLikelihood
  exact integrable_gaussianPDFReal 0 _

/-- Translating the residual coordinate does not change the normalized
Gaussian-kernel integral.  This is the analytic form needed for a compact
cell centred at an arbitrary clean fibre point. -/
theorem shifted_linear_likelihood_integral {epsilon b c : ℝ}
    (hepsilon : 0 < epsilon) (hb : 0 < b) :
    ∫ x : ℝ, escapingLikelihood epsilon (b * (x - c)) = b⁻¹ := by
  have htranslate :=
    (measurePreserving_add_left volume (-c)).integral_comp
      (Homeomorph.addLeft (-c)).measurableEmbedding
      (fun y : ℝ => escapingLikelihood epsilon (b * y))
  have htranslate' :
      (∫ x : ℝ, escapingLikelihood epsilon (b * (x - c))) =
        ∫ y : ℝ, escapingLikelihood epsilon (b * y) := by
    simpa [Function.comp_def, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using htranslate
  rw [htranslate', linear_likelihood_integral hepsilon hb]

theorem shifted_linear_likelihood_integrable {epsilon b c : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => escapingLikelihood epsilon (b * (x - c))) := by
  let g : ℝ → ℝ := fun y => escapingLikelihood epsilon (b * y)
  have hpres := measurePreserving_add_left volume (-c)
  have hg : AEStronglyMeasurable g volume :=
    (linear_likelihood_integrable (epsilon := epsilon) hb).aestronglyMeasurable
  have hcomp : Integrable (g ∘ fun x : ℝ => -c + x) :=
    (hpres.integrable_comp hg).mpr (linear_likelihood_integrable (epsilon := epsilon) hb)
  simpa [g, Function.comp_def, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hcomp

/-- Gaussian likelihood decreases with the magnitude of its residual.  The
result keeps the noise dependence explicit and is used only after a true
residual lower bound has been derived from the nonlinear forward map. -/
theorem escapingLikelihood_antitone_abs {epsilon u v : ℝ}
    (hepsilon : 0 < epsilon) (huv : |u| ≤ |v|) :
    escapingLikelihood epsilon v ≤ escapingLikelihood epsilon u := by
  have hepssq : 0 < epsilon ^ 2 := sq_pos_of_pos hepsilon
  have hden : 0 < 2 * epsilon ^ 2 := mul_pos (by norm_num) hepssq
  have hsquares : u ^ 2 ≤ v ^ 2 := (sq_le_sq).mpr huv
  have hquot : u ^ 2 / (2 * epsilon ^ 2) ≤ v ^ 2 / (2 * epsilon ^ 2) :=
    div_le_div_of_nonneg_right hsquares hden.le
  have hexp : Real.exp (-v ^ 2 / (2 * epsilon ^ 2)) ≤
      Real.exp (-u ^ 2 / (2 * epsilon ^ 2)) := by
    apply Real.exp_le_exp_of_le
    rw [neg_div, neg_div]
    linarith
  unfold escapingLikelihood gaussianPDFReal
  simp only [sub_zero]
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

/-- The standard Gaussian prior is globally bounded by its density at zero.
This elementary fact is deliberately separated from the residual geometry:
the compact estimate below has no hidden prior-tail assumption. -/
theorem escapingPrior_le_peak (x : ℝ) :
    escapingPrior x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  unfold escapingPrior gaussianPDFReal
  simp only [sub_zero, NNReal.coe_one]
  rw [show 2 * Real.pi * (1 : ℝ) = 2 * Real.pi by ring]
  have hpeak : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  exact mul_le_of_le_one_right hpeak
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)))

/-- Once geometry proves a local residual lower slope, the *actual*
unnormalized posterior density is controlled by one translated Gaussian
kernel.  There is no linear replacement of `escapingForward` in this
statement: `hres` is the sole geometric input and must be discharged on the
declared nonlinear map. -/
theorem escapingUnnormalizedDensity_le_linear_envelope {epsilon b c x : ℝ}
    (hepsilon : 0 < epsilon) (hb : 0 < b)
    (hres : b * |x - c| ≤ |escapingForward x|) :
    escapingUnnormalizedDensity epsilon x ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * escapingLikelihood epsilon (b * (x - c)) := by
  have hscaled : |b * (x - c)| ≤ |escapingForward x| := by
    rw [abs_mul, abs_of_pos hb]
    exact hres
  have hlik : escapingLikelihood epsilon (escapingForward x) ≤
      escapingLikelihood epsilon (b * (x - c)) :=
    escapingLikelihood_antitone_abs hepsilon hscaled
  have hprior : escapingPrior x ≤ (Real.sqrt (2 * Real.pi))⁻¹ :=
    escapingPrior_le_peak x
  unfold escapingUnnormalizedDensity
  calc
    escapingPrior x * escapingLikelihood epsilon (escapingForward x) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * escapingLikelihood epsilon (escapingForward x) :=
      mul_le_mul_of_nonneg_right hprior (escapingLikelihood_nonneg epsilon _)
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * escapingLikelihood epsilon (b * (x - c)) :=
      mul_le_mul_of_nonneg_left hlik (by positivity)

/-- A pointwise residual-slope envelope yields a compact-set integral bound
uniformly in positive noise.  The hypotheses deliberately expose the missing
geometric work: callers must prove the true posterior density is bounded by a
scaled Gaussian kernel on the actual compact cell. -/
theorem setIntegral_le_scaled_linear_likelihood {epsilon b C : ℝ}
    (hepsilon : 0 < epsilon) (hb : 0 < b) (hC : 0 ≤ C)
    (s : Set ℝ) (hs : MeasurableSet s) (f : ℝ → ℝ) (hf : IntegrableOn f s)
    (hpoint : ∀ x ∈ s, f x ≤ C * escapingLikelihood epsilon (b * x)) :
    ∫ x in s, f x ≤ C * b⁻¹ := by
  let g : ℝ → ℝ := fun x => C * escapingLikelihood epsilon (b * x)
  have hgintegrable : Integrable g :=
    (linear_likelihood_integrable hb).const_mul C
  have hg_nonneg : ∀ x, 0 ≤ g x := by
    intro x
    exact mul_nonneg hC (escapingLikelihood_nonneg epsilon _)
  have hmono : f ≤ᵐ[volume.restrict s] g := by
    filter_upwards [ae_restrict_mem hs] with x hx
    exact hpoint x hx
  have hlocal : ∫ x in s, f x ≤ ∫ x in s, g x :=
    setIntegral_mono_ae_restrict hf hgintegrable.integrableOn hmono
  calc
    ∫ x in s, f x ≤ ∫ x in s, g x := hlocal
    _ ≤ ∫ x, g x := setIntegral_le_integral hgintegrable
      (Filter.Eventually.of_forall hg_nonneg)
    _ = C * b⁻¹ := by
      unfold g
      rw [integral_const_mul, linear_likelihood_integral hepsilon hb]

/-- The translated version of the compact-cell bound.  It is invariant under
the actual Lebesgue change of variables, so an estimate around a clean root
does not lose a hidden location-dependent constant. -/
theorem setIntegral_le_shifted_linear_likelihood {epsilon b c C : ℝ}
    (hepsilon : 0 < epsilon) (hb : 0 < b) (hC : 0 ≤ C)
    (s : Set ℝ) (hs : MeasurableSet s) (f : ℝ → ℝ) (hf : IntegrableOn f s)
    (hpoint : ∀ x ∈ s, f x ≤ C * escapingLikelihood epsilon (b * (x - c))) :
    ∫ x in s, f x ≤ C * b⁻¹ := by
  let g : ℝ → ℝ := fun x => C * escapingLikelihood epsilon (b * (x - c))
  have hgintegrable : Integrable g :=
    (shifted_linear_likelihood_integrable (epsilon := epsilon) (c := c) hb).const_mul C
  have hg_nonneg : ∀ x, 0 ≤ g x := by
    intro x
    exact mul_nonneg hC (escapingLikelihood_nonneg epsilon _)
  have hmono : f ≤ᵐ[volume.restrict s] g := by
    filter_upwards [ae_restrict_mem hs] with x hx
    exact hpoint x hx
  have hlocal : ∫ x in s, f x ≤ ∫ x in s, g x :=
    setIntegral_mono_ae_restrict hf hgintegrable.integrableOn hmono
  calc
    ∫ x in s, f x ≤ ∫ x in s, g x := hlocal
    _ ≤ ∫ x, g x := setIntegral_le_integral hgintegrable
      (Filter.Eventually.of_forall hg_nonneg)
    _ = C * b⁻¹ := by
      unfold g
      rw [integral_const_mul, shifted_linear_likelihood_integral hepsilon hb]

end

end VPSP.P1CompactKernelEnvelope

#print axioms VPSP.P1CompactKernelEnvelope.linear_likelihood_integral
#print axioms VPSP.P1CompactKernelEnvelope.shifted_linear_likelihood_integral
#print axioms VPSP.P1CompactKernelEnvelope.escapingLikelihood_antitone_abs
#print axioms VPSP.P1CompactKernelEnvelope.escapingPrior_le_peak
#print axioms VPSP.P1CompactKernelEnvelope.escapingUnnormalizedDensity_le_linear_envelope
#print axioms VPSP.P1CompactKernelEnvelope.setIntegral_le_scaled_linear_likelihood
#print axioms VPSP.P1CompactKernelEnvelope.setIntegral_le_shifted_linear_likelihood
