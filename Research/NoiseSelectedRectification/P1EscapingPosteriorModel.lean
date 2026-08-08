import Mathlib.Probability.Distributions.Gaussian.Real
import Research.NoiseSelectedRectification.P1EscapingPosteriorCounterexample

/-!
# The actual Gaussian posterior in the P1 escaping construction

This module introduces the genuine likelihood-normalized Bayesian object used
by the P1 sharpness candidate.  It is intentionally separate from the
arithmetic fibre module: a divergent local coefficient sequence is not itself
a posterior counterexample.  The first trusted facts establish that every
positive-noise unnormalized density is measurable, nonnegative, and
integrable, so its evidence is a legitimate finite analytic quantity.
-/

namespace VPSP.P1EscapingPosteriorModel

open MeasureTheory ProbabilityTheory
open scoped NNReal
open VPSP.P1EscapingPosteriorCounterexample

noncomputable section

/-- The standard Gaussian prior, expressed through Mathlib's normalized real
Gaussian density. -/
def escapingPrior : ℝ → ℝ := gaussianPDFReal 0 (1 : ℝ≥0)

/-- The exact `N(0, epsilon^2)` likelihood for the scalar residual. -/
def escapingLikelihood (epsilon u : ℝ) : ℝ :=
  gaussianPDFReal 0 (⟨epsilon ^ 2, sq_nonneg epsilon⟩ : ℝ≥0) u

/-- Actual unnormalized posterior density with respect to Lebesgue measure. -/
def escapingUnnormalizedDensity (epsilon x : ℝ) : ℝ :=
  escapingPrior x * escapingLikelihood epsilon (escapingForward x)

/-- The true evidence, before normalization. -/
def escapingEvidence (epsilon : ℝ) : ℝ :=
  ∫ x : ℝ, escapingUnnormalizedDensity epsilon x

/-- The normalized mass of a measurable event, once evidence positivity is
supplied by the analytic sharpness argument. -/
def escapingPosteriorMass (epsilon : ℝ) (s : Set ℝ) : ℝ :=
  (escapingEvidence epsilon)⁻¹ *
    ∫ x in s, escapingUnnormalizedDensity epsilon x

theorem escapingPrior_nonneg (x : ℝ) : 0 ≤ escapingPrior x := by
  exact gaussianPDFReal_nonneg 0 (1 : ℝ≥0) x

theorem escapingPrior_pos (x : ℝ) : 0 < escapingPrior x := by
  exact gaussianPDFReal_pos 0 (1 : ℝ≥0) x (by norm_num)

theorem escapingPrior_integrable : Integrable escapingPrior := by
  exact integrable_gaussianPDFReal 0 (1 : ℝ≥0)

theorem escapingLikelihood_nonneg (epsilon u : ℝ) :
    0 ≤ escapingLikelihood epsilon u := by
  exact gaussianPDFReal_nonneg 0 _ u

theorem escapingLikelihood_pos {epsilon u : ℝ} (hepsilon : 0 < epsilon) :
    0 < escapingLikelihood epsilon u := by
  unfold escapingLikelihood gaussianPDFReal
  simp only [sub_zero]
  change 0 < (Real.sqrt (2 * Real.pi * epsilon ^ 2))⁻¹ *
    Real.exp (-u ^ 2 / (2 * epsilon ^ 2))
  apply mul_pos
  · apply inv_pos.mpr
    apply Real.sqrt_pos.2
    positivity
  · exact Real.exp_pos _

theorem escapingUnnormalizedDensity_nonneg (epsilon x : ℝ) :
    0 ≤ escapingUnnormalizedDensity epsilon x := by
  exact mul_nonneg (escapingPrior_nonneg x) (escapingLikelihood_nonneg epsilon _)

theorem escapingUnnormalizedDensity_pos {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (x : ℝ) : 0 < escapingUnnormalizedDensity epsilon x := by
  exact mul_pos (escapingPrior_pos x) (escapingLikelihood_pos hepsilon)

theorem continuous_escapingUnnormalizedDensity (epsilon : ℝ) :
    Continuous (escapingUnnormalizedDensity epsilon) := by
  have hforward : Continuous escapingForward := contDiff_escapingForward.continuous
  unfold escapingUnnormalizedDensity escapingPrior escapingLikelihood gaussianPDFReal
  fun_prop

/-- A positive-noise Gaussian likelihood is bounded by its peak. -/
theorem escapingLikelihood_le_peak {epsilon u : ℝ} (hepsilon : 0 < epsilon) :
    escapingLikelihood epsilon u ≤
      (Real.sqrt (2 * Real.pi * epsilon ^ 2))⁻¹ := by
  unfold escapingLikelihood gaussianPDFReal
  simp only [sub_zero]
  change (Real.sqrt (2 * Real.pi * epsilon ^ 2))⁻¹ *
      Real.exp (-u ^ 2 / (2 * epsilon ^ 2)) ≤
    (Real.sqrt (2 * Real.pi * epsilon ^ 2))⁻¹
  have hpeak : 0 ≤ (Real.sqrt (2 * Real.pi * epsilon ^ 2))⁻¹ := by positivity
  exact mul_le_of_le_one_right hpeak
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)))

/-- Exact prior transport from an integer fibre atom to a nearby point. -/
theorem escapingPrior_add_nat (n : ℕ) (delta : ℝ) :
    escapingPrior ((n : ℝ) + delta) = escapingPrior n *
      Real.exp (-((n : ℝ) * delta) - delta ^ 2 / 2) := by
  unfold escapingPrior gaussianPDFReal
  simp only [sub_zero, NNReal.coe_one]
  rw [show -(((n : ℝ) + delta) ^ 2) / (2 * 1) =
      -((n : ℝ) ^ 2) / (2 * 1) + (-((n : ℝ) * delta) - delta ^ 2 / 2) by ring,
    Real.exp_add]
  ring

/-- A scaled branch window preserves an explicit positive fraction of its
integer-centred Gaussian prior mass.  Together with the residual-tube lemma
this is the second genuinely analytic input to the P1 evidence lower bound. -/
theorem escapingPrior_add_nat_lower_scaled_window (a : ℝ) (N n : ℕ)
    (ha : 0 ≤ a) (hN : 0 < N) (hn : n ≤ N) (delta : ℝ)
    (hdelta : |delta| ≤ a * escapingNoise N / integerBranchSlope n) :
    escapingPrior n * Real.exp (-(a / (Real.pi * (N : ℝ))) -
      (a / (Real.pi * (N : ℝ) ^ 2)) ^ 2 / 2) ≤
    escapingPrior ((n : ℝ) + delta) := by
  have habs : |delta| ≤ a / (Real.pi * (N : ℝ) ^ 2) :=
    scaled_window_abs_le a N n ha hN hn delta hdelta
  have hscale : (n : ℝ) * |delta| ≤ a / (Real.pi * (N : ℝ)) :=
    scaled_window_nat_displacement_le a N n ha hN hn delta hdelta
  have hwindow : 0 ≤ a / (Real.pi * (N : ℝ) ^ 2) := by positivity
  have hsq : delta ^ 2 ≤ (a / (Real.pi * (N : ℝ) ^ 2)) ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg hwindow]
    exact habs
  have hndelta : (n : ℝ) * delta ≤ (n : ℝ) * |delta| :=
    mul_le_mul_of_nonneg_left (le_abs_self delta) (Nat.cast_nonneg n)
  have hexponent : -(a / (Real.pi * (N : ℝ))) -
      (a / (Real.pi * (N : ℝ) ^ 2)) ^ 2 / 2 ≤
      -((n : ℝ) * delta) - delta ^ 2 / 2 := by
    nlinarith
  rw [escapingPrior_add_nat]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp_of_le hexponent)
    (escapingPrior_nonneg n)

/-- Positive-noise posterior densities are integrable.  This gives a genuine
finite evidence before any asymptotic claim or branch decomposition. -/
theorem escapingUnnormalizedDensity_integrable {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    Integrable (escapingUnnormalizedDensity epsilon) := by
  let peak : ℝ := (Real.sqrt (2 * Real.pi * epsilon ^ 2))⁻¹
  have hmajorant : Integrable (fun x : ℝ ↦ peak * escapingPrior x) :=
    (escapingPrior_integrable).const_mul peak
  apply Integrable.mono' hmajorant
  · exact ((measurable_gaussianPDFReal 0 (1 : ℝ≥0)).mul
      ((measurable_gaussianPDFReal 0 _).comp
        (contDiff_escapingForward.continuous.measurable))).aestronglyMeasurable
  · filter_upwards with x
    change ‖escapingPrior x * escapingLikelihood epsilon (escapingForward x)‖ ≤
      peak * escapingPrior x
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (escapingPrior_nonneg x)
        (escapingLikelihood_nonneg epsilon _))]
    simpa [peak, mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_right
        (escapingLikelihood_le_peak (u := escapingForward x) hepsilon)
        (escapingPrior_nonneg x)

/-- A residual bounded by `alpha * epsilon` retains a fixed fraction of the
Gaussian likelihood peak.  This is the kernel estimate needed to transfer a
genuine forward-map tube bound into an evidence lower bound; it is not a
proxy score or a branchwise asymptotic assumption. -/
theorem escapingLikelihood_lower_of_abs_le {epsilon alpha u : ℝ}
    (hepsilon : 0 < epsilon) (halpha : 0 ≤ alpha)
    (hu : |u| ≤ alpha * epsilon) :
    (Real.sqrt (2 * Real.pi * epsilon ^ 2))⁻¹ *
        Real.exp (-(alpha ^ 2) / 2) ≤ escapingLikelihood epsilon u := by
  have hprod : 0 ≤ alpha * epsilon := mul_nonneg halpha hepsilon.le
  have hsq : u ^ 2 ≤ (alpha * epsilon) ^ 2 := by
    rw [sq_le_sq]
    simpa [abs_of_nonneg hprod] using hu
  have hepssq : 0 < epsilon ^ 2 := sq_pos_of_pos hepsilon
  have hratio : u ^ 2 / (epsilon ^ 2) ≤ alpha ^ 2 := by
    rw [div_le_iff₀ hepssq]
    nlinarith [hsq]
  have hexp : Real.exp (-(alpha ^ 2) / 2) ≤
      Real.exp (-(u ^ 2 / (epsilon ^ 2)) / 2) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hpeak : 0 ≤ (Real.sqrt (2 * Real.pi * epsilon ^ 2))⁻¹ := by positivity
  unfold escapingLikelihood gaussianPDFReal
  simp only [sub_zero]
  change (Real.sqrt (2 * Real.pi * epsilon ^ 2))⁻¹ * Real.exp (-(alpha ^ 2) / 2) ≤
    (Real.sqrt (2 * Real.pi * epsilon ^ 2))⁻¹ *
      Real.exp (-u ^ 2 / (2 * epsilon ^ 2))
  rw [show -u ^ 2 / (2 * epsilon ^ 2) = -(u ^ 2 / (epsilon ^ 2)) / 2 by field_simp]
  exact mul_le_mul_of_nonneg_left hexp hpeak

/-- The moving P1 branch window feeds the exact forward residual estimate
into the Gaussian likelihood.  The lower bound is uniform over all branches
`n ≤ N`; it is an estimate for the real likelihood, not a formal Laplace
coefficient. -/
theorem escapingLikelihood_on_scaled_window_lower (a : ℝ) (N n : ℕ)
    (ha : 0 ≤ a) (hN : 0 < N) (hn : n ≤ N) (delta : ℝ)
    (hdelta : |delta| ≤ a * escapingNoise N / integerBranchSlope n) :
    (Real.sqrt (2 * Real.pi * (escapingNoise N) ^ 2))⁻¹ *
        Real.exp (-((a * Real.exp (a / (Real.pi * (N : ℝ)))) ^ 2) / 2) ≤
      escapingLikelihood (escapingNoise N) (escapingForward ((n : ℝ) + delta)) := by
  have hnoise : 0 < escapingNoise N := escapingNoise_pos N hN
  apply escapingLikelihood_lower_of_abs_le hnoise
    (mul_nonneg ha (Real.exp_nonneg _))
  have hforward := abs_escapingForward_add_nat_le_scaled_window a N n ha hN hn delta hdelta
  convert hforward using 1
  ring

/-- Pointwise lower bound for the actual unnormalized posterior density on
every selected escaping window.  This is the first theorem where the smooth
forward map, the prior transport, and the true Gaussian likelihood appear in
one inequality. -/
theorem escapingUnnormalizedDensity_on_scaled_window_lower (a : ℝ) (N n : ℕ)
    (ha : 0 ≤ a) (hN : 0 < N) (hn : n ≤ N) (delta : ℝ)
    (hdelta : |delta| ≤ a * escapingNoise N / integerBranchSlope n) :
    (escapingPrior n * Real.exp (-(a / (Real.pi * (N : ℝ))) -
      (a / (Real.pi * (N : ℝ) ^ 2)) ^ 2 / 2)) *
      ((Real.sqrt (2 * Real.pi * (escapingNoise N) ^ 2))⁻¹ *
        Real.exp (-((a * Real.exp (a / (Real.pi * (N : ℝ)))) ^ 2) / 2)) ≤
    escapingUnnormalizedDensity (escapingNoise N) ((n : ℝ) + delta) := by
  have hprior := escapingPrior_add_nat_lower_scaled_window a N n ha hN hn delta hdelta
  have hlik := escapingLikelihood_on_scaled_window_lower a N n ha hN hn delta hdelta
  have hlik_nonneg : 0 ≤ (Real.sqrt (2 * Real.pi * (escapingNoise N) ^ 2))⁻¹ *
      Real.exp (-((a * Real.exp (a / (Real.pi * (N : ℝ)))) ^ 2) / 2) := by
    positivity
  calc
    (escapingPrior n * Real.exp (-(a / (Real.pi * (N : ℝ))) -
      (a / (Real.pi * (N : ℝ) ^ 2)) ^ 2 / 2)) *
      ((Real.sqrt (2 * Real.pi * (escapingNoise N) ^ 2))⁻¹ *
        Real.exp (-((a * Real.exp (a / (Real.pi * (N : ℝ)))) ^ 2) / 2)) ≤
      escapingPrior ((n : ℝ) + delta) *
        ((Real.sqrt (2 * Real.pi * (escapingNoise N) ^ 2))⁻¹ *
          Real.exp (-((a * Real.exp (a / (Real.pi * (N : ℝ)))) ^ 2) / 2)) :=
      mul_le_mul_of_nonneg_right hprior hlik_nonneg
    _ ≤ escapingPrior ((n : ℝ) + delta) *
        escapingLikelihood (escapingNoise N) (escapingForward ((n : ℝ) + delta)) :=
      mul_le_mul_of_nonneg_left hlik (escapingPrior_nonneg _)
    _ = escapingUnnormalizedDensity (escapingNoise N) ((n : ℝ) + delta) := rfl

theorem escapingEvidence_nonneg (epsilon : ℝ) : 0 ≤ escapingEvidence epsilon := by
  unfold escapingEvidence
  exact integral_nonneg (fun x ↦ escapingUnnormalizedDensity_nonneg epsilon x)

theorem escapingEvidence_pos {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    0 < escapingEvidence epsilon := by
  unfold escapingEvidence
  exact integral_pos_of_integrable_nonneg_nonzero
    (continuous_escapingUnnormalizedDensity epsilon)
    (escapingUnnormalizedDensity_integrable hepsilon)
    (fun x ↦ escapingUnnormalizedDensity_nonneg epsilon x)
    (escapingUnnormalizedDensity_pos hepsilon 0).ne'

/-- Every event carries at most the true evidence.  This connects later tube
integrals to the actual normalized posterior, rather than to an unnormalized
formal coefficient series. -/
theorem escapingSetMass_le_evidence {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (s : Set ℝ) :
    ∫ x in s, escapingUnnormalizedDensity epsilon x ≤ escapingEvidence epsilon := by
  unfold escapingEvidence
  exact setIntegral_le_integral (escapingUnnormalizedDensity_integrable hepsilon)
    (Filter.Eventually.of_forall
      (fun x ↦ escapingUnnormalizedDensity_nonneg epsilon x))

/-- The declared posterior-event functional is a genuine subprobability
quantity at every positive noise level.  Equality at the full space will be
proved only after the relevant normalized-posterior interface is introduced. -/
theorem escapingPosteriorMass_nonneg (epsilon : ℝ) (s : Set ℝ) :
    0 ≤ escapingPosteriorMass epsilon s := by
  unfold escapingPosteriorMass
  apply mul_nonneg
  · exact inv_nonneg.mpr (escapingEvidence_nonneg epsilon)
  · exact integral_nonneg (fun x ↦ escapingUnnormalizedDensity_nonneg epsilon x)

theorem escapingPosteriorMass_le_one {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (s : Set ℝ) : escapingPosteriorMass epsilon s ≤ 1 := by
  unfold escapingPosteriorMass
  have hZ : 0 < escapingEvidence epsilon := escapingEvidence_pos hepsilon
  have hnum : ∫ x in s, escapingUnnormalizedDensity epsilon x ≤ escapingEvidence epsilon :=
    escapingSetMass_le_evidence hepsilon s
  calc
    (escapingEvidence epsilon)⁻¹ * ∫ x in s, escapingUnnormalizedDensity epsilon x ≤
        (escapingEvidence epsilon)⁻¹ * escapingEvidence epsilon :=
      mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hZ.le)
    _ = 1 := inv_mul_cancel₀ hZ.ne'

/-- The normalized posterior-event functional is monotone in its event.  It
is recorded explicitly so compact-exhaustion arguments remain arguments about
the genuine normalized posterior rather than an informal ratio of integrals. -/
theorem escapingPosteriorMass_mono {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {s t : Set ℝ} (hst : s ⊆ t) :
    escapingPosteriorMass epsilon s ≤ escapingPosteriorMass epsilon t := by
  unfold escapingPosteriorMass
  have hZ : 0 < escapingEvidence epsilon := escapingEvidence_pos hepsilon
  have hint : ∫ x in s, escapingUnnormalizedDensity epsilon x ≤
      ∫ x in t, escapingUnnormalizedDensity epsilon x := by
    apply setIntegral_mono_set
      (escapingUnnormalizedDensity_integrable hepsilon).integrableOn
    · filter_upwards with x
      exact escapingUnnormalizedDensity_nonneg epsilon x
    · exact Filter.Eventually.of_forall hst
  exact mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hZ.le)

end

end VPSP.P1EscapingPosteriorModel

#print axioms VPSP.P1EscapingPosteriorModel.escapingUnnormalizedDensity_integrable
#print axioms VPSP.P1EscapingPosteriorModel.escapingEvidence_nonneg
#print axioms VPSP.P1EscapingPosteriorModel.escapingEvidence_pos
#print axioms VPSP.P1EscapingPosteriorModel.escapingPrior_add_nat
#print axioms VPSP.P1EscapingPosteriorModel.escapingPrior_add_nat_lower_scaled_window
#print axioms VPSP.P1EscapingPosteriorModel.escapingLikelihood_lower_of_abs_le
#print axioms VPSP.P1EscapingPosteriorModel.escapingLikelihood_on_scaled_window_lower
#print axioms VPSP.P1EscapingPosteriorModel.escapingUnnormalizedDensity_on_scaled_window_lower
#print axioms VPSP.P1EscapingPosteriorModel.escapingSetMass_le_evidence
#print axioms VPSP.P1EscapingPosteriorModel.escapingPosteriorMass_mono
