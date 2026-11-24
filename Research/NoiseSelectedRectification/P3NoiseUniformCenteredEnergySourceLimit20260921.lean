import Research.NoiseSelectedRectification.P3NoiseUniformWeakSourceLimit
import Research.NoiseSelectedRectification.P3FiniteNoiseCenteredSource

/-!
# Noise-uniform limit for the concrete centered energy source (G3-2)

This file specializes the abstract dominated normalized-source limit to the
actual finite-noise energy likelihood source.  It makes the required G3-2
input in the project syntax precise: a single integrable source majorant,
a.e. identification of the centered source, and a nonzero limiting evidence.
It does not obtain these hypotheses from the fixed-noise inverse-square bound.
-/

namespace VPSP.P3NoiseUniformCenteredEnergySourceLimit20260921

open Filter Topology MeasureTheory
open VPSP.P3FiniteNoiseCenteredSource

noncomputable section

/-- The normalized observable under the finite-noise energy likelihood. -/
def energyPosteriorObservable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (E : ℝ → α → ℝ) (ε t : ℝ) (φ : α → ℝ) : ℝ :=
  (∫ x, φ x * timeEnergyLikelihood E ε t x ∂μ) /
    (∫ x, timeEnergyLikelihood E ε t x ∂μ)

/-- The unnormalized centered source whose evidence-normalization gives the
instantaneous derivative of `energyPosteriorObservable` at fixed noise. -/
def centeredEnergySource {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (E E' : ℝ → α → ℝ) (ε t : ℝ) (φ : α → ℝ) (x : α) : ℝ :=
  (φ x - energyPosteriorObservable μ E ε t φ) *
    timeEnergyLikelihoodDerivative E E' ε t x

/-- A dominated small-noise limit for the concrete centered energy source.
The hypotheses are exactly the three currently missing uniform G3-2 evidence
items, stated against the source used by the finite-noise derivative formula.
The conclusion retains the limiting source `f`, so it can later be identified
with a weak PDE source without changing this analytic transport step. -/
theorem tendsto_normalized_centeredEnergySource
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
    [l.IsCountablyGenerated] {E E' : ℝ → α → ℝ} {ε : ι → ℝ}
    {t : ℝ} {φ bound f : α → ℝ} {z : ℝ}
    (hsource_meas : ∀ᶠ n in l,
      AEStronglyMeasurable (centeredEnergySource μ E E' (ε n) t φ) μ)
    (hsource_bound : ∀ᶠ n in l, ∀ᵐ x ∂μ,
      ‖centeredEnergySource μ E E' (ε n) t φ x‖ ≤ bound x)
    (hbound_int : Integrable bound μ)
    (hsource_lim : ∀ᵐ x ∂μ, Tendsto
      (fun n => centeredEnergySource μ E E' (ε n) t φ x) l (𝓝 (f x)))
    (hevidence_lim : Tendsto
      (fun n => ∫ x, timeEnergyLikelihood E (ε n) t x ∂μ) l (𝓝 z))
    (hz : z ≠ 0) :
    Tendsto (fun n =>
      (∫ x, centeredEnergySource μ E E' (ε n) t φ x ∂μ) /
        (∫ x, timeEnergyLikelihood E (ε n) t x ∂μ)) l
      (𝓝 ((∫ x, f x ∂μ) / z)) := by
  exact VPSP.P3NoiseUniformWeakSourceLimit.tendsto_normalized_weak_source bound
    hsource_meas hsource_bound hbound_int hsource_lim hevidence_lim hz


/-- If the finite-noise centered-source formula has been established along the
noise filter, the preceding limit is also a limit of actual time derivatives
of the normalized posterior observable.  This separates the fixed-noise
calculus obligation from the genuinely uniform source/evidence obligations. -/
theorem tendsto_deriv_energyPosteriorObservable_of_uniform_source
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
    [l.IsCountablyGenerated] {E E' : ℝ → α → ℝ} {ε : ι → ℝ}
    {t : ℝ} {φ bound f : α → ℝ} {z : ℝ}
    (hsource_meas : ∀ᶠ n in l,
      AEStronglyMeasurable (centeredEnergySource μ E E' (ε n) t φ) μ)
    (hsource_bound : ∀ᶠ n in l, ∀ᵐ x ∂μ,
      ‖centeredEnergySource μ E E' (ε n) t φ x‖ ≤ bound x)
    (hbound_int : Integrable bound μ)
    (hsource_lim : ∀ᵐ x ∂μ, Tendsto
      (fun n => centeredEnergySource μ E E' (ε n) t φ x) l (𝓝 (f x)))
    (hevidence_lim : Tendsto
      (fun n => ∫ x, timeEnergyLikelihood E (ε n) t x ∂μ) l (𝓝 z))
    (hz : z ≠ 0)
    (hderiv : ∀ᶠ n in l, HasDerivAt
      (fun r => energyPosteriorObservable μ E (ε n) r φ)
      ((∫ x, centeredEnergySource μ E E' (ε n) t φ x ∂μ) /
        (∫ x, timeEnergyLikelihood E (ε n) t x ∂μ)) t) :
    Tendsto (fun n => deriv (fun r => energyPosteriorObservable μ E (ε n) r φ) t)
      l (𝓝 ((∫ x, f x ∂μ) / z)) := by
  have hlim := tendsto_normalized_centeredEnergySource hsource_meas hsource_bound
    hbound_int hsource_lim hevidence_lim hz
  refine hlim.congr' ?_
  filter_upwards [hderiv] with n hn
  simpa using hn.deriv.symm

end

end VPSP.P3NoiseUniformCenteredEnergySourceLimit20260921

#print axioms
  VPSP.P3NoiseUniformCenteredEnergySourceLimit20260921.tendsto_normalized_centeredEnergySource
#print axioms
  VPSP.P3NoiseUniformCenteredEnergySourceLimit20260921.tendsto_deriv_energyPosteriorObservable_of_uniform_source
