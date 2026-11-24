import Research.NoiseSelectedRectification.P3NoiseUniformCenteredEnergySourceLimit20260921
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# L¹ alternative for the noise-uniform centered energy-source limit

The existing G3-2 DCT consumer requires a common pointwise integrable
majorant and an a.e. limit. This module records the different, potentially
weaker, analytic producer interface: direct `L¹` convergence of the actual
centered source. It proves no such convergence for NSR-S.
-/

namespace VPSP.P3NoiseUniformL1CenteredEnergySourceLimit20260924

open Filter Topology MeasureTheory
open VPSP.P3FiniteNoiseCenteredSource
open VPSP.P3NoiseUniformCenteredEnergySourceLimit20260921

noncomputable section

/-- Direct `L¹` convergence of concrete centered energy sources transports
through evidence normalization. Unlike the DCT interface, this assumes
neither a common pointwise majorant nor pointwise a.e. convergence; proving
this `L¹` premise is the earliest analytic producer obligation for this route. -/
theorem tendsto_normalized_centeredEnergySource_of_L1
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
    {E E' : ℝ → α → ℝ} {ε : ι → ℝ}
    {t : ℝ} {φ f : α → ℝ} {z : ℝ}
    (hf_meas : AEStronglyMeasurable f μ)
    (hsource_int : ∀ᶠ n in l,
      Integrable (centeredEnergySource μ E E' (ε n) t φ) μ)
    (hsource_L1 : Tendsto (fun n => ∫⁻ x,
      ‖centeredEnergySource μ E E' (ε n) t φ x - f x‖ₑ ∂μ) l (𝓝 0))
    (hevidence_lim : Tendsto
      (fun n => ∫ x, timeEnergyLikelihood E (ε n) t x ∂μ) l (𝓝 z))
    (hz : z ≠ 0) :
    Tendsto (fun n =>
      (∫ x, centeredEnergySource μ E E' (ε n) t φ x ∂μ) /
        (∫ x, timeEnergyLikelihood E (ε n) t x ∂μ)) l
      (𝓝 ((∫ x, f x ∂μ) / z)) := by
  exact (MeasureTheory.tendsto_integral_of_L1 f hf_meas hsource_int hsource_L1).div
    hevidence_lim hz

/-- The preceding `L¹` source limit also transports a finite-noise derivative
identity to the derivative limit. It retains the finite-noise identity as a
separate hypothesis and makes no limiting PDE identification. -/
theorem tendsto_deriv_energyPosteriorObservable_of_L1_source
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
    {E E' : ℝ → α → ℝ} {ε : ι → ℝ}
    {t : ℝ} {φ f : α → ℝ} {z : ℝ}
    (hf_meas : AEStronglyMeasurable f μ)
    (hsource_int : ∀ᶠ n in l,
      Integrable (centeredEnergySource μ E E' (ε n) t φ) μ)
    (hsource_L1 : Tendsto (fun n => ∫⁻ x,
      ‖centeredEnergySource μ E E' (ε n) t φ x - f x‖ₑ ∂μ) l (𝓝 0))
    (hevidence_lim : Tendsto
      (fun n => ∫ x, timeEnergyLikelihood E (ε n) t x ∂μ) l (𝓝 z))
    (hz : z ≠ 0)
    (hderiv : ∀ᶠ n in l, HasDerivAt
      (fun r => energyPosteriorObservable μ E (ε n) r φ)
      ((∫ x, centeredEnergySource μ E E' (ε n) t φ x ∂μ) /
        (∫ x, timeEnergyLikelihood E (ε n) t x ∂μ)) t) :
    Tendsto (fun n => deriv (fun r => energyPosteriorObservable μ E (ε n) r φ) t)
      l (𝓝 ((∫ x, f x ∂μ) / z)) := by
  have hlim := tendsto_normalized_centeredEnergySource_of_L1 hf_meas hsource_int
    hsource_L1 hevidence_lim hz
  refine hlim.congr' ?_
  filter_upwards [hderiv] with n hn
  simpa using hn.deriv.symm

end
end VPSP.P3NoiseUniformL1CenteredEnergySourceLimit20260924

#print axioms
  VPSP.P3NoiseUniformL1CenteredEnergySourceLimit20260924.tendsto_normalized_centeredEnergySource_of_L1
#print axioms
  VPSP.P3NoiseUniformL1CenteredEnergySourceLimit20260924.tendsto_deriv_energyPosteriorObservable_of_L1_source
