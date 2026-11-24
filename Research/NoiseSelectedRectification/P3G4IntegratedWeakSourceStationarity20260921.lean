import Research.NoiseSelectedRectification.P3NoiseUniformWeakSourceLimit
import Research.NoiseSelectedRectification.G4IntegratedDissipationKernel20260919

/-!
# Dominated weak-source limit to almost-everywhere operator stationarity

This is the time-curve counterpart of the finite-dimensional weak-source
bridge.  A dominated normalized weak source converging to zero, together with
an explicit integrated dissipation identity for its limiting value, forces the
operator to vanish almost everywhere along the limiting curve.  It does not
construct the source, the energy identity, or an NSR-S operator realization.
-/

namespace VPSP.P3G4IntegratedWeakSourceStationarity20260921

open Filter Topology MeasureTheory
open VPSP.P3NoiseUniformWeakSourceLimit
open VPSP.G4IntegratedDissipationKernel20260919

noncomputable section

variable {α β ι E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {l : Filter ι}
  [l.IsCountablyGenerated]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ι → α → ℝ} {f bound : α → ℝ} {Z : ι → ℝ} {z : ℝ}

/-- If the limiting normalized weak source is represented by minus twice an
integrated squared operator norm, then a zero limiting source yields an AE
operator-kernel certificate along the limiting state curve.  The first
conjunct retains the actual source convergence needed by a weak-PDE argument;
the second is the stationarity consequence of the separate energy identity. -/
theorem normalized_weak_source_zero_and_operator_eq_zero_ae
    (A : E →L[ℝ] E) (u : β → E)
    (hFmeas : ∀ᶠ n in l, AEStronglyMeasurable (F n) μ)
    (hbound : ∀ᶠ n in l, ∀ᵐ x ∂μ, ‖F n x‖ ≤ bound x)
    (hbound_int : Integrable bound μ)
    (hF_lim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) l (𝓝 (f x)))
    (hZ_lim : Tendsto Z l (𝓝 z)) (hz : z ≠ 0)
    (hweak_zero : (∫ x, f x ∂μ) = 0)
    (hdiss_int : Integrable (fun t => ‖A (u t)‖ ^ 2) ν)
    (hidentity : (∫ x, f x ∂μ) / z =
      -2 * ∫ t, ‖A (u t)‖ ^ 2 ∂ν) :
    Tendsto (fun n => (∫ x, F n x ∂μ) / Z n) l (𝓝 0) ∧
      A ∘ u =ᵐ[ν] 0 := by
  have hsource : Tendsto (fun n => (∫ x, F n x ∂μ) / Z n) l
      (𝓝 ((∫ x, f x ∂μ) / z)) :=
    tendsto_normalized_weak_source bound hFmeas hbound hbound_int hF_lim hZ_lim hz
  have hsource_zero : Tendsto (fun n => (∫ x, F n x ∂μ) / Z n) l (𝓝 0) := by
    simpa [hweak_zero] using hsource
  have hdiss_zero : ∫ t, ‖A (u t)‖ ^ 2 ∂ν = 0 := by
    rw [hweak_zero] at hidentity
    have : -2 * (∫ t, ‖A (u t)‖ ^ 2 ∂ν) = 0 := by
      simpa using hidentity.symm
    linarith
  exact ⟨hsource_zero,
    operator_eq_zero_ae_of_integral_sq_norm_eq_zero A u ν hdiss_int hdiss_zero⟩

end
end VPSP.P3G4IntegratedWeakSourceStationarity20260921

#print axioms VPSP.P3G4IntegratedWeakSourceStationarity20260921.normalized_weak_source_zero_and_operator_eq_zero_ae
