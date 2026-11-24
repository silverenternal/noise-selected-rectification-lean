import Research.NoiseSelectedRectification.P2NSRSPromotedComplementTail
import Research.NoiseSelectedRectification.P3NoiseUniformL1CenteredEnergySourceLimit20260924

/-!
# Stationary NSR-S centered-source gate

The literal NSR-S skeleton supplies `residualEnergy`, which has no time
parameter.  This module records exactly what follows if it is embedded as a
constant-in-time energy: the centered source vanishes pointwise and hence in
`L¹`.  It is a degenerate stationary calibration, not a small-noise evolution
or a G3/PDE theorem.
-/

namespace VPSP.P3NSRSStationaryCenteredSourceGate20260924

open Filter Topology MeasureTheory
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P3FiniteNoiseCenteredSource
open VPSP.P3NoiseUniformCenteredEnergySourceLimit20260921

noncomputable section

/-- Embed a static energy as a time-independent energy family. -/
def stationaryEnergy {α : Type*} (e : α → ℝ) : ℝ → α → ℝ := fun _ => e

/-- The temporal derivative of a stationary energy is literally zero. -/
def stationaryEnergyDeriv {α : Type*} : ℝ → α → ℝ := fun _ _ => 0

/-- No measure, compactness, or positivity premise is needed: the centered
source vanishes pointwise when the energy has zero temporal derivative. -/
theorem centeredEnergySource_stationary_eq_zero
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (e : α → ℝ)
    (ε t : ℝ) (φ : α → ℝ) (x : α) :
    centeredEnergySource μ (stationaryEnergy e) stationaryEnergyDeriv ε t φ x = 0 := by
  simp [centeredEnergySource, timeEnergyLikelihoodDerivative, stationaryEnergyDeriv]

/-- The stationary centered source is integrable over every reference measure. -/
theorem integrable_centeredEnergySource_stationary
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (e : α → ℝ)
    (ε t : ℝ) (φ : α → ℝ) :
    Integrable (centeredEnergySource μ (stationaryEnergy e) stationaryEnergyDeriv ε t φ) μ := by
  rw [show centeredEnergySource μ (stationaryEnergy e) stationaryEnergyDeriv ε t φ = 0 by
    funext x
    exact centeredEnergySource_stationary_eq_zero μ e ε t φ x]
  exact integrable_zero α ℝ μ

/-- Therefore the literal source satisfies the direct L¹ producer premise
with limiting source zero along every noise filter. -/
theorem tendsto_lintegral_norm_centeredEnergySource_stationary
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
    (e : α → ℝ) (ε : ι → ℝ) (t : ℝ) (φ : α → ℝ) :
    Tendsto (fun n => ∫⁻ x,
      ‖centeredEnergySource μ (stationaryEnergy e) stationaryEnergyDeriv
        (ε n) t φ x - (0 : ℝ)‖ₑ ∂μ) l (𝓝 0) := by
  simp_rw [centeredEnergySource_stationary_eq_zero]
  simpa using (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ENNReal)) l (𝓝 0))

/-- NSR-S specialization: the only currently literal temporal embedding of
`residualEnergy` is stationary, and its centered source is exactly zero. -/
theorem nsrs_residual_centeredEnergySource_stationary_eq_zero
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (μ : Measure (NSRSAmbient d))
    (ε t : ℝ) (φ : NSRSAmbient d → ℝ) (x : NSRSAmbient d) :
    centeredEnergySource μ (stationaryEnergy (residualEnergy data))
      stationaryEnergyDeriv ε t φ x = 0 :=
  centeredEnergySource_stationary_eq_zero μ (residualEnergy data) ε t φ x

end
end VPSP.P3NSRSStationaryCenteredSourceGate20260924

#print axioms VPSP.P3NSRSStationaryCenteredSourceGate20260924.centeredEnergySource_stationary_eq_zero
#print axioms VPSP.P3NSRSStationaryCenteredSourceGate20260924.integrable_centeredEnergySource_stationary
#print axioms VPSP.P3NSRSStationaryCenteredSourceGate20260924.tendsto_lintegral_norm_centeredEnergySource_stationary
#print axioms VPSP.P3NSRSStationaryCenteredSourceGate20260924.nsrs_residual_centeredEnergySource_stationary_eq_zero
