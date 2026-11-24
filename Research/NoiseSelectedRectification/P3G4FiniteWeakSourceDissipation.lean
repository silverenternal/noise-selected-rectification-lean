import Research.NoiseSelectedRectification.P3NoiseUniformWeakSourceLimit
import Research.NoiseSelectedRectification.G4FiniteDimensionalDissipationBridge

/-!
# Conditional weak-source to finite-dimensional dissipation bridge

This file composes the two adjacent conditional interfaces.  A dominated
normalized weak-source limit is identified with a finite-dimensional energy
derivative.  If the limiting weak source is zero, the energy identity forces
the limiting operator value to vanish.  The source domination and the energy
identity remain explicit hypotheses; this does not close either the G3 or G4
global gate.
-/

namespace VPSP.P3G4FiniteWeakSourceDissipation

open Filter Topology MeasureTheory

noncomputable section

variable {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
  {l : Filter ι} [l.IsCountablyGenerated] [NeBot l]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {F : ι → α → ℝ} {f : α → ℝ} {Z : ι → ℝ} {z : ℝ}

omit [FiniteDimensional ℝ E] in
theorem operator_eq_zero_of_dominated_stationary_weak_source
    (A : E →L[ℝ] E) (v : ι → E) (v_lim : E) (bound : α → ℝ)
    (hFmeas : ∀ᶠ n in l, AEStronglyMeasurable (F n) μ)
    (hbound : ∀ᶠ n in l, ∀ᵐ x ∂μ, ‖F n x‖ ≤ bound x)
    (hbound_int : Integrable bound μ)
    (hF_lim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) l (𝓝 (f x)))
    (hZ_lim : Tendsto Z l (𝓝 z)) (hz : z ≠ 0)
    (hweak_zero : (∫ x, f x ∂μ) = 0)
    (hsource_energy : ∀ᶠ n in l,
      (∫ x, F n x ∂μ) / Z n = -2 * ‖A (v n)‖ ^ 2)
    (hv : Tendsto v l (𝓝 v_lim)) :
    A v_lim = 0 := by
  have hsource : Tendsto (fun n => (∫ x, F n x ∂μ) / Z n) l (𝓝 0) := by
    simpa [hweak_zero] using
      (VPSP.P3NoiseUniformWeakSourceLimit.tendsto_normalized_weak_source
        (l := l) bound hFmeas hbound hbound_int hF_lim hZ_lim hz)
  have henergy : Tendsto (fun n => -2 * ‖A (v n)‖ ^ 2) l (𝓝 0) :=
    hsource.congr' (hsource_energy.mono fun n hn => hn)
  have hAv : Tendsto (fun n => A (v n)) l (𝓝 (A v_lim)) :=
    (A.continuous.tendsto v_lim).comp hv
  have hnorm : Tendsto (fun n => ‖A (v n)‖ ^ 2) l
      (𝓝 (‖A v_lim‖ ^ 2)) := by
    exact ((continuous_norm.tendsto _).comp hAv).pow 2
  have hzero : ‖A v_lim‖ ^ 2 = 0 := by
    apply tendsto_nhds_unique hnorm
    convert henergy.const_mul (-1 / 2 : ℝ) using 1 <;>
      simp_all [div_eq_mul_inv]
  have hnormzero : ‖A v_lim‖ = 0 := by nlinarith [sq_nonneg ‖A v_lim‖]
  exact norm_eq_zero.mp hnormzero

end

end VPSP.P3G4FiniteWeakSourceDissipation

#print axioms VPSP.P3G4FiniteWeakSourceDissipation.operator_eq_zero_of_dominated_stationary_weak_source
