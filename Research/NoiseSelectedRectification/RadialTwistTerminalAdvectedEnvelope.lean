import Research.NoiseSelectedRectification.RadialTwistFullFixedCentreLimit
import Research.NoiseSelectedRectification.RadialTwistCharacteristicEndpointPromotion

/-!
# What the fixed-centre theorem supplies toward a terminal velocity envelope

The completed fixed-centre limit gives an eventual bound at each fixed noise
level.  Its limiting drift is uniformly bounded for physical `c ∈ [0,1]`.
This file records that strongest direct consequence and separates it from the
still-missing advected, noise-uniform `L¹` estimate.

The final abstract construction shows why pointwise terminal convergence
alone cannot produce a common time-integrable envelope: shrinking terminal
spikes can converge at every positive time while their time integrals grow
without bound.
-/

namespace VPSP.RadialTwistTerminalAdvectedEnvelope

open Set Filter Topology Metric MeasureTheory
open VPSP.GaussianRadialTwist
open VPSP.GaussianRadialTwistDifferential
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedInjectivity
open VPSP.RadialTwistCoreInteriorMargin
open VPSP.RadialTwistPositiveNoiseNumerator
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistLocalPosteriorRescaling
open VPSP.RadialTwistFullFixedCentreLimit

noncomputable section

/-- The limiting fixed-centre drift has a noise-uniform linear-growth bound
throughout the physical noise interval. -/
theorem norm_terminalBaseDrift_le_three_mul
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (κ : ℝ) (x0 : ℝ × ℝ) :
    ‖terminalBaseDrift κ c x0‖ ≤ 3 * ‖x0‖ := by
  have hs := ouRetainedScale_mem_Icc hc0 hc1
  unfold terminalBaseDrift
  calc
    ‖affineRadialTwist κ x0 - ouRetainedScale c • x0‖ ≤
        ‖affineRadialTwist κ x0‖ + ‖ouRetainedScale c • x0‖ :=
      norm_sub_le _ _
    _ ≤ 2 * ‖x0‖ + ouRetainedScale c * ‖x0‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact add_le_add (norm_affineRadialTwist_le_two κ x0) le_rfl
    _ ≤ 2 * ‖x0‖ + 1 * ‖x0‖ := by
      exact add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg x0))
    _ = 3 * ‖x0‖ := by ring

/-- At each fixed physical noise level, the actual posterior velocity at the
contracted centre is eventually bounded by a constant independent of terminal
gap `ε`.  The neighborhood may depend on `c` and `x0`; this theorem is not a
`c`-uniform advected envelope. -/
theorem eventually_norm_posteriorVelocity_at_contractedCentre_le
    {kappa alpha c delta r0 B0 : ℝ} {x0 : ℝ × ℝ}
    (hkappa : 0 < kappa) (hkappaSmall : 4 * |kappa| ≤ alpha)
    (hc : 0 < c) (hc1 : c ≤ 1) (halpha : 18 * alpha < 1)
    (hdelta : 0 < delta)
    (hmargin : radiusSquared x0 ≤ coreThreshold kappa alpha - delta)
    (hr0 : 0 < r0) (hx0B : radiusSquared x0 ≤ B0) :
    ∀ᶠ epsilon in nhdsWithin (0 : ℝ) (Ioi 0),
      ‖posteriorVelocity kappa c (1 - epsilon)
        (ouContractedInterpolation kappa c (1 - epsilon) x0)‖ ≤
          3 * ‖x0‖ + 1 := by
  have hlimit :=
    posteriorVelocity_tendsto_terminalBaseDrift_at_contractedCentre
      hkappa hkappaSmall hc hc1 halpha hdelta hmargin hr0 hx0B
  have hnear := (Metric.tendsto_nhds.mp hlimit) 1 zero_lt_one
  filter_upwards [hnear] with epsilon hepsilon
  have hdrift := norm_terminalBaseDrift_le_three_mul hc.le hc1 kappa x0
  calc
    ‖posteriorVelocity kappa c (1 - epsilon)
        (ouContractedInterpolation kappa c (1 - epsilon) x0)‖ ≤
      ‖posteriorVelocity kappa c (1 - epsilon)
          (ouContractedInterpolation kappa c (1 - epsilon) x0) -
        terminalBaseDrift kappa c x0‖ + ‖terminalBaseDrift kappa c x0‖ := by
          simpa [dist_eq_norm, add_comm] using
            norm_le_insert' (posteriorVelocity kappa c (1 - epsilon)
              (ouContractedInterpolation kappa c (1 - epsilon) x0))
              (terminalBaseDrift kappa c x0)
    _ ≤ 1 + 3 * ‖x0‖ := by
      rw [dist_eq_norm] at hepsilon
      exact add_le_add hepsilon.le hdrift
    _ = 3 * ‖x0‖ + 1 := by ring

/-! ## Counterexample to promotion by pointwise convergence alone -/

/-- Width of the `n`th terminal spike. -/
def terminalSpikeWidth (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

/-- A shrinking terminal spike whose height grows quadratically. -/
def terminalSpike (n : ℕ) (t : ℝ) : ℝ :=
  (Ioc 0 (terminalSpikeWidth n)).indicator
    (fun _ => ((n : ℝ) + 1) ^ 2) t

theorem terminalSpike_nonneg (n : ℕ) (t : ℝ) :
    0 ≤ terminalSpike n t := by
  unfold terminalSpike
  exact Set.indicator_nonneg (fun _ _ => sq_nonneg ((n : ℝ) + 1)) t

/-- Every fixed positive time eventually lies outside the shrinking spike. -/
theorem terminalSpike_tendsto_zero_at_fixed_positive_time
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => terminalSpike n t) atTop (nhds 0) := by
  have hwidth : Tendsto terminalSpikeWidth atTop (nhds 0) := by
    change Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0)
    simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hevent : ∀ᶠ n : ℕ in atTop, terminalSpikeWidth n < t :=
    hwidth.eventually (Iio_mem_nhds ht)
  apply tendsto_const_nhds.congr'
  filter_upwards [hevent] with n hn
  have hnot : t ∉ Ioc 0 (terminalSpikeWidth n) := by
    exact fun hmem => (not_le_of_gt hn) hmem.2
  simp [terminalSpike, hnot]

theorem terminalSpike_integrable (n : ℕ) :
    Integrable (terminalSpike n) (volume.restrict (Ioc (0 : ℝ) 1)) := by
  have hglobal : Integrable (terminalSpike n) volume := by
    unfold terminalSpike
    exact (integrableOn_const (s := Ioc 0 (terminalSpikeWidth n))
      measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  exact hglobal.restrict

/-- Despite fixed-positive-time convergence, the spike's time integral is
exactly `n+1` and hence is unbounded. -/
theorem integral_terminalSpike_restrict_eq (n : ℕ) :
    (∫ t, terminalSpike n t ∂volume.restrict (Ioc (0 : ℝ) 1)) =
      (n : ℝ) + 1 := by
  rw [← integral_indicator measurableSet_Ioc]
  have hsub : Ioc (0 : ℝ) (terminalSpikeWidth n) ⊆ Ioc 0 1 := by
    intro t ht
    have hwidth : terminalSpikeWidth n ≤ 1 := by
      unfold terminalSpikeWidth
      rw [inv_le_one₀]
      · norm_num
      · positivity
    exact ⟨ht.1, le_trans ht.2 hwidth⟩
  have heq : (Ioc (0 : ℝ) 1).indicator (terminalSpike n) = terminalSpike n := by
    ext t
    by_cases ht : t ∈ Ioc 0 (terminalSpikeWidth n)
    · have ht1 := hsub ht
      simp [terminalSpike, ht, ht1]
    · simp [terminalSpike, ht]
  rw [heq]
  unfold terminalSpike
  rw [integral_indicator measurableSet_Ioc, integral_const]
  simp only [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, smul_eq_mul]
  have hwidth0 : 0 ≤ terminalSpikeWidth n := inv_nonneg.mpr (by positivity)
  rw [ENNReal.toReal_ofReal hwidth0]
  unfold terminalSpikeWidth
  field_simp

/-- Consequently no single integrable time function can dominate all spikes.
This formally rules out deriving a common `L¹` envelope from fixed-time
convergence alone. -/
theorem no_common_integrable_envelope_for_terminalSpikes :
    ¬ ∃ h : ℝ → ℝ,
      Integrable h (volume.restrict (Ioc (0 : ℝ) 1)) ∧
      ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
        terminalSpike n t ≤ h t := by
  rintro ⟨h, hh, hdom⟩
  obtain ⟨n, hn⟩ := exists_nat_gt
    (∫ t, h t ∂volume.restrict (Ioc (0 : ℝ) 1))
  have hmono := integral_mono_ae (terminalSpike_integrable n) hh (hdom n)
  rw [integral_terminalSpike_restrict_eq] at hmono
  have hn_real :
      (∫ t, h t ∂volume.restrict (Ioc (0 : ℝ) 1)) < (n : ℝ) := by
    exact_mod_cast hn
  exact (not_lt_of_ge hmono) (lt_trans hn_real (by norm_num))

end

end VPSP.RadialTwistTerminalAdvectedEnvelope

#print axioms VPSP.RadialTwistTerminalAdvectedEnvelope.norm_terminalBaseDrift_le_three_mul
#print axioms VPSP.RadialTwistTerminalAdvectedEnvelope.eventually_norm_posteriorVelocity_at_contractedCentre_le
#print axioms VPSP.RadialTwistTerminalAdvectedEnvelope.terminalSpike_tendsto_zero_at_fixed_positive_time
#print axioms VPSP.RadialTwistTerminalAdvectedEnvelope.integral_terminalSpike_restrict_eq
#print axioms VPSP.RadialTwistTerminalAdvectedEnvelope.no_common_integrable_envelope_for_terminalSpikes
