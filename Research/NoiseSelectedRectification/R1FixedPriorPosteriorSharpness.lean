import Research.NoiseSelectedRectification.R1FixedPriorSpikeSequences

namespace VPSP.R1FixedPriorPosteriorSharpness

open Filter Topology MeasureTheory Set
open scoped ENNReal

noncomputable section

open VPSP.R1FixedPriorSpikeSequences

/-- The raw selected likelihood contribution divided by raw evidence.  This
is the singleton posterior mass once the prior's common finite normalization
factor has been cancelled. -/
def selectedPosteriorMass (n : ℕ) (rawEvidence : ℝ) : ℝ :=
  selectedMass n / rawEvidence

/-- The unnormalised evidence of the fixed prior at its selected noise. -/
def rawEvidence (n : ℕ) : ℝ :=
  ∫ x, likelihood (noiseLevel n) x ∂priorNumerator

/-- The actual raw evidence contains the selected Dirac contribution.  This
is the measure-level lower half of the future selected-versus-remainder
decomposition. -/
theorem selectedMass_le_rawEvidence (n : ℕ) :
    selectedMass n ≤ rawEvidence n := by
  have hatom : ENNReal.ofReal (spikeWeight n) • Measure.dirac (residualLevel n) ≤ priorNumerator := by
    intro S
    change (ENNReal.ofReal (spikeWeight n) • Measure.dirac (residualLevel n)) S ≤
      (volume.restrict (Icc (0 : ℝ) 1) +
        Measure.sum (fun k => ENNReal.ofReal (spikeWeight k) • Measure.dirac (residualLevel k))) S
    rw [Measure.add_apply]
    exact le_add_of_le_right (Measure.le_sum (fun k =>
      ENNReal.ofReal (spikeWeight k) • Measure.dirac (residualLevel k)) n S)
  have hint := integral_mono_measure hatom
    (Eventually.of_forall (fun _ => Real.exp_nonneg _))
    (integrable_likelihood priorNumerator (noiseLevel n))
  change _ ≤ rawEvidence n at hint
  have hcalc : ∫ x, likelihood (noiseLevel n) x ∂
      (ENNReal.ofReal (spikeWeight n) • Measure.dirac (residualLevel n)) = selectedMass n := by
    rw [integral_smul_measure, integral_dirac]
    unfold likelihood VPSP.R1FixedPriorSpikeSequences.residual
    rw [ENNReal.toReal_ofReal (show 0 ≤ spikeWeight n by exact Real.exp_nonneg _)]
    simpa [smul_eq_mul, VPSP.R1FixedPriorSpikeSequences.residual] using
      selected_atom_likelihood_mass n
  change (∫ x, likelihood (noiseLevel n) x ∂
      (ENNReal.ofReal (spikeWeight n) • Measure.dirac (residualLevel n)) ≤ rawEvidence n) at hint
  rwa [hcalc] at hint

theorem rawEvidence_pos (n : ℕ) : 0 < rawEvidence n :=
  lt_of_lt_of_le (Real.exp_pos _) (selectedMass_le_rawEvidence n)

/-- The fixed-prior normalization cancels from every likelihood quotient.
This records the exact scalar identity used when passing from
`priorNumerator` to `fixedPrior`. -/
theorem normalized_prior_quotient_cancel (a z : ℝ) {m : ℝ} (hm : m ≠ 0) :
    ((m⁻¹ * a) / (m⁻¹ * z)) = a / z := by
  field_simp

/-- A measured raw-evidence upper bound yields the precise lower bound for
the selected singleton posterior mass.  The hypothesis is intentionally an
actual evidence inequality, not a synthetic posterior assumption. -/
theorem selectedPosteriorMass_lower_of_rawEvidence_upper
    (n : ℕ) {rawEvidence : ℝ}
    (hraw_pos : 0 < rawEvidence)
    (hupper : rawEvidence ≤ selectedMass n + competingMassUpper n) :
    1 / (1 + competingMassUpper n / selectedMass n) ≤
      selectedPosteriorMass n rawEvidence := by
  unfold selectedPosteriorMass
  have hs : 0 < selectedMass n := Real.exp_pos _
  have hsum : 0 < selectedMass n + competingMassUpper n := by
    apply lt_of_lt_of_le hs
    apply le_add_of_nonneg_right
    unfold competingMassUpper
    positivity
  rw [one_div]
  calc
    (1 + competingMassUpper n / selectedMass n)⁻¹ =
        selectedMass n / (selectedMass n + competingMassUpper n) := by
      field_simp
    _ ≤ selectedMass n / rawEvidence := (div_le_div_iff_of_pos_left hs hsum hraw_pos).mpr hupper

/-- The scalar lower envelope forced by the candidate competing-mass bound
tends to one along the fixed noise sequence. -/
theorem tendsto_selected_lower_envelope_one :
    Tendsto (fun n : ℕ => 1 / (1 + competingMassUpper n / selectedMass n))
      atTop (𝓝 1) := by
  have h := tendsto_competingMassUpper_div_selectedMass_zero
  have hne : (1 : ℝ) + 0 ≠ 0 := by norm_num
  simpa using (tendsto_const_nhds.add h).inv₀ hne

/-- Conditional completion bridge: after proving the actual raw-evidence
bound, the selected atom's normalized posterior mass converges to one.  The
only unresolved premise is exactly the infinite-measure decomposition bound
documented in the R1-S blueprint. -/
theorem tendsto_selectedPosteriorMass_one_of_rawEvidence_upper
    (rawEvidence : ℕ → ℝ)
    (hpos : ∀ n, 0 < rawEvidence n)
    (hupper : ∀ n, rawEvidence n ≤ selectedMass n + competingMassUpper n)
    (hle_one : ∀ n, selectedPosteriorMass n (rawEvidence n) ≤ 1) :
    Tendsto (fun n => selectedPosteriorMass n (rawEvidence n)) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_selected_lower_envelope_one tendsto_const_nhds
  · intro n
    exact selectedPosteriorMass_lower_of_rawEvidence_upper n (hpos n) (hupper n)
  · intro n
    exact hle_one n

/-- A selected atom eventually lies outside every fixed multiple of the noise
scale.  This uses the already checked divergence of its residual/noise ratio.
-/
theorem eventually_selected_atom_outside_noise_multiple (M : ℝ) :
    ∀ᶠ n in atTop,
      M * noiseLevel n ≤ |residual (residualLevel n)| := by
  have hratio := (tendsto_residual_over_noise_atTop.eventually_ge_atTop M)
  filter_upwards [hratio] with n hn
  have hnoise : 0 < noiseLevel n := noiseLevel_pos n
  have hres : 0 < residual (residualLevel n) := Real.exp_pos _
  rw [abs_of_pos hres]
  apply (le_div_iff₀ hnoise).mp
  simpa [mul_comm] using hn

end
end VPSP.R1FixedPriorPosteriorSharpness

#print axioms VPSP.R1FixedPriorPosteriorSharpness.normalized_prior_quotient_cancel
#print axioms VPSP.R1FixedPriorPosteriorSharpness.selectedMass_le_rawEvidence
#print axioms VPSP.R1FixedPriorPosteriorSharpness.rawEvidence_pos
#print axioms VPSP.R1FixedPriorPosteriorSharpness.selectedPosteriorMass_lower_of_rawEvidence_upper
#print axioms VPSP.R1FixedPriorPosteriorSharpness.tendsto_selected_lower_envelope_one
#print axioms VPSP.R1FixedPriorPosteriorSharpness.tendsto_selectedPosteriorMass_one_of_rawEvidence_upper
#print axioms VPSP.R1FixedPriorPosteriorSharpness.eventually_selected_atom_outside_noise_multiple
