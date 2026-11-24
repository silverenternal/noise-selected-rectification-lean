import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace VPSP.R1FixedPriorSpikeSequences

open Filter Topology MeasureTheory Set
open scoped ENNReal

noncomputable section

def scale (n : ℕ) : ℝ := 4 ^ (n + 1)
def residualLevel (n : ℕ) : ℝ := Real.exp (-scale n)
def spikeWeight (n : ℕ) : ℝ := Real.exp (-scale n / 2)
def noiseLevel (n : ℕ) : ℝ := Real.sqrt 2 * residualLevel n / Real.sqrt (scale n)
def selectedMass (n : ℕ) : ℝ := Real.exp (-3 * scale n / 4)
def competingMassUpper (n : ℕ) : ℝ :=
  3 * Real.exp (-scale n) + 2 * Real.exp (-2 * scale n)
def residual (x : ℝ) : ℝ := x
def likelihood (ε x : ℝ) : ℝ := Real.exp (-(residual x ^ 2) / (2 * ε ^ 2))

theorem scale_ge_nat (n : ℕ) : (n : ℝ) + 1 ≤ scale n := by
  induction n with
  | zero => norm_num [scale]
  | succ n ih =>
    simp only [scale, pow_succ, Nat.cast_add, Nat.cast_one] at *
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 4 by norm_num) n]

theorem scale_ge_four (n : ℕ) : 4 ≤ scale n := by
  have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num)
    (show 1 ≤ n + 1 by omega)
  simpa [scale] using h

theorem scale_pos (n : ℕ) : 0 < scale n := lt_of_lt_of_le (by norm_num) (scale_ge_four n)

theorem summable_spikeWeight : Summable spikeWeight := by
  have h := Real.summable_exp_nat_mul_of_ge (c := (-1 / 2 : ℝ)) (by norm_num)
    (f := scale) (fun n => (le_add_of_nonneg_right zero_le_one).trans (scale_ge_nat n))
  convert h using 1
  ext n
  change Real.exp (-scale n / 2) = Real.exp (-1 / 2 * scale n)
  congr 1
  ring

/-- One fixed finite prior numerator: continuous baseline plus fixed atoms. -/
def priorNumerator : Measure ℝ :=
  volume.restrict (Icc 0 1) +
    Measure.sum (fun n => ENNReal.ofReal (spikeWeight n) • Measure.dirac (residualLevel n))

theorem priorNumerator_univ : priorNumerator univ = 1 + ∑' n, ENNReal.ofReal (spikeWeight n) := by
  simp [priorNumerator, Measure.sum_apply _ MeasurableSet.univ]

instance priorNumerator_finite : IsFiniteMeasure priorNumerator := by
  constructor
  rw [priorNumerator_univ]
  exact ENNReal.add_lt_top.mpr ⟨by simp, summable_spikeWeight.tsum_ofReal_lt_top⟩

theorem priorNumerator_ne_zero : priorNumerator ≠ 0 := by
  intro h
  have hm := congrArg (fun μ : Measure ℝ => μ univ) h
  rw [priorNumerator_univ] at hm
  have hm' : (1 : ℝ≥0∞) + ∑' n, ENNReal.ofReal (spikeWeight n) = 0 := hm
  have : (1 : ℝ≥0∞) ≤ 0 := by simpa only [hm'] using
    (le_add_right (le_refl (1 : ℝ≥0∞)) : 1 ≤ 1 + ∑' n, ENNReal.ofReal (spikeWeight n))
  simp at this

/-- The fixed probability prior has no noise parameter. -/
def fixedPrior : ProbabilityMeasure ℝ :=
  FiniteMeasure.normalize (⟨priorNumerator, inferInstance⟩ : FiniteMeasure ℝ)

theorem fixedPrior_isProbability : IsProbabilityMeasure (fixedPrior : Measure ℝ) := inferInstance

theorem integrable_likelihood (ν : Measure ℝ) [IsFiniteMeasure ν] (ε : ℝ) :
    Integrable (likelihood ε) ν := by
  apply (integrable_const (1 : ℝ)).mono' (by unfold likelihood residual; fun_prop)
  filter_upwards with x
  unfold likelihood
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- A genuine continuous baseline supplies the small-noise polynomial floor. -/
theorem baseline_evidence_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.exp (-1 / 2) * ε ≤ ∫ x in Icc (0 : ℝ) 1, likelihood ε x := by
  have hpoint : ∀ x ∈ Icc (0 : ℝ) ε, Real.exp (-1 / 2) ≤ likelihood ε x := by
    intro x hx
    apply Real.exp_le_exp.mpr
    change -1 / 2 ≤ -(x ^ 2) / (2 * ε ^ 2)
    apply (le_div_iff₀ (by positivity : 0 < 2 * ε ^ 2)).mpr
    nlinarith [sq_le_sq₀ hx.1 hε.le |>.mpr hx.2]
  have hInt : IntegrableOn (likelihood ε) (Icc (0 : ℝ) 1) :=
    integrable_likelihood _ ε
  have hsub : Icc (0 : ℝ) ε ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hε1
  calc
    Real.exp (-1 / 2) * ε = ∫ _x in Icc (0 : ℝ) ε, Real.exp (-1 / 2) := by
      rw [setIntegral_const]
      simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hε.le, mul_comm]
    _ ≤ ∫ x in Icc (0 : ℝ) ε, likelihood ε x :=
      setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc]))
        (hInt.mono_set hsub) measurableSet_Icc hpoint
    _ ≤ ∫ x in Icc (0 : ℝ) 1, likelihood ε x :=
      setIntegral_mono_set hInt (Eventually.of_forall (fun _ => Real.exp_nonneg _))
        (Eventually.of_forall (fun _ hx => hsub hx))

/-- The fixed normalized probability prior has an actual linear evidence
floor. The constant is derived from its finite total mass and baseline. -/
theorem exists_fixedPrior_evidence_floor :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      c * ε ≤ ∫ x, likelihood ε x ∂(fixedPrior : Measure ℝ) := by
  let fm : FiniteMeasure ℝ := ⟨priorNumerator, inferInstance⟩
  have hfm : fm ≠ 0 := by
    intro h
    exact priorNumerator_ne_zero (congrArg (fun m : FiniteMeasure ℝ => (m : Measure ℝ)) h)
  have hmpos : 0 < fm.mass := pos_iff_ne_zero.mpr (fm.mass_nonzero_iff.mpr hfm)
  have hfactor : 0 < ((fm.mass⁻¹ : NNReal) : ℝ) := by exact_mod_cast inv_pos.mpr hmpos
  refine ⟨((fm.mass⁻¹ : NNReal) : ℝ) * Real.exp (-1 / 2),
    mul_pos hfactor (Real.exp_pos _), ?_⟩
  intro ε hε hε1
  have hprior : (fixedPrior : Measure ℝ) = fm.mass⁻¹ • priorNumerator :=
    fm.toMeasure_normalize_eq_of_nonzero hfm
  rw [hprior, integral_smul_nnreal_measure]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hfactor.le
  apply (baseline_evidence_lower hε hε1).trans
  have hbase : volume.restrict (Icc (0 : ℝ) 1) ≤ priorNumerator := by
    intro S
    change (volume.restrict (Icc (0 : ℝ) 1)) S ≤
      (volume.restrict (Icc (0 : ℝ) 1)) S + _
    exact le_add_right le_rfl
  exact integral_mono_measure hbase
    (Eventually.of_forall (fun _ => Real.exp_nonneg _)) (integrable_likelihood priorNumerator ε)

theorem selected_atom_likelihood_mass (n : ℕ) :
    spikeWeight n * Real.exp (-(residual (residualLevel n) ^ 2) / (2 * noiseLevel n ^ 2)) =
      selectedMass n := by
  have hsqrt : Real.sqrt (scale n) ^ 2 = scale n := Real.sq_sqrt (scale_pos n).le
  have hlevel : residualLevel n ≠ 0 := (Real.exp_pos _).ne'
  have hscale : scale n ≠ 0 := (scale_pos n).ne'
  have harg : -(residual (residualLevel n) ^ 2) / (2 * noiseLevel n ^ 2) = -scale n / 4 := by
    simp only [residual, noiseLevel, div_pow, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), hsqrt]
    field_simp
    ring
  rw [harg, spikeWeight, ← Real.exp_add, selectedMass]
  congr 1
  ring

theorem residual_over_noise (n : ℕ) :
    residual (residualLevel n) / noiseLevel n = Real.sqrt (scale n) / Real.sqrt 2 := by
  have hlevel : residualLevel n ≠ 0 := (Real.exp_pos _).ne'
  simp only [residual, noiseLevel]
  field_simp

theorem tendsto_scale_atTop : Tendsto scale atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop b] with n hn
  exact hn.trans ((le_add_of_nonneg_right zero_le_one).trans (scale_ge_nat n))

theorem tendsto_residualLevel_zero : Tendsto residualLevel atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_scale_atTop)

theorem noiseLevel_pos (n : ℕ) : 0 < noiseLevel n :=
  div_pos (mul_pos (Real.sqrt_pos.2 (by norm_num)) (Real.exp_pos _))
    (Real.sqrt_pos.2 (scale_pos n))

theorem noiseLevel_le_residualLevel (n : ℕ) : noiseLevel n ≤ residualLevel n := by
  have hs : Real.sqrt 2 ≤ Real.sqrt (scale n) :=
    Real.sqrt_le_sqrt (le_trans (by norm_num) (scale_ge_four n))
  apply (div_le_iff₀ (Real.sqrt_pos.2 (scale_pos n))).2
  exact (mul_le_mul_of_nonneg_right hs (Real.exp_nonneg _)).trans_eq (mul_comm _ _)

theorem tendsto_noiseLevel_zero : Tendsto noiseLevel atTop (𝓝 0) :=
  squeeze_zero (fun n => (noiseLevel_pos n).le) noiseLevel_le_residualLevel
    tendsto_residualLevel_zero

theorem tendsto_residual_over_noise_atTop :
    Tendsto (fun n => residual (residualLevel n) / noiseLevel n) atTop atTop := by
  simp_rw [residual_over_noise]
  exact (Real.tendsto_sqrt_atTop.comp tendsto_scale_atTop).atTop_div_const
    (Real.sqrt_pos.2 (by norm_num))

/-- Exact relative error in the candidate competing-mass estimate. This
scalar identity does not itself assert that the posterior denominator has
already been bounded by `competingMassUpper`. -/
theorem competingMassUpper_div_selectedMass (n : ℕ) :
    competingMassUpper n / selectedMass n =
      3 * Real.exp (-scale n / 4) + 2 * Real.exp (-5 * scale n / 4) := by
  unfold competingMassUpper selectedMass
  simp only [add_div, mul_div_assoc, ← Real.exp_sub]
  congr 2 <;> congr 1 <;> ring

theorem tendsto_competingMassUpper_div_selectedMass_zero :
    Tendsto (fun n => competingMassUpper n / selectedMass n) atTop (𝓝 0) := by
  simp_rw [competingMassUpper_div_selectedMass]
  have h1 : Tendsto (fun n => Real.exp (-scale n / 4)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_neg_atTop_atBot.comp tendsto_scale_atTop).atBot_div_const (by norm_num))
  have h5 : Tendsto (fun n => Real.exp (-5 * scale n / 4)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      ((tendsto_neg_atTop_atBot.comp (tendsto_scale_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 5))).atBot_div_const
        (by norm_num : (0 : ℝ) < 4))
    simpa only [neg_mul, Function.comp_def] using h
  simpa using (h1.const_mul 3).add (h5.const_mul 2)

end
end VPSP.R1FixedPriorSpikeSequences

#print axioms VPSP.R1FixedPriorSpikeSequences.summable_spikeWeight
#print axioms VPSP.R1FixedPriorSpikeSequences.fixedPrior_isProbability
#print axioms VPSP.R1FixedPriorSpikeSequences.exists_fixedPrior_evidence_floor
#print axioms VPSP.R1FixedPriorSpikeSequences.selected_atom_likelihood_mass
#print axioms VPSP.R1FixedPriorSpikeSequences.tendsto_noiseLevel_zero
#print axioms VPSP.R1FixedPriorSpikeSequences.tendsto_residual_over_noise_atTop
#print axioms VPSP.R1FixedPriorSpikeSequences.tendsto_competingMassUpper_div_selectedMass_zero
