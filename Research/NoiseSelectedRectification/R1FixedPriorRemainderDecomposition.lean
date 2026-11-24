import Research.NoiseSelectedRectification.R1FixedPriorPosteriorSharpness
import Research.NoiseSelectedRectification.P1GaussianNormalProfile

namespace VPSP.R1FixedPriorRemainderDecomposition

open Filter Topology MeasureTheory Set
open scoped ENNReal

noncomputable section

open VPSP.R1FixedPriorSpikeSequences
open VPSP.R1FixedPriorPosteriorSharpness

def baselineEvidence (n : ℕ) : ℝ :=
  ∫ x in Icc (0 : ℝ) 1, likelihood (noiseLevel n) x

def atomEvidence (n k : ℕ) : ℝ :=
  spikeWeight k * likelihood (noiseLevel n) (residualLevel k)

theorem atomEvidence_nonneg (n k : ℕ) : 0 ≤ atomEvidence n k := by
  unfold atomEvidence
  exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)

theorem atomEvidence_le_spikeWeight (n k : ℕ) : atomEvidence n k ≤ spikeWeight k := by
  unfold atomEvidence
  apply mul_le_of_le_one_right (Real.exp_nonneg _)
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg (residualLevel k))) (by positivity)

theorem summable_atomEvidence (n : ℕ) : Summable (atomEvidence n) :=
  Summable.of_nonneg_of_le (atomEvidence_nonneg n)
    (atomEvidence_le_spikeWeight n) summable_spikeWeight

theorem rawEvidence_eq_baseline_add_atom_tsum (n : ℕ) :
    rawEvidence n = baselineEvidence n + ∑' k, atomEvidence n k := by
  let f : ℝ → ℝ := likelihood (noiseLevel n)
  let μ : ℕ → Measure ℝ := fun k => ENNReal.ofReal (spikeWeight k) • Measure.dirac (residualLevel k)
  have hsum : Summable (fun k => (ENNReal.ofReal (spikeWeight k)).toReal * ‖f (residualLevel k)‖) := by
    have hrewrite : (fun k => (ENNReal.ofReal (spikeWeight k)).toReal * ‖f (residualLevel k)‖) =
        fun k => atomEvidence n k := by
      funext k
      unfold f atomEvidence likelihood VPSP.R1FixedPriorSpikeSequences.residual
      rw [ENNReal.toReal_ofReal (show 0 ≤ spikeWeight k by exact Real.exp_nonneg _)]
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    rw [hrewrite]
    exact summable_atomEvidence n
  have hatom_integrable : Integrable f (Measure.sum μ) := by
    apply Integrable.mono_measure (integrable_likelihood priorNumerator (noiseLevel n))
    intro S
    change (Measure.sum μ) S ≤ (volume.restrict (Icc (0 : ℝ) 1) + Measure.sum μ) S
    rw [Measure.add_apply]
    exact le_add_of_le_right le_rfl
  have hsum_formula : ∫ x, f x ∂Measure.sum μ = ∑' k, atomEvidence n k := by
    rw [integral_sum_dirac_eq_tsum (fun k => ENNReal.ofReal_ne_top) hsum]
    congr 1
    funext k
    unfold f atomEvidence
    rw [ENNReal.toReal_ofReal (show 0 ≤ spikeWeight k by exact Real.exp_nonneg _)]
    simp [smul_eq_mul]
  unfold rawEvidence priorNumerator baselineEvidence
  rw [integral_add_measure (integrable_likelihood _ _) hatom_integrable, hsum_formula]

theorem selected_atomEvidence (n : ℕ) : atomEvidence n n = selectedMass n := by
  unfold atomEvidence
  exact selected_atom_likelihood_mass n

/-- The continuous part of the fixed prior is bounded by the exact full-line
Gaussian mass at the selected noise.  This establishes the true `O(epsilon)`
baseline scale before any comparison with the exponential spike scale. -/
theorem baselineEvidence_le_fullGaussianMass (n : ℕ) :
    baselineEvidence n ≤ Real.sqrt (Real.pi / (1 / (2 * noiseLevel n ^ 2))) := by
  have hb : 0 < 1 / (2 * noiseLevel n ^ 2) := by
    apply one_div_pos.mpr
    exact mul_pos (by norm_num) (sq_pos_of_pos (noiseLevel_pos n))
  have hgaussian : Integrable (likelihood (noiseLevel n)) volume := by
    convert integrable_exp_neg_mul_sq hb using 1
    funext x
    unfold likelihood VPSP.R1FixedPriorSpikeSequences.residual
    congr 1
    field_simp [ne_of_gt (noiseLevel_pos n)]
  apply VPSP.P1GaussianNormalProfile.setIntegral_le_gaussianMass
    (g := likelihood (noiseLevel n)) (s := Icc (0 : ℝ) 1) hb measurableSet_Icc
  · exact hgaussian.integrableOn
  · intro x hx
    unfold likelihood VPSP.R1FixedPriorSpikeSequences.residual
    field_simp [ne_of_gt (noiseLevel_pos n)]
    exact le_rfl

theorem fullGaussianMass_at_noiseLevel (n : ℕ) :
    Real.sqrt (Real.pi / (1 / (2 * noiseLevel n ^ 2))) =
      Real.sqrt (2 * Real.pi) * noiseLevel n := by
  have hmass := VPSP.P1GaussianNormalProfile.gaussianMass_halfLinearScale
    (a := 2) (epsilon := noiseLevel n) (by norm_num) (noiseLevel_pos n)
  convert hmass using 1 <;> ring_nf

/-- The numerical constant in the R1 candidate is valid for the actual
continuous baseline. -/
theorem fullGaussianMass_at_noiseLevel_le_two_exp_scale (n : ℕ) :
    Real.sqrt (2 * Real.pi) * noiseLevel n ≤ 2 * Real.exp (-scale n) := by
  have hs : 0 < scale n := scale_pos n
  have hsqrt : 0 < Real.sqrt (scale n) := Real.sqrt_pos.2 hs
  have hleft : 0 ≤ Real.sqrt (2 * Real.pi) * noiseLevel n :=
    mul_nonneg (Real.sqrt_nonneg _) (noiseLevel_pos n).le
  have hright : 0 ≤ 2 * Real.exp (-scale n) := by positivity
  apply (sq_le_sq₀ hleft hright).mp
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi),
    noiseLevel, div_pow, mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)),
    Real.sq_sqrt hs.le]
  have hpi : Real.pi ≤ scale n := le_trans Real.pi_lt_four.le (scale_ge_four n)
  have hexp : 0 < Real.exp (-2 * scale n) := Real.exp_pos _
  have hres : residualLevel n ^ 2 = Real.exp (-2 * scale n) := by
    unfold residualLevel
    calc
      Real.exp (-scale n) ^ 2 = Real.exp (-scale n) * Real.exp (-scale n) := pow_two _
      _ = Real.exp ((-scale n) + (-scale n)) := (Real.exp_add _ _).symm
      _ = Real.exp (-2 * scale n) := by congr 1; ring
  have hexp_sq : Real.exp (-scale n) ^ 2 = Real.exp (-2 * scale n) := by
    calc
      Real.exp (-scale n) ^ 2 = Real.exp (-scale n) * Real.exp (-scale n) := pow_two _
      _ = Real.exp ((-scale n) + (-scale n)) := (Real.exp_add _ _).symm
      _ = Real.exp (-2 * scale n) := by congr 1; ring
  rw [hres, mul_pow, hexp_sq]
  field_simp [hsqrt.ne']
  nlinarith

theorem baselineEvidence_le_two_exp_scale (n : ℕ) :
    baselineEvidence n ≤ 2 * Real.exp (-scale n) :=
  (baselineEvidence_le_fullGaussianMass n).trans
    ((fullGaussianMass_at_noiseLevel n).le.trans
      (fullGaussianMass_at_noiseLevel_le_two_exp_scale n))

/-- The first genuinely later atom already has the target tail scale.  Its
likelihood is at most one and its fixed prior weight is exactly
`exp (-2 * scale n)`. -/
theorem first_later_atomEvidence_le_exp_two_scale (n : ℕ) :
    atomEvidence n (n + 1) ≤ Real.exp (-2 * scale n) := by
  calc
    atomEvidence n (n + 1) ≤ spikeWeight (n + 1) := atomEvidence_le_spikeWeight n (n + 1)
    _ = Real.exp (-2 * scale n) := by
      unfold spikeWeight scale
      congr 1
      rw [show n + 1 + 1 = (n + 1) + 1 by omega, pow_succ]
      ring

/-- Elementary discrete growth used to reindex the later atomic tail. -/
theorem four_pow_succ_ge_four_add (j : ℕ) : (4 : ℝ) ^ (j + 1) ≥ 4 + j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ]
    have hnon : 0 ≤ (4 : ℝ) ^ (j + 1) := by positivity
    norm_num at ih ⊢
    nlinarith

/-- Pointwise geometric envelope for every later fixed atom.  The likelihood
factor has already been discarded only via its proved `≤ 1` bound. -/
theorem later_atomEvidence_le_exp_tail_envelope (n j : ℕ) :
    atomEvidence n (n + 1 + j) ≤ Real.exp (-2 * scale n) * Real.exp (-j) := by
  calc
    atomEvidence n (n + 1 + j) ≤ spikeWeight (n + 1 + j) :=
      atomEvidence_le_spikeWeight n _
    _ ≤ Real.exp (-2 * scale n) * Real.exp (-j) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      unfold scale
      rw [show n + 1 + j + 1 = (n + 1) + (j + 1) by omega, pow_add]
      have hpow := four_pow_succ_ge_four_add j
      have hs : 4 ≤ (4 : ℝ) ^ (n + 1) := by
        simpa [scale] using scale_ge_four n
      norm_num at hpow
      nlinarith

end
end VPSP.R1FixedPriorRemainderDecomposition

#print axioms VPSP.R1FixedPriorRemainderDecomposition.atomEvidence_nonneg
#print axioms VPSP.R1FixedPriorRemainderDecomposition.atomEvidence_le_spikeWeight
#print axioms VPSP.R1FixedPriorRemainderDecomposition.summable_atomEvidence
#print axioms VPSP.R1FixedPriorRemainderDecomposition.rawEvidence_eq_baseline_add_atom_tsum
#print axioms VPSP.R1FixedPriorRemainderDecomposition.selected_atomEvidence
#print axioms VPSP.R1FixedPriorRemainderDecomposition.baselineEvidence_le_fullGaussianMass
#print axioms VPSP.R1FixedPriorRemainderDecomposition.fullGaussianMass_at_noiseLevel
#print axioms VPSP.R1FixedPriorRemainderDecomposition.fullGaussianMass_at_noiseLevel_le_two_exp_scale
#print axioms VPSP.R1FixedPriorRemainderDecomposition.baselineEvidence_le_two_exp_scale
#print axioms VPSP.R1FixedPriorRemainderDecomposition.first_later_atomEvidence_le_exp_two_scale
#print axioms VPSP.R1FixedPriorRemainderDecomposition.four_pow_succ_ge_four_add
#print axioms VPSP.R1FixedPriorRemainderDecomposition.later_atomEvidence_le_exp_tail_envelope
