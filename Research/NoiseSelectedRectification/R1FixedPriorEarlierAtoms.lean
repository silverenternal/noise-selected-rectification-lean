import Research.NoiseSelectedRectification.R1FixedPriorLaterTail

namespace VPSP.R1FixedPriorEarlierAtoms

open Filter Topology MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

open VPSP.R1FixedPriorSpikeSequences
open VPSP.R1FixedPriorRemainderDecomposition

/-- An index strictly before `n` has scale at most one fourth of the
selected scale. -/
theorem four_mul_scale_le_of_lt {k n : ℕ} (hkn : k < n) :
    4 * scale k ≤ scale n := by
  unfold scale
  rw [show 4 * (4 : ℝ) ^ (k + 1) = 4 ^ (k + 2) by rw [pow_succ]; ring]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- At the selected noise, an earlier residual has likelihood exponent at
least the selected scale. -/
theorem scale_le_earlier_likelihood_exponent {k n : ℕ} (hkn : k < n) :
    scale n ≤ residualLevel k ^ 2 / (2 * noiseLevel n ^ 2) := by
  have hscale : 4 * scale k ≤ scale n := four_mul_scale_le_of_lt hkn
  have hsn : 0 < scale n := scale_pos n
  have hsk : 0 < scale k := scale_pos k
  have hdiff : 3 ≤ 2 * (scale n - scale k) := by
    have : scale k ≤ scale n / 4 := by linarith
    nlinarith [scale_ge_four n]
  have hexp : 4 ≤ Real.exp (2 * (scale n - scale k)) := by
    calc
      (4 : ℝ) ≤ 1 + 2 * (scale n - scale k) := by linarith
      _ ≤ Real.exp (2 * (scale n - scale k)) := by
        simpa [add_comm] using Real.add_one_le_exp (2 * (scale n - scale k))
  have hformula : residualLevel k ^ 2 / (2 * noiseLevel n ^ 2) =
      (scale n / 4) * Real.exp (2 * (scale n - scale k)) := by
    simp only [residualLevel, noiseLevel]
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt hsn.le]
    rw [show Real.exp (-scale k) ^ 2 = Real.exp (-2 * scale k) by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring]
    rw [show Real.exp (-scale n) ^ 2 = Real.exp (-2 * scale n) by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring]
    field_simp [Real.exp_ne_zero]
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
    ring_nf
    rw [← Real.exp_add]
    congr 1
    ring_nf
  rw [hformula]
  nlinarith

/-- The same exact calculation yields a stronger fixed numerical exponent.
The constant `7 / 4` comes only from `exp x >= 1 + x` and `s_n >= 4`. -/
theorem seven_fourths_scale_le_earlier_likelihood_exponent {k n : ℕ} (hkn : k < n) :
    7 * scale n / 4 ≤ residualLevel k ^ 2 / (2 * noiseLevel n ^ 2) := by
  have hscale : 4 * scale k ≤ scale n := four_mul_scale_le_of_lt hkn
  have hsn : 0 < scale n := scale_pos n
  have hdiff : 3 * scale n / 2 ≤ 2 * (scale n - scale k) := by
    nlinarith
  have hexp : 7 ≤ Real.exp (2 * (scale n - scale k)) := by
    calc
      (7 : ℝ) ≤ 1 + 2 * (scale n - scale k) := by
        nlinarith [scale_ge_four n]
      _ ≤ Real.exp (2 * (scale n - scale k)) := by
        simpa [add_comm] using Real.add_one_le_exp (2 * (scale n - scale k))
  have hformula : residualLevel k ^ 2 / (2 * noiseLevel n ^ 2) =
      (scale n / 4) * Real.exp (2 * (scale n - scale k)) := by
    simp only [residualLevel, noiseLevel]
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt hsn.le]
    rw [show Real.exp (-scale k) ^ 2 = Real.exp (-2 * scale k) by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring]
    rw [show Real.exp (-scale n) ^ 2 = Real.exp (-2 * scale n) by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring]
    field_simp [Real.exp_ne_zero]
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
    ring_nf
    rw [← Real.exp_add]
    congr 1
    ring_nf
  rw [hformula]
  nlinarith

/-- Every strictly earlier atom is exponentially suppressed at the selected
noise.  This is a pointwise statement about the actual fixed sequences. -/
theorem earlier_atomEvidence_le_exp_scale {k n : ℕ} (hkn : k < n) :
    atomEvidence n k ≤ Real.exp (-scale n) := by
  have hweight : spikeWeight k ≤ 1 := by
    unfold spikeWeight
    exact Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (scale_pos k).le) (by norm_num))
  have hexponent := scale_le_earlier_likelihood_exponent hkn
  have hlikelihood : likelihood (noiseLevel n) (residualLevel k) ≤ Real.exp (-scale n) := by
    unfold likelihood VPSP.R1FixedPriorSpikeSequences.residual
    apply Real.exp_le_exp.mpr
    simpa only [neg_div] using (neg_le_neg hexponent)
  unfold atomEvidence
  calc
    spikeWeight k * likelihood (noiseLevel n) (residualLevel k) ≤
        1 * likelihood (noiseLevel n) (residualLevel k) :=
      mul_le_mul_of_nonneg_right hweight (Real.exp_nonneg _)
    _ ≤ Real.exp (-scale n) := by simpa using hlikelihood

/-- A strengthened pointwise early-atom estimate extracted from the same
actual likelihood exponent. -/
theorem earlier_atomEvidence_le_exp_seven_fourths_scale {k n : ℕ} (hkn : k < n) :
    atomEvidence n k ≤ Real.exp (-(7 * scale n / 4)) := by
  have hweight : spikeWeight k ≤ 1 := by
    unfold spikeWeight
    exact Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (scale_pos k).le) (by norm_num))
  have hexponent := seven_fourths_scale_le_earlier_likelihood_exponent hkn
  have hlikelihood : likelihood (noiseLevel n) (residualLevel k) ≤
      Real.exp (-(7 * scale n / 4)) := by
    unfold likelihood VPSP.R1FixedPriorSpikeSequences.residual
    apply Real.exp_le_exp.mpr
    simpa only [neg_div] using (neg_le_neg hexponent)
  unfold atomEvidence
  calc
    spikeWeight k * likelihood (noiseLevel n) (residualLevel k) ≤
        1 * likelihood (noiseLevel n) (residualLevel k) :=
      mul_le_mul_of_nonneg_right hweight (Real.exp_nonneg _)
    _ ≤ Real.exp (-(7 * scale n / 4)) := by simpa using hlikelihood

/-- The full finite prefix strictly before the selected atom has a uniform
pointwise-derived bound.  It is deliberately kept in the exact finite form
needed by the later `tsum` decomposition. -/
theorem earlier_atomEvidence_prefix_le (n : ℕ) :
    ∑ k ∈ Finset.range n, atomEvidence n k ≤ n * Real.exp (-scale n) := by
  calc
    ∑ k ∈ Finset.range n, atomEvidence n k ≤
        ∑ k ∈ Finset.range n, Real.exp (-scale n) := by
      gcongr with k hk
      exact earlier_atomEvidence_le_exp_scale (Finset.mem_range.mp hk)
    _ = n * Real.exp (-scale n) := by simp [nsmul_eq_mul]

theorem earlier_atomEvidence_prefix_le_seven_fourths_scale (n : ℕ) :
    ∑ k ∈ Finset.range n, atomEvidence n k ≤
      n * Real.exp (-(7 * scale n / 4)) := by
  calc
    ∑ k ∈ Finset.range n, atomEvidence n k ≤
        ∑ k ∈ Finset.range n, Real.exp (-(7 * scale n / 4)) := by
      gcongr with k hk
      exact earlier_atomEvidence_le_exp_seven_fourths_scale (Finset.mem_range.mp hk)
    _ = n * Real.exp (-(7 * scale n / 4)) := by simp [nsmul_eq_mul]

end
end VPSP.R1FixedPriorEarlierAtoms

#print axioms VPSP.R1FixedPriorEarlierAtoms.four_mul_scale_le_of_lt
#print axioms VPSP.R1FixedPriorEarlierAtoms.scale_le_earlier_likelihood_exponent
#print axioms VPSP.R1FixedPriorEarlierAtoms.seven_fourths_scale_le_earlier_likelihood_exponent
#print axioms VPSP.R1FixedPriorEarlierAtoms.earlier_atomEvidence_le_exp_scale
#print axioms VPSP.R1FixedPriorEarlierAtoms.earlier_atomEvidence_le_exp_seven_fourths_scale
#print axioms VPSP.R1FixedPriorEarlierAtoms.earlier_atomEvidence_prefix_le
#print axioms VPSP.R1FixedPriorEarlierAtoms.earlier_atomEvidence_prefix_le_seven_fourths_scale
