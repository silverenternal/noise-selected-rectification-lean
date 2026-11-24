import Research.NoiseSelectedRectification.R1FixedPriorEarlierAtoms

namespace VPSP.R1FixedPriorRemainderAbsorption

open Filter Topology MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

open VPSP.R1FixedPriorSpikeSequences
open VPSP.R1FixedPriorPosteriorSharpness
open VPSP.R1FixedPriorRemainderDecomposition
open VPSP.R1FixedPriorLaterTail
open VPSP.R1FixedPriorEarlierAtoms

/-- The offset envelope is a geometric series with sum strictly below two. -/
theorem exp_neg_offset_tsum_lt_two :
    (∑' j : ℕ, Real.exp (-(j : ℝ))) < 2 := by
  rw [show (fun j : ℕ => Real.exp (-(j : ℝ))) =
      fun j : ℕ => Real.exp (-1 : ℝ) ^ j by
        funext j
        rw [← Real.exp_nat_mul]
        congr 1
        ring]
  rw [tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))]
  have h : Real.exp (-1 : ℝ) < 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    have he : (2 : ℝ) < Real.exp 1 := by
      have he' := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      norm_num at he' ⊢
      exact he'
    exact one_div_lt_one_div_of_lt (by norm_num) he
  calc
    (1 - Real.exp (-1 : ℝ))⁻¹ = 1 / (1 - Real.exp (-1 : ℝ)) := by rw [inv_eq_one_div]
    _ < 1 / (1 / 2 : ℝ) := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    _ = 2 := by norm_num

/-- The finite early prefix is small enough to be absorbed into one baseline
scale unit. -/
theorem earlier_prefix_le_exp_scale (n : ℕ) :
    n * Real.exp (-(7 * scale n / 4)) ≤ Real.exp (-scale n) := by
  have hn : (n : ℝ) ≤ scale n := by
    calc
      (n : ℝ) ≤ (n : ℝ) + 1 := by norm_num
      _ ≤ scale n := scale_ge_nat n
  have hlinear : (n : ℝ) ≤ Real.exp (3 * scale n / 4) := by
    calc
      (n : ℝ) ≤ scale n := hn
      _ ≤ (1 + scale n / 2) * (1 + scale n / 4) := by
        nlinarith [scale_ge_four n]
      _ ≤ Real.exp (scale n / 2) * Real.exp (scale n / 4) := by
        apply mul_le_mul
        · simpa [add_comm] using Real.add_one_le_exp (scale n / 2)
        · simpa [add_comm] using Real.add_one_le_exp (scale n / 4)
        · linarith [scale_ge_four n]
        · positivity
      _ = Real.exp (3 * scale n / 4) := by
        rw [← Real.exp_add]
        congr 1
        ring
  rw [show -(7 * scale n / 4) = -scale n + -(3 * scale n / 4) by ring,
    Real.exp_add]
  calc
    (n : ℝ) * (Real.exp (-scale n) * Real.exp (-(3 * scale n / 4))) =
        Real.exp (-scale n) * ((n : ℝ) * Real.exp (-(3 * scale n / 4))) := by ring
    _ ≤ Real.exp (-scale n) * 1 := by
      gcongr
      calc
        (n : ℝ) * Real.exp (-(3 * scale n / 4)) ≤
            Real.exp (3 * scale n / 4) * Real.exp (-(3 * scale n / 4)) :=
          mul_le_mul_of_nonneg_right hlinear (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add]; norm_num
    _ = Real.exp (-scale n) := by ring

theorem earlier_atomEvidence_prefix_absorbed (n : ℕ) :
    ∑ k ∈ Finset.range n, atomEvidence n k ≤ Real.exp (-scale n) :=
  (earlier_atomEvidence_prefix_le_seven_fourths_scale n).trans
    (earlier_prefix_le_exp_scale n)

theorem laterAtomTail_le_two_exp_two_scale (n : ℕ) :
    laterAtomTail n ≤ 2 * Real.exp (-2 * scale n) := by
  calc
    laterAtomTail n ≤ Real.exp (-2 * scale n) * ∑' j : ℕ, Real.exp (-(j : ℝ)) :=
      laterAtomTail_le_exp_envelope_tsum n
    _ ≤ Real.exp (-2 * scale n) * 2 := by
      gcongr
      exact exp_neg_offset_tsum_lt_two.le
    _ = 2 * Real.exp (-2 * scale n) := by ring

/-- The actual fixed-prior raw evidence obeys the candidate remainder upper
bound. This discharges the premise of the existing posterior-sharpness bridge. -/
theorem rawEvidence_le_selected_add_competingMassUpper (n : ℕ) :
    rawEvidence n ≤ selectedMass n + competingMassUpper n := by
  rw [rawEvidence_eq_baseline_add_atom_tsum]
  rw [← atomEvidence_prefix_add_laterAtomTail]
  rw [Finset.sum_range_succ, selected_atomEvidence]
  calc
    baselineEvidence n +
        ((∑ x ∈ Finset.range n, atomEvidence n x) + selectedMass n + laterAtomTail n) ≤
      (2 * Real.exp (-scale n)) +
        (Real.exp (-scale n) + selectedMass n + 2 * Real.exp (-2 * scale n)) := by
          gcongr
          · exact baselineEvidence_le_two_exp_scale n
          · exact earlier_atomEvidence_prefix_absorbed n
          · exact laterAtomTail_le_two_exp_two_scale n
    _ = selectedMass n + competingMassUpper n := by
      unfold competingMassUpper
      ring

/-- The selected singleton quotient is bounded by one for the actual
measure-level raw evidence. -/
theorem selectedPosteriorMass_actual_le_one (n : ℕ) :
    selectedPosteriorMass n (rawEvidence n) ≤ 1 := by
  unfold selectedPosteriorMass
  rw [div_le_one₀ (rawEvidence_pos n)]
  exact selectedMass_le_rawEvidence n

/-- The selected fixed atom has normalized posterior mass tending to one
under the actual fixed prior, after the explicit remainder estimate above. -/
theorem tendsto_selectedPosteriorMass_actual_one :
    Tendsto (fun n => selectedPosteriorMass n (rawEvidence n)) atTop (𝓝 1) :=
  tendsto_selectedPosteriorMass_one_of_rawEvidence_upper rawEvidence
    rawEvidence_pos rawEvidence_le_selected_add_competingMassUpper
    selectedPosteriorMass_actual_le_one

end
end VPSP.R1FixedPriorRemainderAbsorption

#print axioms VPSP.R1FixedPriorRemainderAbsorption.exp_neg_offset_tsum_lt_two
#print axioms VPSP.R1FixedPriorRemainderAbsorption.earlier_prefix_le_exp_scale
#print axioms VPSP.R1FixedPriorRemainderAbsorption.earlier_atomEvidence_prefix_absorbed
#print axioms VPSP.R1FixedPriorRemainderAbsorption.laterAtomTail_le_two_exp_two_scale
#print axioms VPSP.R1FixedPriorRemainderAbsorption.rawEvidence_le_selected_add_competingMassUpper
#print axioms VPSP.R1FixedPriorRemainderAbsorption.selectedPosteriorMass_actual_le_one
#print axioms VPSP.R1FixedPriorRemainderAbsorption.tendsto_selectedPosteriorMass_actual_one
