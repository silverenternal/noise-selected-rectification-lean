import Research.NoiseSelectedRectification.R1FixedPriorRemainderDecomposition

namespace VPSP.R1FixedPriorLaterTail

open Filter Topology MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

open VPSP.R1FixedPriorSpikeSequences
open VPSP.R1FixedPriorRemainderDecomposition

/-- The part of the atomic evidence strictly after the selected atom, indexed
by its offset from the first later atom. -/
def laterAtomTail (n : ℕ) : ℝ :=
  ∑' j : ℕ, atomEvidence n (n + 1 + j)

/-- The exponential offset envelope is summable. -/
theorem summable_exp_neg_offset : Summable (fun j : ℕ => Real.exp (-(j : ℝ))) := by
  have h := (Real.summable_exp_nat_mul_iff (a := (-1 : ℝ))).mpr (by norm_num)
  convert h using 1
  funext j
  congr 1
  ring

/-- The later atomic tail is summable by the proved pointwise envelope. -/
theorem summable_laterAtomEvidence (n : ℕ) :
    Summable (fun j : ℕ => atomEvidence n (n + 1 + j)) := by
  apply Summable.of_nonneg_of_le (fun j => atomEvidence_nonneg n _)
  · intro j
    exact later_atomEvidence_le_exp_tail_envelope n j
  · exact (summable_exp_neg_offset.mul_left (Real.exp (-2 * scale n)))

/-- The reindexed later tail is bounded by an explicit summable exponential
majorant.  No estimate of the earlier atoms is used here. -/
theorem laterAtomTail_le_exp_envelope_tsum (n : ℕ) :
    laterAtomTail n ≤ Real.exp (-2 * scale n) * ∑' j : ℕ, Real.exp (-(j : ℝ)) := by
  unfold laterAtomTail
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum
    (fun j => later_atomEvidence_le_exp_tail_envelope n j)
    (summable_laterAtomEvidence n)
    (summable_exp_neg_offset.mul_left (Real.exp (-2 * scale n)))

/-- Exact decomposition of the full atomic evidence into its finite prefix
through the selected atom and the reindexed strictly-later tail. -/
theorem atomEvidence_prefix_add_laterAtomTail (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), atomEvidence n k) + laterAtomTail n =
      ∑' k : ℕ, atomEvidence n k := by
  unfold laterAtomTail
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    (summable_atomEvidence n).sum_add_tsum_nat_add (n + 1)

end
end VPSP.R1FixedPriorLaterTail

#print axioms VPSP.R1FixedPriorLaterTail.summable_exp_neg_offset
#print axioms VPSP.R1FixedPriorLaterTail.summable_laterAtomEvidence
#print axioms VPSP.R1FixedPriorLaterTail.laterAtomTail_le_exp_envelope_tsum
#print axioms VPSP.R1FixedPriorLaterTail.atomEvidence_prefix_add_laterAtomTail
