import Mathlib

/-!
# Persistent schedules force symmetry breaking

This module isolates the deterministic telescoping argument needed after the
Gaussian angle recurrence supplies a uniform decrement away from zero.  It
does not assume or assert the analytic angle estimate.
-/

namespace VPSP

def HasUnboundedTailMass (weight : Nat → ℝ) : Prop :=
  ∀ start bound, ∃ steps, bound < ∑ index ∈ Finset.range steps, weight (start + index)

/-- For nonnegative schedules, failure of summability is exactly the
unbounded tail-mass condition used by the deterministic selection argument.

The shift in the definition is essential: a divergent total budget must
remain divergent after every finite prefix has already been spent.  This is
not an additional annealing hypothesis; it follows from positivity and the
standard monotone partial-sum criterion for real series. -/
theorem hasUnboundedTailMass_of_not_summable
    (weight : Nat → ℝ) (hweight : ∀ step, 0 ≤ weight step)
    (hnonsummable : ¬ Summable weight) :
    HasUnboundedTailMass weight := by
  have htend : Filter.Tendsto
      (fun steps : Nat => ∑ index ∈ Finset.range steps, weight index)
      Filter.atTop Filter.atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hweight).1 hnonsummable
  intro start bound
  obtain ⟨threshold, hthreshold⟩ := Filter.eventually_atTop.1
    ((Filter.tendsto_atTop.1 htend)
      ((∑ index ∈ Finset.range start, weight index) + bound + 1))
  let endpoint : Nat := max start threshold
  let steps : Nat := endpoint - start
  have hstart : start ≤ endpoint := by
    dsimp [endpoint]
    exact Nat.le_max_left _ _
  have hthresholdLe : threshold ≤ endpoint := by
    dsimp [endpoint]
    exact Nat.le_max_right _ _
  have hendpoint :
      (∑ index ∈ Finset.range start, weight index) + bound + 1 ≤
        ∑ index ∈ Finset.range endpoint, weight index :=
    hthreshold endpoint hthresholdLe
  have hsplit :
      (∑ index ∈ Finset.range endpoint, weight index) =
        (∑ index ∈ Finset.range start, weight index) +
          ∑ index ∈ Finset.range steps, weight (start + index) := by
    have hsum := Finset.sum_range_add weight start steps
    have hendpoint : start + steps = endpoint := by
      dsimp [steps]
      exact Nat.add_sub_of_le hstart
    simpa [hendpoint] using hsum
  refine ⟨steps, ?_⟩
  rw [hsplit] at hendpoint
  linarith

theorem weighted_decrement_telescopes (state weight : Nat → ℝ) (rate : ℝ)
    (decrement : ∀ step, state (step + 1) ≤ state step - rate * weight step) :
    ∀ steps, state steps ≤ state 0 - rate * ∑ index ∈ Finset.range steps, weight index := by
  intro steps
  induction steps with
  | zero => simp
  | succ steps inductionHypothesis =>
      calc
        state (steps + 1) ≤ state steps - rate * weight steps := decrement steps
        _ ≤ (state 0 - rate * ∑ index ∈ Finset.range steps, weight index) -
              rate * weight steps := sub_le_sub_right inductionHypothesis _
        _ = state 0 - rate * ∑ index ∈ Finset.range (steps + 1), weight index := by
          rw [Finset.sum_range_succ]
          ring

theorem no_nonnegative_orbit_with_uniform_persistent_decrement
    (state weight : Nat → ℝ) (rate : ℝ)
    (stateNonnegative : ∀ step, 0 ≤ state step)
    (ratePositive : 0 < rate)
    (persistent : HasUnboundedTailMass weight)
    (decrement : ∀ step, state (step + 1) ≤ state step - rate * weight step) : False := by
  obtain ⟨steps, massLarge⟩ := persistent 0 (state 0 / rate)
  have costDominates : state 0 < rate * ∑ index ∈ Finset.range steps, weight index := by
    simpa [Nat.zero_add, mul_comm] using (div_lt_iff₀ ratePositive).mp massLarge
  have telescope := weighted_decrement_telescopes state weight rate decrement steps
  have nonnegative := stateNonnegative steps
  linarith

theorem no_eventually_uniform_persistent_decrement
    (state weight : Nat → ℝ) (rate : ℝ) (start : Nat)
    (stateNonnegative : ∀ step, 0 ≤ state step)
    (ratePositive : 0 < rate)
    (persistent : HasUnboundedTailMass weight)
    (decrement : ∀ step, start ≤ step → state (step + 1) ≤ state step - rate * weight step) : False := by
  let shiftedState : Nat → ℝ := fun step => state (start + step)
  let shiftedWeight : Nat → ℝ := fun step => weight (start + step)
  apply no_nonnegative_orbit_with_uniform_persistent_decrement
    shiftedState shiftedWeight rate
  · intro step
    exact stateNonnegative (start + step)
  · exact ratePositive
  · intro tailStart bound
    simpa [shiftedWeight, Nat.add_assoc] using persistent (start + tailStart) bound
  · intro step
    simpa [shiftedState, shiftedWeight, Nat.add_assoc] using decrement (start + step) (Nat.le_add_right start step)

theorem weighted_loss_telescopes (state weight : Nat → ℝ) (rate : ℝ)
    (lossBound : ∀ step, state step - state (step + 1) ≤ rate * weight step) :
    ∀ steps, state 0 - rate * ∑ index ∈ Finset.range steps, weight index ≤ state steps := by
  intro steps
  induction steps with
  | zero => simp
  | succ steps inductionHypothesis =>
      have stepBound := lossBound steps
      calc
        state 0 - rate * ∑ index ∈ Finset.range (steps + 1), weight index =
            (state 0 - rate * ∑ index ∈ Finset.range steps, weight index) -
              rate * weight steps := by
                rw [Finset.sum_range_succ]
                ring
        _ ≤ state steps - rate * weight steps := sub_le_sub_right inductionHypothesis _
        _ ≤ state (steps + 1) := by linarith

theorem summable_budget_preserves_positive_state
    (state weight : Nat → ℝ) (rate : ℝ)
    (lossBound : ∀ step, state step - state (step + 1) ≤ rate * weight step)
    (budgetSmall : ∀ steps, rate * ∑ index ∈ Finset.range steps, weight index < state 0) :
    ∀ steps, 0 < state steps := by
  intro steps
  have lowerBound := weighted_loss_telescopes state weight rate lossBound steps
  have positiveLower : 0 < state 0 - rate * ∑ index ∈ Finset.range steps, weight index := by
    linarith [budgetSmall steps]
  exact lt_of_lt_of_le positiveLower lowerBound

def HasUniformDecrementAwayFromZero (state weight : Nat → ℝ) : Prop :=
  ∀ floor, 0 < floor →
    ∃ rate, 0 < rate ∧
      ∀ step, floor ≤ state step → state (step + 1) ≤ state step - rate * weight step

theorem persistent_decrement_reaches_every_positive_threshold
    (state weight : Nat → ℝ)
    (stateNonnegative : ∀ step, 0 ≤ state step)
    (persistent : HasUnboundedTailMass weight)
    (decrementAway : HasUniformDecrementAwayFromZero state weight) :
    ∀ threshold, 0 < threshold → ∃ step, state step < threshold := by
  intro threshold thresholdPositive
  by_contra neverBelow
  have thresholdLowerBound : ∀ step, threshold ≤ state step := by
    intro step
    exact le_of_not_gt fun stateBelow => neverBelow ⟨step, stateBelow⟩
  obtain ⟨rate, ratePositive, decrement⟩ := decrementAway threshold thresholdPositive
  apply no_nonnegative_orbit_with_uniform_persistent_decrement
    state weight rate stateNonnegative ratePositive persistent
  intro step
  exact decrement step (thresholdLowerBound step)

theorem antitone_persistent_decrement_tendsto_zero
    (state weight : Nat → ℝ)
    (stateNonnegative : ∀ step, 0 ≤ state step)
    (stateAntitone : Antitone state)
    (persistent : HasUnboundedTailMass weight)
    (decrementAway : HasUniformDecrementAwayFromZero state weight) :
    Filter.Tendsto state Filter.atTop (nhds 0) := by
  apply tendsto_order.2
  constructor
  · intro lower lowerNegative
    filter_upwards [] with step
    exact lowerNegative.trans_le (stateNonnegative step)
  · intro upper upperPositive
    obtain ⟨witness, witnessSmall⟩ :=
      persistent_decrement_reaches_every_positive_threshold
        state weight stateNonnegative persistent decrementAway upper upperPositive
    filter_upwards [Filter.eventually_ge_atTop witness] with step witnessLe
    exact (stateAntitone witnessLe).trans_lt witnessSmall

end VPSP

#print axioms VPSP.weighted_decrement_telescopes
#print axioms VPSP.hasUnboundedTailMass_of_not_summable
#print axioms VPSP.no_nonnegative_orbit_with_uniform_persistent_decrement
#print axioms VPSP.no_eventually_uniform_persistent_decrement
#print axioms VPSP.weighted_loss_telescopes
#print axioms VPSP.summable_budget_preserves_positive_state
#print axioms VPSP.persistent_decrement_reaches_every_positive_threshold
#print axioms VPSP.antitone_persistent_decrement_tendsto_zero
