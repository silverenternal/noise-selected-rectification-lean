import Mathlib
import Research.FlowOEExpertAggregation.MinimalPhaseMemory

/-!
# Finite-horizon predictive phase memory

This file quantifies the exact continuation quotient at a fixed finite horizon.
All predictive objects are genuine `PMF`s.  Total variation is computed from
their normalized finite masses; no unconstrained real-valued weights are used.

The packing and cover theorems are finite metric-entropy facts.  They provide a
falsifiable memory-capacity contract for Flow-oE, but are not claimed as a new
general rate-distortion theorem.
-/

namespace FiniteHorizonPredictiveEntropy

open MinimalPhaseMemory

noncomputable section

/-- An admissible input continuation of any length at most `horizon`. -/
abbrev BoundedContinuation (Input : Type*) (horizon : Nat) :=
  Σ n : Fin (horizon + 1), Fin n.1 → Input

def boundedInputs {Input : Type*} {horizon : Nat}
    (continuation : BoundedContinuation Input horizon) : List Input :=
  List.ofFn continuation.2

instance boundedContinuationNonempty (Input : Type*) (horizon : Nat) :
    Nonempty (BoundedContinuation Input horizon) :=
  ⟨⟨⟨0, Nat.zero_lt_succ horizon⟩, Fin.elim0⟩⟩

/-- Exact equality of all trajectory laws observable up to a fixed horizon. -/
def BoundedContinuationEquivalent {History Input Branch : Type*}
    (system : VertexSystem History Input Branch) (horizon : Nat)
    (left right : History) : Prop :=
  ∀ continuation : BoundedContinuation Input horizon,
    trajectoryLaw system left (boundedInputs continuation) =
      trajectoryLaw system right (boundedInputs continuation)

theorem continuationEquivalent_implies_bounded
    {History Input Branch : Type*} (system : VertexSystem History Input Branch)
    {left right : History} (equivalent : ContinuationEquivalent system left right)
    (horizon : Nat) : BoundedContinuationEquivalent system horizon left right := by
  intro continuation
  exact equivalent (boundedInputs continuation)

/-- The exact N0 quotient is the projective intersection of its finite-horizon
relations.  Thus the zero-distortion finite theory really recovers N0 when all
finite horizons are required. -/
theorem continuationEquivalent_iff_all_bounded
    {History Input Branch : Type*} (system : VertexSystem History Input Branch)
    (left right : History) :
    ContinuationEquivalent system left right ↔
      ∀ horizon, BoundedContinuationEquivalent system horizon left right := by
  constructor
  · intro equivalent horizon
    exact continuationEquivalent_implies_bounded system equivalent horizon
  · intro allHorizons continuation
    let bounded : BoundedContinuation Input continuation.length :=
      ⟨⟨continuation.length, Nat.lt_succ_self continuation.length⟩, continuation.get⟩
    have lawEquality := allHorizons continuation.length bounded
    simpa [boundedInputs, bounded, List.ofFn_get] using lawEquality

/-! ## Total variation and finite predictive pseudometric -/

/-- Total-variation distance on a finite outcome alphabet. -/
def tvDistance {Outcome : Type*} [Fintype Outcome]
    (left right : PMF Outcome) : ℝ :=
  (1 / 2 : ℝ) * ∑ outcome,
    |(left outcome).toReal - (right outcome).toReal|

theorem tvDistance_nonneg {Outcome : Type*} [Fintype Outcome]
    (left right : PMF Outcome) : 0 ≤ tvDistance left right := by
  unfold tvDistance
  positivity

theorem tvDistance_refl {Outcome : Type*} [Fintype Outcome] (law : PMF Outcome) :
    tvDistance law law = 0 := by
  simp [tvDistance]

theorem tvDistance_symm {Outcome : Type*} [Fintype Outcome] (left right : PMF Outcome) :
    tvDistance left right = tvDistance right left := by
  unfold tvDistance
  congr 1
  apply Finset.sum_congr rfl
  intro outcome _
  rw [abs_sub_comm]

theorem tvDistance_triangle {Outcome : Type*} [Fintype Outcome]
    (first second third : PMF Outcome) :
    tvDistance first third ≤ tvDistance first second + tvDistance second third := by
  unfold tvDistance
  rw [← mul_add]
  gcongr
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro outcome _
  exact abs_sub_le _ _ _

theorem tvDistance_eq_zero_iff {Outcome : Type*} [Fintype Outcome]
    (left right : PMF Outcome) : tvDistance left right = 0 ↔ left = right := by
  constructor
  · intro zeroDistance
    have zeroSum :
        (∑ outcome, |(left outcome).toReal - (right outcome).toReal|) = 0 := by
      unfold tvDistance at zeroDistance
      nlinarith
    apply PMF.ext
    intro outcome
    have zeroTerm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => abs_nonneg _)).1 zeroSum outcome (Finset.mem_univ outcome)
    have realMassesEqual : (left outcome).toReal = (right outcome).toReal := by
      exact sub_eq_zero.mp (abs_eq_zero.mp zeroTerm)
    exact (ENNReal.toReal_eq_toReal_iff'
      (left.apply_ne_top outcome) (right.apply_ne_top outcome)).1 realMassesEqual
  · rintro rfl
    exact tvDistance_refl left

/-- A finite family of future laws.  In a fixed-horizon vertex model, `Query`
is a bounded continuation and `Outcome` is a finite branch-labelled trace
alphabet. -/
structure FinitePredictiveModel (History Query Outcome : Type*) where
  law : History → Query → PMF Outcome

/-- A common finite codomain for every continuation up to `horizon`; shorter
trajectories are padded with `none`. -/
abbrev FixedHorizonTrace (Branch : Type*) (horizon : Nat) :=
  Fin horizon → Option Branch

def padTrace {Branch : Type*} (horizon : Nat) (trace : List Branch) :
    FixedHorizonTrace Branch horizon :=
  fun index => GetElem?.getElem? trace index.1

/-- Canonical fixed-horizon predictive model induced by an explicit vertex
system.  Every query and every law uses the same finite PMF codomain. -/
def vertexFiniteHorizonModel {History Input Branch : Type*} [Fintype Branch]
    (system : VertexSystem History Input Branch) (horizon : Nat) :
    FinitePredictiveModel History (BoundedContinuation Input horizon)
      (FixedHorizonTrace Branch horizon) where
  law history continuation :=
    (trajectoryLaw system history (boundedInputs continuation)).map (padTrace horizon)

/-- Maximum total variation over all admissible queries at the fixed horizon. -/
def predictiveDistance {History Query Outcome : Type*}
    [Fintype Query] [Nonempty Query] [Fintype Outcome]
    (model : FinitePredictiveModel History Query Outcome) (left right : History) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun query =>
    tvDistance (model.law left query) (model.law right query)

theorem predictiveDistance_nonneg {History Query Outcome : Type*}
    [Fintype Query] [Nonempty Query] [Fintype Outcome]
    (model : FinitePredictiveModel History Query Outcome) (left right : History) :
    0 ≤ predictiveDistance model left right := by
  let query : Query := Classical.choice (inferInstance : Nonempty Query)
  apply le_trans (tvDistance_nonneg (model.law left query) (model.law right query))
  exact Finset.le_sup'
    (fun candidate : Query => tvDistance (model.law left candidate) (model.law right candidate))
    (Finset.mem_univ query)

theorem predictiveDistance_refl {History Query Outcome : Type*}
    [Fintype Query] [Nonempty Query] [Fintype Outcome]
    (model : FinitePredictiveModel History Query Outcome) (history : History) :
    predictiveDistance model history history = 0 := by
  apply le_antisymm
  · apply Finset.sup'_le Finset.univ_nonempty
    intro query _
    simp [tvDistance_refl]
  · exact predictiveDistance_nonneg model history history

theorem predictiveDistance_symm {History Query Outcome : Type*}
    [Fintype Query] [Nonempty Query] [Fintype Outcome]
    (model : FinitePredictiveModel History Query Outcome) (left right : History) :
    predictiveDistance model left right = predictiveDistance model right left := by
  unfold predictiveDistance
  apply congrArg (Finset.univ.sup' Finset.univ_nonempty)
  funext query
  exact tvDistance_symm _ _

theorem predictiveDistance_triangle {History Query Outcome : Type*}
    [Fintype Query] [Nonempty Query] [Fintype Outcome]
    (model : FinitePredictiveModel History Query Outcome) (first second third : History) :
    predictiveDistance model first third ≤
      predictiveDistance model first second + predictiveDistance model second third := by
  apply Finset.sup'_le Finset.univ_nonempty
  intro query _
  calc
    tvDistance (model.law first query) (model.law third query) ≤
        tvDistance (model.law first query) (model.law second query) +
          tvDistance (model.law second query) (model.law third query) :=
      tvDistance_triangle _ _ _
    _ ≤ predictiveDistance model first second + predictiveDistance model second third := by
      gcongr
      · exact Finset.le_sup'
          (fun candidate : Query =>
            tvDistance (model.law first candidate) (model.law second candidate))
          (Finset.mem_univ query)
      · exact Finset.le_sup'
          (fun candidate : Query =>
            tvDistance (model.law second candidate) (model.law third candidate))
          (Finset.mem_univ query)

def HorizonEquivalent {History Query Outcome : Type*}
    (model : FinitePredictiveModel History Query Outcome) (left right : History) : Prop :=
  ∀ query, model.law left query = model.law right query

theorem predictiveDistance_eq_zero_iff {History Query Outcome : Type*}
    [Fintype Query] [Nonempty Query] [Fintype Outcome]
    (model : FinitePredictiveModel History Query Outcome) (left right : History) :
    predictiveDistance model left right = 0 ↔ HorizonEquivalent model left right := by
  constructor
  · intro zeroDistance query
    have queryBound : tvDistance (model.law left query) (model.law right query) ≤ 0 := by
      calc
        tvDistance (model.law left query) (model.law right query) ≤
            predictiveDistance model left right := Finset.le_sup'
              (fun candidate : Query =>
                tvDistance (model.law left candidate) (model.law right candidate))
              (Finset.mem_univ query)
        _ = 0 := zeroDistance
    exact (tvDistance_eq_zero_iff _ _).1
      (le_antisymm queryBound (tvDistance_nonneg _ _))
  · intro equivalent
    apply le_antisymm
    · apply Finset.sup'_le Finset.univ_nonempty
      intro query _
      rw [equivalent query, tvDistance_refl]
    · exact predictiveDistance_nonneg model left right

/-! ## Sharp packing lower bound and cover upper bound -/

def EpsilonSufficient {History Query Outcome Memory : Type*}
    [Fintype Query] [Nonempty Query] [Fintype Outcome]
    (model : FinitePredictiveModel History Query Outcome) (epsilon : ℝ)
    (encode : History → Memory) : Prop :=
  ∀ ⦃left right⦄, encode left = encode right →
    predictiveDistance model left right ≤ epsilon

def EpsilonSeparated {History Query Outcome : Type*}
    [Fintype Query] [Nonempty Query] [Fintype Outcome]
    (model : FinitePredictiveModel History Query Outcome) (epsilon : ℝ)
    (packing : Set History) : Prop :=
  packing.Pairwise fun left right => epsilon < predictiveDistance model left right

/-- Every `> epsilon` packing injects into every epsilon-sufficient memory. -/
theorem separated_packing_injects_into_sufficient_memory
    {History Query Outcome Memory : Type*}
    [Fintype Query] [Nonempty Query] [Fintype Outcome]
    (model : FinitePredictiveModel History Query Outcome) (epsilon : ℝ)
    (encode : History → Memory) (sufficient : EpsilonSufficient model epsilon encode)
    (packing : Set History) (separated : EpsilonSeparated model epsilon packing) :
    Function.Injective (fun history : packing => encode history.1) := by
  intro left right sameCode
  apply Subtype.ext
  by_contra historiesDiffer
  have far := separated left.2 right.2 historiesDiffer
  have close := sufficient sameCode
  linarith

def CellDiameterAtMost {History Query Outcome Cell : Type*}
    [Fintype Query] [Nonempty Query] [Fintype Outcome]
    (model : FinitePredictiveModel History Query Outcome) (epsilon : ℝ)
    (cell : History → Cell) : Prop :=
  ∀ ⦃left right⦄, cell left = cell right →
    predictiveDistance model left right ≤ epsilon

/-- A partition whose cells have predictive diameter at most epsilon is a
valid epsilon-sufficient memory encoding. -/
theorem diameter_partition_is_epsilon_sufficient
    {History Query Outcome Cell : Type*}
    [Fintype Query] [Nonempty Query] [Fintype Outcome]
    (model : FinitePredictiveModel History Query Outcome) (epsilon : ℝ)
    (cell : History → Cell) (diameter : CellDiameterAtMost model epsilon cell) :
    EpsilonSufficient model epsilon cell := diameter

theorem zero_sufficient_iff_exact
    {History Query Outcome Memory : Type*}
    [Fintype Query] [Nonempty Query] [Fintype Outcome]
    (model : FinitePredictiveModel History Query Outcome) (encode : History → Memory) :
    EpsilonSufficient model 0 encode ↔
      ∀ ⦃left right⦄, encode left = encode right → HorizonEquivalent model left right := by
  constructor
  · intro sufficient left right sameCode
    exact (predictiveDistance_eq_zero_iff model left right).1
      (le_antisymm (sufficient sameCode) (predictiveDistance_nonneg model left right))
  · intro exactEncoding left right sameCode
    rw [(predictiveDistance_eq_zero_iff model left right).2 (exactEncoding sameCode)]

/-! ## Counterexample: equal one-step laws, unequal two-step laws -/

inductive DelayedPhase
  | eastPending
  | northPending
  | eastLocked
  | northLocked
  deriving DecidableEq, Fintype, Repr

def delayedKernel : DelayedPhase → Unit → PMF Bool
  | .eastPending, _ => PMF.pure false
  | .northPending, _ => PMF.pure false
  | .eastLocked, _ => PMF.pure true
  | .northLocked, _ => PMF.pure false

def delayedUpdate : DelayedPhase → Unit → Bool → DelayedPhase
  | .eastPending, _, _ => .eastLocked
  | .northPending, _, _ => .northLocked
  | .eastLocked, _, _ => .eastLocked
  | .northLocked, _, _ => .northLocked

def delayedSystem : VertexSystem DelayedPhase Unit Bool where
  kernel := delayedKernel
  update := delayedUpdate

theorem delayed_phases_have_same_one_step_law :
    trajectoryLaw delayedSystem .eastPending [()] =
      trajectoryLaw delayedSystem .northPending [()] := by
  simp [trajectoryLaw, delayedSystem, delayedKernel, PMF.pure_map]

theorem delayed_phases_have_different_two_step_laws :
    trajectoryLaw delayedSystem .eastPending [(), ()] ≠
      trajectoryLaw delayedSystem .northPending [(), ()] := by
  intro lawEquality
  have atomEquality := congrArg (fun law : PMF (List Bool) => law [false, true]) lawEquality
  simp [trajectoryLaw, delayedSystem, delayedKernel, delayedUpdate, PMF.pure_map] at atomEquality

theorem one_step_cannot_certify_two_step_sufficiency :
    BoundedContinuationEquivalent delayedSystem 1 .eastPending .northPending ∧
      ¬ BoundedContinuationEquivalent delayedSystem 2 .eastPending .northPending := by
  constructor
  · intro continuation
    rcases continuation with ⟨length, inputs⟩
    fin_cases length
    · simp [boundedInputs, trajectoryLaw]
    · have inputsEq : inputs = fun _ => () := by funext i; exact Subsingleton.elim _ _
      subst inputs
      simpa [boundedInputs] using delayed_phases_have_same_one_step_law
  · intro equivalent
    let twoSteps : BoundedContinuation Unit 2 :=
      ⟨⟨2, by omega⟩, fun _ => ()⟩
    have := equivalent twoSteps
    have inputsEq : boundedInputs twoSteps = [(), ()] := by
      decide
    rw [inputsEq] at this
    exact delayed_phases_have_different_two_step_laws this

/-! ## Perturbed non-Dirac cross: an exact merge threshold -/

def boolLaw (trueMass : NNReal) (bounded : trueMass ≤ 1) : PMF Bool :=
  PMF.ofFintype
    (fun branch : Bool =>
      if branch then (trueMass : ENNReal) else ((1 - trueMass : NNReal) : ENNReal)) (by
      simp [ENNReal.coe_sub, bounded])

def quarter : NNReal := ⟨1 / 4, by norm_num⟩
def threeQuarters : NNReal := ⟨3 / 4, by norm_num⟩

theorem quarter_le_one : quarter ≤ 1 := by
  change (1 / 4 : ℝ) ≤ 1
  norm_num

theorem threeQuarters_le_one : threeQuarters ≤ 1 := by
  change (3 / 4 : ℝ) ≤ 1
  norm_num

theorem quarter_pos : 0 < quarter := by
  change (0 : ℝ) < 1 / 4
  norm_num

theorem threeQuarters_pos : 0 < threeQuarters := by
  change (0 : ℝ) < 3 / 4
  norm_num

theorem quarter_lt_one : quarter < 1 := by
  change (1 / 4 : ℝ) < 1
  norm_num

theorem threeQuarters_lt_one : threeQuarters < 1 := by
  change (3 / 4 : ℝ) < 1
  norm_num

theorem ennreal_quarter_lt_one : (quarter : ENNReal) < 1 := by
  exact_mod_cast quarter_lt_one

theorem ennreal_threeQuarters_lt_one : (threeQuarters : ENNReal) < 1 := by
  exact_mod_cast threeQuarters_lt_one

theorem ennreal_one_sub_quarter_ne_zero : (1 - (quarter : ENNReal)) ≠ 0 :=
  ne_of_gt (tsub_pos_iff_lt.mpr ennreal_quarter_lt_one)

theorem ennreal_one_sub_threeQuarters_ne_zero :
    (1 - (threeQuarters : ENNReal)) ≠ 0 :=
  ne_of_gt (tsub_pos_iff_lt.mpr ennreal_threeQuarters_lt_one)

def noisyEastLaw : PMF Bool := boolLaw threeQuarters threeQuarters_le_one
def noisyNorthLaw : PMF Bool := boolLaw quarter quarter_le_one

theorem noisy_cross_laws_are_non_dirac :
  noisyEastLaw true ≠ 0 ∧ noisyEastLaw false ≠ 0 ∧
      noisyNorthLaw true ≠ 0 ∧ noisyNorthLaw false ≠ 0 := by
  simp [noisyEastLaw, noisyNorthLaw, boolLaw, PMF.ofFintype_apply,
    quarter_pos.ne', threeQuarters_pos.ne', ennreal_one_sub_quarter_ne_zero,
    ennreal_one_sub_threeQuarters_ne_zero]

def noisyCrossModel : FinitePredictiveModel Bool Unit Bool where
  law phase _query := if phase then noisyEastLaw else noisyNorthLaw

theorem noisyEast_true_toReal : (noisyEastLaw true).toReal = 3 / 4 := by
  norm_num [noisyEastLaw, boolLaw, PMF.ofFintype_apply, threeQuarters]
  change (3 / 4 : ℝ) = 3 / 4
  rfl

theorem noisyEast_false_toReal : (noisyEastLaw false).toReal = 1 / 4 := by
  norm_num [noisyEastLaw, boolLaw, PMF.ofFintype_apply, threeQuarters, NNReal.sub_def]
  change max (1 - (3 / 4 : ℝ)) 0 = 1 / 4
  norm_num

theorem noisyNorth_true_toReal : (noisyNorthLaw true).toReal = 1 / 4 := by
  norm_num [noisyNorthLaw, boolLaw, PMF.ofFintype_apply, quarter]
  change (1 / 4 : ℝ) = 1 / 4
  rfl

theorem noisyNorth_false_toReal : (noisyNorthLaw false).toReal = 3 / 4 := by
  norm_num [noisyNorthLaw, boolLaw, PMF.ofFintype_apply, quarter, NNReal.sub_def]
  change max (1 - (1 / 4 : ℝ)) 0 = 3 / 4
  norm_num

theorem noisy_cross_tv_distance : tvDistance noisyEastLaw noisyNorthLaw = 1 / 2 := by
  norm_num [tvDistance, noisyEast_true_toReal, noisyEast_false_toReal,
    noisyNorth_true_toReal, noisyNorth_false_toReal]

theorem noisy_cross_predictive_distance :
    predictiveDistance noisyCrossModel true false = 1 / 2 := by
  simp [predictiveDistance, noisyCrossModel, noisy_cross_tv_distance]

/-- At the sharp inclusive threshold `epsilon = 1/2`, the two non-Dirac phase
histories merge into one memory state. -/
theorem noisy_cross_merges_at_half :
    EpsilonSufficient noisyCrossModel (1 / 2) (fun _phase => Unit.unit) := by
  intro left right _sameCode
  cases left <;> cases right
  · simp [predictiveDistance_refl]
  · have symmetric := predictiveDistance_symm noisyCrossModel true false
    rw [← symmetric]
    exact le_of_eq noisy_cross_predictive_distance
  · simpa using le_of_eq noisy_cross_predictive_distance
  · simp [predictiveDistance_refl]

theorem noisy_cross_cannot_merge_below_half
    {epsilon : ℝ} (below : epsilon < 1 / 2) :
    ¬ EpsilonSufficient noisyCrossModel epsilon (fun _phase => Unit.unit) := by
  intro sufficient
  have close := sufficient (left := true) (right := false) rfl
  rw [noisy_cross_predictive_distance] at close
  linarith

end

end FiniteHorizonPredictiveEntropy

#print axioms FiniteHorizonPredictiveEntropy.continuationEquivalent_iff_all_bounded
#print axioms FiniteHorizonPredictiveEntropy.tvDistance_eq_zero_iff
#print axioms FiniteHorizonPredictiveEntropy.predictiveDistance_triangle
#print axioms FiniteHorizonPredictiveEntropy.separated_packing_injects_into_sufficient_memory
#print axioms FiniteHorizonPredictiveEntropy.diameter_partition_is_epsilon_sufficient
#print axioms FiniteHorizonPredictiveEntropy.zero_sufficient_iff_exact
#print axioms FiniteHorizonPredictiveEntropy.one_step_cannot_certify_two_step_sufficiency
#print axioms FiniteHorizonPredictiveEntropy.noisy_cross_merges_at_half
#print axioms FiniteHorizonPredictiveEntropy.noisy_cross_cannot_merge_below_half
