import Std

/-!
# Finite obstructions for vanishing-perturbation selection

This module is the first formal node in the VPSP blueprint.  It deliberately
does not encode a Gaussian measure or a Wasserstein topology: the current Lean
project has no probability/measure-theory dependency.  Instead it proves the
finite symmetry obstruction that any later analytic theorem must subsume.

No statement below asserts convergence of smoothed rectification to optimal
transport.
-/

namespace VPSP

def IsFixedPoint {State : Type} (operator : State → State) (state : State) : Prop :=
  operator state = state

def iterate {State : Type} (operator : State → State) : Nat → State → State
  | 0, state => state
  | step + 1, state => operator (iterate operator step state)

def EventuallyAt {State : Type} (operator : State → State) (initial selected : State) : Prop :=
  ∃ step, ∀ later, step ≤ later → iterate operator later initial = selected

def SelectsIndependently {State : Type} (operator : State → State) (selected : State) : Prop :=
  ∀ initial, EventuallyAt operator initial selected

def IsStrictSelector {State Value : Type} [LT Value]
    (operator : State → State) (energy : State → Value) (selected : State) : Prop :=
  IsFixedPoint operator selected ∧
    ∀ state, IsFixedPoint operator state → state ≠ selected → energy selected < energy state

structure PerturbationFamily (Scale State : Type) where
  zero : Scale
  act : Scale → State → State

def ReducesAtZero {Scale State : Type} (family : PerturbationFamily Scale State) : Prop :=
  family.act family.zero = id

def PreservesInvariant {Scale State : Type} (family : PerturbationFamily Scale State)
    (invariant : State → Prop) : Prop :=
  ∀ scale state, invariant state → invariant (family.act scale state)

inductive AxisPoint where
  | east
  | north
  | west
  | south
  deriving DecidableEq, Repr

def quarterTurn : AxisPoint → AxisPoint
  | .east => .north
  | .north => .west
  | .west => .south
  | .south => .east

def inverseQuarterTurn : AxisPoint → AxisPoint
  | .east => .south
  | .north => .east
  | .west => .north
  | .south => .west

theorem inverseQuarterTurn_leftInverse : Function.LeftInverse inverseQuarterTurn quarterTurn := by
  intro point
  cases point <;> rfl

theorem inverseQuarterTurn_rightInverse : Function.RightInverse inverseQuarterTurn quarterTurn := by
  intro point
  cases point <;> rfl

def IsBijective {Source Target : Type} (map : Source → Target) : Prop :=
  Function.Injective map ∧ Function.Surjective map

theorem quarterTurn_bijective : IsBijective quarterTurn :=
  ⟨inverseQuarterTurn_leftInverse.injective, inverseQuarterTurn_rightInverse.surjective⟩

def PreservesFiniteUniformMarginal {State : Type} (transport : State → State) : Prop :=
  IsBijective transport

theorem quarterTurn_preserves_finite_uniform_marginal :
    PreservesFiniteUniformMarginal quarterTurn :=
  quarterTurn_bijective

def mismatchCost {State : Type} [DecidableEq State] (source target : State) : Nat :=
  if source = target then 0 else 1

def axisPoints : List AxisPoint := [.east, .north, .west, .south]

def finiteTransportCost (transport : AxisPoint → AxisPoint) : Nat :=
  (axisPoints.map fun point => mismatchCost point (transport point)).sum

theorem identity_transport_cost_zero : finiteTransportCost id = 0 := by
  decide

theorem quarter_turn_transport_cost_positive : finiteTransportCost quarterTurn = 4 := by
  decide

theorem quarter_turn_is_nonoptimal_marginal_preserving_transport :
    PreservesFiniteUniformMarginal quarterTurn ∧
      finiteTransportCost id < finiteTransportCost quarterTurn := by
  constructor
  · exact quarterTurn_bijective
  · decide

theorem fixed_point_iterate {State : Type} (operator : State → State) (state : State)
    (fixed : IsFixedPoint operator state) : ∀ step, iterate operator step state = state := by
  intro step
  induction step with
  | zero => rfl
  | succ step inductionHypothesis =>
      rw [iterate, inductionHypothesis]
      exact fixed

theorem two_fixed_points_forbid_initial_independent_selection {State : Type}
    (operator : State → State) (left right : State)
    (leftFixed : IsFixedPoint operator left) (rightFixed : IsFixedPoint operator right)
    (distinct : left ≠ right) :
    ¬ ∃ selected, EventuallyAt operator left selected ∧ EventuallyAt operator right selected := by
  rintro ⟨selected, ⟨leftStep, leftTail⟩, ⟨rightStep, rightTail⟩⟩
  let commonStep := max leftStep rightStep
  have leftAtCommon : iterate operator commonStep left = selected :=
    leftTail commonStep (Nat.le_max_left _ _)
  have rightAtCommon : iterate operator commonStep right = selected :=
    rightTail commonStep (Nat.le_max_right _ _)
  have leftStill : iterate operator commonStep left = left :=
    fixed_point_iterate operator left leftFixed commonStep
  have rightStill : iterate operator commonStep right = right :=
    fixed_point_iterate operator right rightFixed commonStep
  apply distinct
  calc
    left = iterate operator commonStep left := leftStill.symm
    _ = selected := leftAtCommon
    _ = iterate operator commonStep right := rightAtCommon.symm
    _ = right := rightStill

theorem zero_perturbation_cannot_break_multiple_fixed_points {State : Type}
    (operator : State → State) (left right : State)
    (leftFixed : IsFixedPoint operator left) (rightFixed : IsFixedPoint operator right)
    (distinct : left ≠ right) :
    ¬ ∃ selected, SelectsIndependently operator selected := by
  rintro ⟨selected, selects⟩
  exact two_fixed_points_forbid_initial_independent_selection
    operator left right leftFixed rightFixed distinct ⟨selected, selects left, selects right⟩

end VPSP

#print axioms VPSP.quarter_turn_is_nonoptimal_marginal_preserving_transport
#print axioms VPSP.two_fixed_points_forbid_initial_independent_selection
#print axioms VPSP.zero_perturbation_cannot_break_multiple_fixed_points
