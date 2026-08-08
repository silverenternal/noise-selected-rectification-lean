import Research.StratifiedChemicalTransport.Formal.FiniteBranching

/-!
# Cost-selected finite branch stability

This module separates two notions which are easy to conflate:

* preserving a hand-written support relation, which preserves branch number by
  definition; and
* preserving the optimizer selected by a transport cost.

The second question is solved completely on the smallest transportation
polytope containing both a Monge vertex and a genuinely splitting vertex.  A
strict objective gap makes the selected vertex, hence its branch number,
locally constant.  At the zero-gap wall, arbitrarily small cost perturbations
select vertices with different branch numbers.

The mass model is integral.  Consequently every positive support entry has the
visible unit margin `1`; this is an exact finite calibration, not a theorem
about diffuse transport plans.
-/

namespace Research.StratifiedChemicalTransport

variable {α β : Type*} [Fintype α] [Fintype β]

theorem minimalBranchNumber_eq_of_support_iff
    {μ : MassProfile α} {ν : MassProfile β}
    (π ρ : TransportPlan μ ν)
    (sameSupport : ∀ a b, π.mass a b ≠ 0 ↔ ρ.mass a b ≠ 0) :
    minimalBranchNumber π = minimalBranchNumber ρ := by
  unfold minimalBranchNumber
  apply Finset.sup_congr rfl
  intro a _
  unfold localBranchCount
  congr 1
  ext b
  simp only [positiveTargets, Finset.mem_filter, Finset.mem_univ, true_and]
  exact sameSupport a b

/-- Integral transport has a built-in unit support gap. -/
theorem unit_support_gap_of_integer_mass
    {μ : MassProfile α} {ν : MassProfile β}
    (π : TransportPlan μ ν) {a : α} {b : β}
    (positiveEdge : π.mass a b ≠ 0) :
    1 ≤ π.mass a b := by
  omega

inductive StabilitySource where
  | heavy
  | light
  deriving DecidableEq, Fintype

inductive StabilityTarget where
  | left
  | right
  deriving DecidableEq, Fintype

def stabilitySourceMass : MassProfile StabilitySource where
  mass
    | .heavy => 2
    | .light => 1

def stabilityTargetMass : MassProfile StabilityTarget where
  mass
    | .left => 1
    | .right => 2

theorem stability_source_positive :
    ∀ a, 0 < stabilitySourceMass.mass a := by
  intro a
  cases a <;> decide

theorem stability_target_positive :
    ∀ b, 0 < stabilityTargetMass.mass b := by
  intro b
  cases b <;> decide

/-- The Monge vertex: heavy goes right and light goes left. -/
def stabilityMongePlan : TransportPlan stabilitySourceMass stabilityTargetMass where
  mass
    | .heavy, .left => 0
    | .heavy, .right => 2
    | .light, .left => 1
    | .light, .right => 0
  source_marginal := by
    intro a
    cases a <;> decide
  target_marginal := by
    intro b
    cases b <;> decide

/-- The other vertex: the heavy source atom splits across both targets. -/
def stabilitySplitPlan : TransportPlan stabilitySourceMass stabilityTargetMass where
  mass
    | .heavy, .left => 1
    | .heavy, .right => 1
    | .light, .left => 0
    | .light, .right => 1
  source_marginal := by
    intro a
    cases a <;> decide
  target_marginal := by
    intro b
    cases b <;> decide

/-- The integral `2 × 2` transport polytope has exactly these two points. -/
theorem stability_plan_classification
    (π : TransportPlan stabilitySourceMass stabilityTargetMass) :
    π.mass = stabilityMongePlan.mass ∨ π.mass = stabilitySplitPlan.mass := by
  have hLeft := π.target_marginal StabilityTarget.left
  have hHeavy := π.source_marginal StabilitySource.heavy
  have hLight := π.source_marginal StabilitySource.light
  have hRight := π.target_marginal StabilityTarget.right
  have hSourceUniv : (Finset.univ : Finset StabilitySource) =
      {StabilitySource.heavy, StabilitySource.light} := by decide
  have hTargetUniv : (Finset.univ : Finset StabilityTarget) =
      {StabilityTarget.left, StabilityTarget.right} := by decide
  simp [hTargetUniv, hSourceUniv, stabilitySourceMass, stabilityTargetMass] at hLeft hHeavy hLight hRight
  by_cases hz : π.mass StabilitySource.heavy StabilityTarget.left = 0
  · left
    funext a b
    cases a <;> cases b <;> simp [stabilityMongePlan] <;> omega
  · right
    funext a b
    cases a <;> cases b <;> simp [stabilitySplitPlan] <;> omega

def realPlanCost
    {μ : MassProfile α} {ν : MassProfile β}
    (cost : α → β → ℝ) (π : TransportPlan μ ν) : ℝ :=
  ∑ a, ∑ b, (π.mass a b : ℝ) * cost a b

/-- Strict selection is uniqueness expressed directly as a positive objective gap. -/
def StrictlyCostSelected
    {μ : MassProfile α} {ν : MassProfile β}
    (cost : α → β → ℝ) (π : TransportPlan μ ν) : Prop :=
  ∀ ρ : TransportPlan μ ν, ρ.mass ≠ π.mass →
    realPlanCost cost π < realPlanCost cost ρ

/-- All edges cost one, except the heavy-left edge whose excess cost is `τ`. -/
def stabilityCost (τ : ℝ) : StabilitySource → StabilityTarget → ℝ
  | .heavy, .left => 1 + τ
  | _, _ => 1

theorem stabilityMongePlan_cost (τ : ℝ) :
    realPlanCost (stabilityCost τ) stabilityMongePlan = 3 := by
  have hSourceUniv : (Finset.univ : Finset StabilitySource) =
      {StabilitySource.heavy, StabilitySource.light} := by decide
  have hTargetUniv : (Finset.univ : Finset StabilityTarget) =
      {StabilityTarget.left, StabilityTarget.right} := by decide
  simp [realPlanCost, stabilityCost, stabilityMongePlan, hSourceUniv, hTargetUniv]
  norm_num

theorem stabilitySplitPlan_cost (τ : ℝ) :
    realPlanCost (stabilityCost τ) stabilitySplitPlan = 3 + τ := by
  have hSourceUniv : (Finset.univ : Finset StabilitySource) =
      {StabilitySource.heavy, StabilitySource.light} := by decide
  have hTargetUniv : (Finset.univ : Finset StabilityTarget) =
      {StabilityTarget.left, StabilityTarget.right} := by decide
  simp [realPlanCost, stabilityCost, stabilitySplitPlan, hSourceUniv, hTargetUniv]
  ring

/-- `τ` is exactly the objective gap between the split and Monge vertices. -/
theorem stability_exact_cost_gap (τ : ℝ) :
    realPlanCost (stabilityCost τ) stabilitySplitPlan -
      realPlanCost (stabilityCost τ) stabilityMongePlan = τ := by
  rw [stabilitySplitPlan_cost, stabilityMongePlan_cost]
  ring

theorem stabilityMongePlan_strictly_selected {τ : ℝ} (gap : 0 < τ) :
    StrictlyCostSelected (stabilityCost τ) stabilityMongePlan := by
  intro ρ hne
  rcases stability_plan_classification ρ with hMonge | hSplit
  · exact False.elim (hne hMonge)
  · rw [show realPlanCost (stabilityCost τ) ρ =
        realPlanCost (stabilityCost τ) stabilitySplitPlan by
          unfold realPlanCost
          rw [hSplit]]
    rw [stabilityMongePlan_cost, stabilitySplitPlan_cost]
    linarith

theorem stabilitySplitPlan_strictly_selected {τ : ℝ} (gap : τ < 0) :
    StrictlyCostSelected (stabilityCost τ) stabilitySplitPlan := by
  intro ρ hne
  rcases stability_plan_classification ρ with hMonge | hSplit
  · rw [show realPlanCost (stabilityCost τ) ρ =
        realPlanCost (stabilityCost τ) stabilityMongePlan by
          unfold realPlanCost
          rw [hMonge]]
    rw [stabilitySplitPlan_cost, stabilityMongePlan_cost]
    linarith
  · exact False.elim (hne hSplit)

theorem stabilityMongePlan_branch_number :
    minimalBranchNumber stabilityMongePlan = 1 := by
  decide

theorem stabilitySplitPlan_branch_number :
    minimalBranchNumber stabilitySplitPlan = 2 := by
  decide

/-- The displayed scalar is the exact entrywise `L∞` cost distance. -/
theorem stabilityCost_pointwise_distance_le (τ η : ℝ) (a : StabilitySource)
    (b : StabilityTarget) :
    |stabilityCost η a b - stabilityCost τ a b| ≤ |η - τ| := by
  cases a <;> cases b <;> simp [stabilityCost]

theorem stabilityCost_distance_attained (τ η : ℝ) :
    |stabilityCost η StabilitySource.heavy StabilityTarget.left -
      stabilityCost τ StabilitySource.heavy StabilityTarget.left| = |η - τ| := by
  simp [stabilityCost]

/-- A perturbation smaller than the positive objective gap cannot change the
selected Monge vertex or its branch number. -/
theorem monge_branch_stable_inside_cost_gap {τ η : ℝ}
    (_gap : 0 < τ) (perturbation : |η - τ| < τ) :
    StrictlyCostSelected (stabilityCost η) stabilityMongePlan ∧
      minimalBranchNumber stabilityMongePlan = 1 := by
  have hη : 0 < η := by
    have hbound := (abs_lt.mp perturbation).1
    linarith
  exact ⟨stabilityMongePlan_strictly_selected hη,
    stabilityMongePlan_branch_number⟩

/-- The negative-gap chamber likewise preserves the splitting vertex. -/
theorem split_branch_stable_inside_cost_gap {τ η : ℝ}
    (_gap : τ < 0) (perturbation : |η - τ| < -τ) :
    StrictlyCostSelected (stabilityCost η) stabilitySplitPlan ∧
      minimalBranchNumber stabilitySplitPlan = 2 := by
  have hη : η < 0 := by
    have hbound := (abs_lt.mp perturbation).2
    linarith
  exact ⟨stabilitySplitPlan_strictly_selected hη,
    stabilitySplitPlan_branch_number⟩

/-- At the zero-gap wall, every neighbourhood contains costs selecting branch
number one and costs selecting branch number two. -/
theorem arbitrarily_small_cost_change_switches_branch_number (ε : ℝ)
    (positive : 0 < ε) :
    ∃ τ₁ τ₂ : ℝ,
      (∀ a b, |stabilityCost τ₁ a b - stabilityCost τ₂ a b| < ε) ∧
      StrictlyCostSelected (stabilityCost τ₁) stabilityMongePlan ∧
      StrictlyCostSelected (stabilityCost τ₂) stabilitySplitPlan ∧
      minimalBranchNumber stabilityMongePlan = 1 ∧
      minimalBranchNumber stabilitySplitPlan = 2 := by
  refine ⟨ε / 4, -(ε / 4), ?_, ?_, ?_,
    stabilityMongePlan_branch_number, stabilitySplitPlan_branch_number⟩
  · intro a b
    have hhalf : |ε / 2| < ε := by
      rw [abs_of_pos (by linarith)]
      linarith
    cases a <;> cases b
    · simp only [stabilityCost]
      rw [show (1 + ε / 4) - (1 + -(ε / 4)) = ε / 2 by ring]
      exact hhalf
    · simp [stabilityCost, positive]
    · simp [stabilityCost, positive]
    · simp [stabilityCost, positive]
  · apply stabilityMongePlan_strictly_selected
    linarith
  · apply stabilitySplitPlan_strictly_selected
    linarith

end Research.StratifiedChemicalTransport
