import Research.StratifiedChemicalTransport.Formal.FiniteTransport

namespace Research.StratifiedChemicalTransport

abbrev GridPoint := Bool × Bool
abbrev LinePoint := Bool

def gridSource : MassProfile GridPoint where
  mass _ := 1

def lineTarget : MassProfile LinePoint where
  mass _ := 2

def collapseProjection : GridPoint → LinePoint := Prod.snd

theorem collapseProjection_balanced :
    ∀ b, pushforwardMass gridSource collapseProjection b = lineTarget.mass b := by
  intro b
  fin_cases b <;> decide

def dimensionCollapsePlan : TransportPlan gridSource lineTarget :=
  inducedPlan gridSource lineTarget collapseProjection collapseProjection_balanced

def collapseCost (a : GridPoint) (b : LinePoint) : ℕ :=
  if collapseProjection a = b then 0 else 1

theorem dimensionCollapsePlan_has_zero_cost :
    planCost collapseCost dimensionCollapsePlan = 0 := by
  decide

theorem finite_dimension_collapse_is_monge :
    InducedByMap dimensionCollapsePlan collapseProjection := by
  exact inducedPlan_is_induced
    gridSource lineTarget collapseProjection collapseProjection_balanced

theorem finite_dimension_collapse_is_optimal :
    IsOptimal collapseCost dimensionCollapsePlan := by
  exact zero_cost_plan_is_optimal
    collapseCost dimensionCollapsePlan dimensionCollapsePlan_has_zero_cost

end Research.StratifiedChemicalTransport
