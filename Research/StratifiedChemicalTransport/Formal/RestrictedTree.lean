import Research.StratifiedChemicalTransport.Formal.FiniteTransport

namespace Research.StratifiedChemicalTransport

/-!
# Restricted finite-tree theorem

`parentExit` is the unique link-selected destination of each source vertex.  The
theorem below does not assume an optimal map in a structure field: it derives the
map representation from support on the single-valued link relation and the plan's
source marginal.
-/

variable {Vertex Exit : Type*}

def LinkSelected (parentExit : Vertex → Exit) (v : Vertex) (e : Exit) : Prop :=
  e = parentExit v

theorem link_selected_iff (parentExit : Vertex → Exit) (v : Vertex) (e : Exit) :
    LinkSelected parentExit v e ↔ e = parentExit v :=
  Iff.rfl

variable [Fintype Vertex] [Fintype Exit] [DecidableEq Exit]

theorem restricted_tree_plan_is_monge
    {μ : MassProfile Vertex}
    {ν : MassProfile Exit}
    (π : TransportPlan μ ν)
    (parentExit : Vertex → Exit)
    (supported : SupportedOn π (LinkSelected parentExit)) :
    InducedByMap π parentExit := by
  exact unique_link_forces_monge
    π parentExit (LinkSelected parentExit) (link_selected_iff parentExit) supported

theorem restricted_tree_plan_is_unique
    {μ : MassProfile Vertex}
    {ν : MassProfile Exit}
    (π₁ π₂ : TransportPlan μ ν)
    (parentExit : Vertex → Exit)
    (supported₁ : SupportedOn π₁ (LinkSelected parentExit))
    (supported₂ : SupportedOn π₂ (LinkSelected parentExit)) :
    π₁.mass = π₂.mass := by
  funext v e
  have h₁ := restricted_tree_plan_is_monge π₁ parentExit supported₁ v e
  have h₂ := restricted_tree_plan_is_monge π₂ parentExit supported₂ v e
  exact h₁.trans h₂.symm

end Research.StratifiedChemicalTransport
