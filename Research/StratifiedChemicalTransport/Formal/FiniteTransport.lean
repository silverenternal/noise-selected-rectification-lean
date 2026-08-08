import Mathlib

namespace Research.StratifiedChemicalTransport

/-!
# Finite transport primitives

This file models integer mass units on finite types.  It is deliberately smaller
than measure-theoretic optimal transport: its purpose is to certify the atomic
splitting obstruction and the exact hypotheses of the restricted finite theorem.
-/

structure MassProfile (α : Type*) [Fintype α] where
  mass : α → ℕ

namespace MassProfile

variable {α : Type*} [Fintype α]

def total (μ : MassProfile α) : ℕ := ∑ a, μ.mass a

end MassProfile

variable {α β : Type*} [Fintype α] [Fintype β]

structure TransportPlan (μ : MassProfile α) (ν : MassProfile β) where
  mass : α → β → ℕ
  source_marginal : ∀ a, ∑ b, mass a b = μ.mass a
  target_marginal : ∀ b, ∑ a, mass a b = ν.mass b

def planCost
    {μ : MassProfile α}
    {ν : MassProfile β}
    (cost : α → β → ℕ)
    (π : TransportPlan μ ν) : ℕ :=
  ∑ a, ∑ b, π.mass a b * cost a b

def IsOptimal
    {μ : MassProfile α}
    {ν : MassProfile β}
    (cost : α → β → ℕ)
    (π : TransportPlan μ ν) : Prop :=
  ∀ ρ : TransportPlan μ ν, planCost cost π ≤ planCost cost ρ

theorem mass_unique_is_optimal
    {μ : MassProfile α}
    {ν : MassProfile β}
    (cost : α → β → ℕ)
    (π : TransportPlan μ ν)
    (mass_unique : ∀ ρ : TransportPlan μ ν, ρ.mass = π.mass) :
    IsOptimal cost π := by
  intro ρ
  have hmass := mass_unique ρ
  unfold planCost
  rw [hmass]

theorem zero_cost_plan_is_optimal
    {μ : MassProfile α}
    {ν : MassProfile β}
    (cost : α → β → ℕ)
    (π : TransportPlan μ ν)
    (zero_cost : planCost cost π = 0) :
    IsOptimal cost π := by
  intro ρ
  rw [zero_cost]
  exact Nat.zero_le _

def inducedMass [DecidableEq β] (μ : MassProfile α) (f : α → β) (a : α) (b : β) : ℕ :=
  if f a = b then μ.mass a else 0

def pushforwardMass [DecidableEq β] (μ : MassProfile α) (f : α → β) (b : β) : ℕ :=
  ∑ a, inducedMass μ f a b

def inducedPlan [DecidableEq β]
    (μ : MassProfile α)
    (ν : MassProfile β)
    (f : α → β)
    (balanced : ∀ b, pushforwardMass μ f b = ν.mass b) : TransportPlan μ ν where
  mass := inducedMass μ f
  source_marginal := by
    intro a
    simp [inducedMass]
  target_marginal := balanced

def InducedByMap [DecidableEq β]
    {μ : MassProfile α}
    {ν : MassProfile β}
    (π : TransportPlan μ ν)
    (f : α → β) : Prop :=
  ∀ a b, π.mass a b = inducedMass μ f a b

theorem inducedPlan_is_induced [DecidableEq β]
    (μ : MassProfile α)
    (ν : MassProfile β)
    (f : α → β)
    (balanced : ∀ b, pushforwardMass μ f b = ν.mass b) :
    InducedByMap (inducedPlan μ ν f balanced) f := by
  intro a b
  rfl

/-!
The finite link condition below is intentionally stronger than unique pairwise
geodesics.  It says that every source state has exactly one admissible target
exit, and a supported plan cannot put mass outside that exit.
-/

def SupportedOn
    {μ : MassProfile α}
    {ν : MassProfile β}
    (π : TransportPlan μ ν)
    (allowed : α → β → Prop) : Prop :=
  ∀ a b, ¬ allowed a b → π.mass a b = 0

theorem unique_link_forces_monge [DecidableEq β]
    {μ : MassProfile α}
    {ν : MassProfile β}
    (π : TransportPlan μ ν)
    (f : α → β)
    (allowed : α → β → Prop)
    (unique_link : ∀ a b, allowed a b ↔ b = f a)
    (supported : SupportedOn π allowed) :
    InducedByMap π f := by
  intro a b
  by_cases hfb : f a = b
  · simp [inducedMass, hfb]
    rw [← π.source_marginal a]
    symm
    apply Finset.sum_eq_single b
    · intro b' _ hb'
      apply supported a b'
      rw [unique_link]
      intro hb'f
      apply hb'
      calc
        b' = f a := hb'f
        _ = b := hfb
    · intro hb
      exact False.elim (hb (Finset.mem_univ b))
  · simp [inducedMass, hfb]
    apply supported a b
    rw [unique_link]
    exact Ne.symm hfb

theorem balanced_assignment_has_monge_plan [DecidableEq β]
    (μ : MassProfile α)
    (ν : MassProfile β)
    (f : α → β)
    (balanced : ∀ b, pushforwardMass μ f b = ν.mass b) :
    ∃ π : TransportPlan μ ν, InducedByMap π f :=
  ⟨inducedPlan μ ν f balanced, inducedPlan_is_induced μ ν f balanced⟩

end Research.StratifiedChemicalTransport
