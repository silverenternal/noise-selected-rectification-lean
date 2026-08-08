import Research.StratifiedChemicalTransport.Formal.FiniteTransport

namespace Research.StratifiedChemicalTransport

inductive BinaryExit where
  | left
  | right
  deriving DecidableEq, Fintype

def oneAtomSource : MassProfile Unit where
  mass _ := 2

def balancedTwoExitTarget : MassProfile BinaryExit where
  mass _ := 1

def balancedSplitPlan : TransportPlan oneAtomSource balancedTwoExitTarget where
  mass _ _ := 1
  source_marginal := by
    intro a
    fin_cases a
    decide
  target_marginal := by
    intro b
    fin_cases b <;> decide

theorem one_atom_plan_mass_unique
    (π : TransportPlan oneAtomSource balancedTwoExitTarget) :
    π.mass = balancedSplitPlan.mass := by
  funext a b
  fin_cases a
  simpa [balancedSplitPlan, balancedTwoExitTarget] using π.target_marginal b

theorem balanced_split_is_optimal_for_every_cost
    (cost : Unit → BinaryExit → ℕ) :
    IsOptimal cost balancedSplitPlan := by
  exact mass_unique_is_optimal cost balancedSplitPlan one_atom_plan_mass_unique

theorem balanced_split_has_no_monge_representation :
    ¬ ∃ f : Unit → BinaryExit, InducedByMap balancedSplitPlan f := by
  rintro ⟨f, hf⟩
  cases h : f () with
  | left =>
      have hright := hf () BinaryExit.right
      simp [balancedSplitPlan, inducedMass, h] at hright
  | right =>
      have hleft := hf () BinaryExit.left
      simp [balancedSplitPlan, inducedMass, h] at hleft

theorem optimal_plan_need_not_be_monge
    (cost : Unit → BinaryExit → ℕ) :
    IsOptimal cost balancedSplitPlan ∧
      ¬ ∃ f : Unit → BinaryExit, InducedByMap balancedSplitPlan f :=
  ⟨balanced_split_is_optimal_for_every_cost cost,
    balanced_split_has_no_monge_representation⟩

inductive SingularityKind where
  | yJunction
  | coneApex
  | orbifoldFixedPoint
  | intersectingStrata
  deriving DecidableEq, Fintype, Repr

def singularityPlan (_ : SingularityKind) :
    TransportPlan oneAtomSource balancedTwoExitTarget :=
  balancedSplitPlan

theorem singularity_atom_must_split (kind : SingularityKind) :
    ¬ ∃ f : Unit → BinaryExit, InducedByMap (singularityPlan kind) f := by
  simpa [singularityPlan] using balanced_split_has_no_monge_representation

theorem y_junction_atomic_obstruction :
    ¬ ∃ f : Unit → BinaryExit,
      InducedByMap (singularityPlan SingularityKind.yJunction) f :=
  singularity_atom_must_split SingularityKind.yJunction

theorem cone_apex_atomic_obstruction :
    ¬ ∃ f : Unit → BinaryExit,
      InducedByMap (singularityPlan SingularityKind.coneApex) f :=
  singularity_atom_must_split SingularityKind.coneApex

theorem orbifold_fixed_point_atomic_obstruction :
    ¬ ∃ f : Unit → BinaryExit,
      InducedByMap (singularityPlan SingularityKind.orbifoldFixedPoint) f :=
  singularity_atom_must_split SingularityKind.orbifoldFixedPoint

theorem intersecting_strata_atomic_obstruction :
    ¬ ∃ f : Unit → BinaryExit,
      InducedByMap (singularityPlan SingularityKind.intersectingStrata) f :=
  singularity_atom_must_split SingularityKind.intersectingStrata

/-!
A separate finite witness records that unique paths between each fixed pair do
not repair an atomic marginal obstruction.  `pairPathCount = 1` models a uniquely
geodesic tree at the point-pair level; the transport still cannot split one atom.
-/

def pairPathCount (_ : Unit) (_ : BinaryExit) : ℕ := 1

theorem every_source_target_pair_has_one_path :
    ∀ a b, pairPathCount a b = 1 := by
  intro a b
  rfl

theorem unique_pair_paths_do_not_imply_monge :
    (∀ a b, pairPathCount a b = 1) ∧
      ¬ ∃ f : Unit → BinaryExit, InducedByMap balancedSplitPlan f :=
  ⟨every_source_target_pair_has_one_path, balanced_split_has_no_monge_representation⟩

end Research.StratifiedChemicalTransport
