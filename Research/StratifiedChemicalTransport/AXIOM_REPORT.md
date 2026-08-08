# Lean Validation and Axiom Report

Validated on 2026-08-03 with Lean/Mathlib v4.32.1.

## Commands

The route modules were compiled in dependency order and the umbrella module was
checked directly:

```bash
lake env lean -o .lake/build/lib/lean/Research/StratifiedChemicalTransport/Formal/FiniteTransport.olean \
  Research/StratifiedChemicalTransport/Formal/FiniteTransport.lean
lake env lean -o .lake/build/lib/lean/Research/StratifiedChemicalTransport/Formal/Counterexamples.olean \
  Research/StratifiedChemicalTransport/Formal/Counterexamples.lean
lake env lean -o .lake/build/lib/lean/Research/StratifiedChemicalTransport/Formal/DimensionCollapse.olean \
  Research/StratifiedChemicalTransport/Formal/DimensionCollapse.lean
lake env lean -o .lake/build/lib/lean/Research/StratifiedChemicalTransport/Formal/FiniteBranching.olean \
  Research/StratifiedChemicalTransport/Formal/FiniteBranching.lean
lake env lean -o .lake/build/lib/lean/Research/StratifiedChemicalTransport/Formal/FiniteBranchStability.olean \
  Research/StratifiedChemicalTransport/Formal/FiniteBranchStability.lean
lake env lean -o .lake/build/lib/lean/Research/StratifiedChemicalTransport/Formal/EntropicBranchWall.olean \
  Research/StratifiedChemicalTransport/Formal/EntropicBranchWall.lean
lake env lean -o .lake/build/lib/lean/Research/StratifiedChemicalTransport/Formal/RestrictedTree.olean \
  Research/StratifiedChemicalTransport/Formal/RestrictedTree.lean
lake env lean Research/StratifiedChemicalTransport/StratifiedChemicalTransport.lean
lake build
```

The route-specific commands and umbrella module complete with zero errors. The
shared Lake root is `Research.StratifiedChemicalTransport.StratifiedChemicalTransport`;
`Formal.FiniteBranching` is reached through that root and needs no additional
root. The latest global `lake build` built this route successfully, then failed
in the unrelated concurrently edited module `Research.FlowOEExpertAggregation.SBVC`.

## Axiom inventory

Most exported core results report:

```text
[propext, Classical.choice, Quot.sound]
```

The checked results are:

- `balanced_split_has_no_monge_representation`
- `balanced_split_is_optimal_for_every_cost`
- `optimal_plan_need_not_be_monge`
- `singularity_atom_must_split`
- `unique_pair_paths_do_not_imply_monge`
- `finite_dimension_collapse_is_monge`
- `finite_dimension_collapse_is_optimal`
- `restricted_tree_plan_is_monge`
- `restricted_tree_plan_is_unique`
- `sum_canonicalWeight_eq_one`
- `canonicalWeight_ne_zero_iff`
- `minimalBranchNumber_le_iff_kGraphColoring`
- `minimalBranchNumber_le_one_iff_monge`
- `incidence_bound_is_sharp_on_balancedSplit`

`minimalBranchNumber_le_incidenceRank` reports only
`[propext, Quot.sound]`. `no_swap_equivariant_first_branch` reports no axioms.

These are standard Lean/Mathlib foundational dependencies introduced by finite
sets, quotient constructions, and classical reasoning. The route declares no
custom axiom and contains no `sorry` or `opaque` declaration.

The N0 stability results

- `stability_plan_classification`
- `stability_exact_cost_gap`
- `monge_branch_stable_inside_cost_gap`
- `split_branch_stable_inside_cost_gap`
- `arbitrarily_small_cost_change_switches_branch_number`

report exactly `[propext, Classical.choice, Quot.sound]`. These are Mathlib's
standard foundational dependencies; the stability module adds no axiom.

The N1 entropic results

- `branchGibbsWeight_pos`
- `branchGibbsWeight_sum_one`
- `relabel_invariant_unlabeled_expectation`
- `split_weight_exponentially_suppressed`
- `monge_weight_exponentially_suppressed`
- `split_weight_fixed_gap_zero_temperature`
- `monge_weight_fixed_gap_zero_temperature`
- `zero_gap_gibbs_balanced`
- `logistic_boundary_layer_monge`
- `logistic_boundary_layer_split`
- `hardMongeIndicator_not_uniformContinuous`

report only standard Mathlib foundational dependencies. The module contains no
route-local axiom, `sorry`, `sorryAx`, or `opaque` declaration.

## Scope warning

Successful compilation proves only the finite statements encoded in the Lean
files. It does not prove the open continuous stratified Brenier–Monge replacement
theorems listed in `todo.json`.
