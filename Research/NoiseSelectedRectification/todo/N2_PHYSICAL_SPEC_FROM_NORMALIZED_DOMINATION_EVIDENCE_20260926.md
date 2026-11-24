# N2 physical Spec from normalized domination — evidence (2026-09-26)

`N2NSRSPhysicalSpecFromGqBudget20260926.physicalSpec_of_gq_budget_of_normalized_domination`
constructs the existing physical `Spec` using:

1. the canonical promoted-cell measurability, disjointness, and cover;
2. the repeated-label fibrewise `G_q` owner budget;
3. explicit scale positivity/finiteness and a.e. normalized physical domination.

The per-cell `Spec.cellBound` is now derived internally by combining the
normalized domination with the fibrewise owner budget through
`N2PhysicalSpecCellBoundFromOwnerFibre20260926`.  No label injectivity or
finite-fibre assumption is used.

Focused validation:

```text
lake env lean Research/NoiseSelectedRectification/N2NSRSPhysicalSpecFromGqBudget20260926.lean
```

The declaration has only the accepted Lean infrastructure axioms
(`propext`, `Classical.choice`, `Quot.sound`) and no `sorryAx` or user axiom.

## Boundary

This closes the analytic `cellBound` premise only.  It does not prove the
physical normalized domination, chart/Hausdorff transport, or allocation
image identification; those remain explicit N2 blockers.
