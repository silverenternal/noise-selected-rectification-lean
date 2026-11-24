# G2-2 owner multiplicity blueprint

## Goal

Provide a kernel-checkable, conditional finite-fibre interface for canonical
allocation children.  If the owner fibre over a label has cardinality at most
`m`, and every child budget is bounded by the owner budget, then the finite
child sum is bounded by `m` times that owner budget.

## Scope

This is an abstract counting lemma.  It does not construct the NSR-S owner
map, prove finite fibres, or establish physical localisation.  Those remain
explicit upstream obligations.

## Global extension

For an arbitrary child index type, assume every finite subset has at most `m`
children per owner. Reassemble finite child sums by their finite owner image,
bound that image sum by the summable nonnegative owner series, and deduce both
summability of the actual child budget and the global bound
`tsum childBudget ≤ m * tsum ownerBudget`. This explicitly exposes the missing
uniform multiplicity assumption rather than assuming child summability.

## Applicability obstruction

The canonical owner is a stratum label, not a base cell identifier. For a
single stratum (`Unit`) and all natural-number allocation indices, a uniform
finite fibre cardinality is impossible: the finite head `range (m+1)`
already violates the bound `m`. Prove this obstruction explicitly. A useful
geometric instantiation must instead restrict to active children, refine the
owner to base pieces, or supply a summable child charge. Ambient disjointness
alone does not resolve this counting problem.

## Acceptance

The Lean theorem must build without `sorryAx`; its axioms must be limited to
the standard quotient/classical boundary.  A failed attempt must be recorded
instead of weakening the statement silently.
