# N1 affine countable piecewise-map COV assembly evidence (2026-09-24)

## Lean artifact

`N1AffineCountablePiecewiseMapCOVAssembly20260924.lean` adds four generic
endpoints:

1. `countablePiecewiseMap_eq_on_cell` proves literal branch equality on each
   pairwise-disjoint source cell.
2. `measurable_countablePiecewiseMap` proves global measurability by a
   countable measurable-preimage decomposition.
3. `map_countablePiecewiseMap_eq_localMap` uses source support and
   `Measure.map_congr` to identify component pushforwards.
4. `countable_piecewise_normalized_probability_COV_package` passes the
   resulting common map and common-map termwise COV family into
   `countable_normalized_probability_COV_package`.

The interface is generic in every countable index type, so it directly
accepts the intended `ℕ × ℕ` index without reindexing.

## What this closes

The earlier global-caller audit's common-map/piecewise-map gap is closed
conditionally and without changing the existing assembly theorem. Cellwise
selected maps may vary arbitrarily, provided they share source and codomain
types and are globally measurable.

The current live selected map has target
`AffineAlignedSelectedProductSpace P`, which is syntactically dependent on
the cell certificate `P`. Thus this artifact does not by itself type that
live family as maps to one `Y`. A live instantiation must provide measurable
embeddings of those dependent product spaces into one common measurable
target and push each target measure/support through the same embedding. This
is necessary already for the existing expression `Measure.sum nu`, not an
extra restriction introduced by gluing.

## Remaining caller inputs

This middleware does not produce the pair-indexed live C1 cells or termwise
COV, exact refined cover, target-support disjointness, positive component, or
finite live-family mass `tsum`. Those remain the independent global-caller
gates identified in the earlier audit.

Root serially ran:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineCountablePiecewiseMapCOVAssembly20260924.lean
```

The focused replay passed with exit code zero.  All four printed endpoints
use only `propext`, `Classical.choice`, and `Quot.sound`; there is no
`sorryAx` or project axiom.  Status: `passed_scoped; registered`.

The registered `FlowAArchitectureProofs` build completed with 10,019 jobs.
The trusted source check passed, and the transitive trusted boundary checked
16,634 VPSP declarations with only the same three standard foundations.
