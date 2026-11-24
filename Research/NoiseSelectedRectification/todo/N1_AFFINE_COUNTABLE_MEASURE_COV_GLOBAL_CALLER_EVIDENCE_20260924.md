# N1 affine countable measure-COV global caller evidence (2026-09-24)

## Scope

This audit covers only the N1/G2 live all-pair caller of
`N1AffineCountableMeasureCOVAssembly20260924`.  It makes no QTDS, JMAA, R4,
or R7 claim.

## Static findings

The new `N1AffineCountablePiecewiseMapCOVAssembly20260924` imports
`N1AffineCountableMeasureCOVAssembly20260924` and invokes
`countable_normalized_probability_COV_package`.  This is the first registered
external caller, but remains generic middleware rather than the concrete live
all-pair caller.

The source-side explicit pair geometry exists, but the live caller cannot be
closed from it:

- the available live C1 certificate is fixed at `(0,0)` rather than indexed
  by every `(i,k)`;
- half-radius refinement loses exact cover;
- local maps depend on the cell parameter `P`; the generic piecewise-map
  middleware now converts them to one common map once the pair-indexed cells,
  common codomain, global measurability, and source support are supplied.
  The literal codomain `AffineAlignedSelectedProductSpace P` also depends on
  `P`, so the live caller still needs measurable embeddings into a single
  target type before this middleware can be instantiated;
- no target-support disjointification is registered for the selected-product
  measures;
- the direct Gaussian majorant now proves finite `tsum` and uniform finite-head
  tails for any fixed pairwise-disjoint aligned family with exact live COV;
  the missing item is production of that literal family, not a further
  correction-constant estimate.

The later Lean artifact
`N1AffineCountablePiecewiseMapCOVAssembly20260924.lean` closes only the
common-map shape gap. It does not manufacture any of the missing live
pair-indexed geometric, common-target, support, or positivity inputs.

## Verification boundary

Root serially replayed the extended obstruction module with exit code zero.
The new endpoint `no_countableRefinedCellCoverCertificate_of_missing` uses
only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx` or
project axiom.

Suggested serial checks:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineCountableC1RefinementCoverObstruction20260924.lean
lake env lean Research/NoiseSelectedRectification/N1AffineCountableMeasureCOVAssembly20260924.lean
```

The later registered aggregate replay completed 10,019 jobs and checked
16,634 transitive VPSP declarations with only `propext`, `Classical.choice`,
and `Quot.sound`.

## Status

`blocked_exact; middleware_registered`.

The exact blockers are a genuinely pair-specific live C1/COV candidate
family, a common-target retyping of the dependent selected-product spaces,
target ownership/disjointness, and one positive live component on the same
literal family.  Cover-aware ownership, same-codomain global-map gluing and
finite `tsum` are now discharged once that family is supplied.
