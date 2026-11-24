# N3 finite-head cellwise ratio middleware evidence (2026-09-26)

## Scope

`N3CellwiseFiniteHeadRatio20260926.lean` proves the exact finite-support
observable ratio interface.  Given a finite index head, eventual numerator and
denominator decompositions into cell terms plus cemetery terms, individual
cell limits, cemetery limits, and a nonzero limiting denominator, it derives
the limit of the full numerator divided by the full denominator.

The result is deliberately a middleware theorem.  It does not provide the
physical image identification, a countable tail estimate, or any ratio limit
for the actual promoted allocation without those caller premises.

## Lean declaration

`VPSP.N3CellwiseFiniteHeadRatio20260926.tendsto_ratio_of_finite_head_cellwise_limits`

The proof uses finite-sum continuity, eventual equality, and `Tendsto.div`.
The focused replay reports only `propext`, `Classical.choice`, and
`Quot.sound`; no `sorryAx` occurs.

## Verification

- `lake env lean Research/NoiseSelectedRectification/N3CellwiseFiniteHeadRatio20260926.lean`
- registered in `lakefile.lean`;
- imported by `scripts/NSRTrustedBoundary.lean`;
- full build and trusted-boundary/coverage replay are required after aggregate
  registration.

## Boundary

This closes only the finite-head algebraic ratio step.  The generic physical
transport, cross-cell tail, and denominator positivity obligations remain
open and are retained as explicit caller assumptions.
