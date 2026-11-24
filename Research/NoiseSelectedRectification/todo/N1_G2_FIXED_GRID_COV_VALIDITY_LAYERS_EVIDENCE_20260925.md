# Second-stage N1/G2 fixed-grid COV validity layers evidence (2026-09-25)

## Scope

New independent atom:

- `Research/NoiseSelectedRectification/P2NSRSFixedGridCOVValidityLayers20260925.lean`

It audits the fixed-index validity layers of
`IsReciprocalGridCanonicalOwnedCOVCell` and the selected
`reciprocalGridCanonicalOwnedCOVCellSource`.  It uses only the current
`HasCleanStratumCompatibility` (`C²`) and F-side skeleton/ownership data.
It introduces no atlas, chart family, supplied scale, or external radius.

## Exact decomposition

At fixed `n`, five fields in the full certificate are automatic:

1. positivity of `1 / (n + 1)` for both radius and determinant lower bound;
2. measurability of the metric-ball source;
3. measurability of the canonical local chart;
4. the literal Fréchet derivative-within formula;
5. injectivity, once the existing source-inclusion clause holds.

`IsFixedGridAnalyticCOVCore` retains exactly the nonautomatic moving-centre
analytic clauses:

1. source-ball inclusion in the moving rank-selected chart source;
2. the universal determinant lower bound;
3. the universal determinant oscillation bound;
4. moving zero-slice/stratum recognition.

The theorem
`isReciprocalGridCanonicalOwnedCOVCell_iff_analyticCore_and_ownership`
proves that the full predicate is precisely this analytic core conjoined with
the literal target-ownership layer.

## Closed ownership layer

`isClosed_ball_subset_centers` proves, for an arbitrary set `s`, that centres
whose fixed-radius open ball lies in `s` form a closed set.  Applying this to

```text
{z | data.forward z = data.target ↔ z ∈ data.stratum alpha}
```

shows that every `FixedGridTargetOwnershipLayer data alpha n` is closed on
the literal stratum subtype.  No extra regularity of the declared stratum is
needed for this step.

Consequently,
`hasBorelReciprocalGridCanonicalOwnedCOVCellLayers_of_analyticCore` reduces
the old full-layer Borel premise to Borelness of the four-clause analytic
core.  This identifies the remaining obstruction precisely: current APIs
give continuity and inverse-function control for each fixed base point, but
do not give joint Borel control in the moving centre for the canonical
rank-selected chart, its source, derivative determinant, and slice relation.

## Second-stage allocation consumer interface

Under the reduced analytic-core premise, the file proves:

- measurability of the least valid reciprocal-grid index;
- measurability of the derived selected radius through the existing boundary
  theorem;
- Borel measurability of the centre--point incidence graph of the selected
  source balls.

The last result is the direct set-valued interface useful for a promoted
near-level allocation.

## Focused replay

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSFixedGridCOVValidityLayers20260925.lean
```

Result: exit code `0`.

All exported proof theorems are checked with `#print axioms`.  Lean reports
only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.
No registry, ledger, backlog, lakefile, or trusted-boundary file was edited.
