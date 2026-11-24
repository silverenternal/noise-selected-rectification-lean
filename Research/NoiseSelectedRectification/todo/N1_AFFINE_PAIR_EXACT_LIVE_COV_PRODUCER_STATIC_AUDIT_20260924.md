# N1 arbitrary-child exact live COV producer — static audit (2026-09-24)

## Result

`N1AffinePairExactLiveCOVProducer20260924.lean` composes the verified
all-child integral producer with a literal `AffinePairAlignedNormalTubeCell`.
The final theorem is

```lean
affinePair_exact_live_measureCOV_of_coordinateIntegrable
```

and returns both the exact unnormalized map equality and its normalized
counterpart.

## Premise closure

Two former analytic premises are now theorems for every child-independent
view:

- `integrableOn_affineAllChildPhysicalGaussianLikelihood` proves physical integrability
  from the exact cell's compact global-coordinate hull;
- `measurable_affineAllChildLiveSelectedProductWeight` proves global measurability of the
  literal local-inverse determinant density and its frozen-Haar pullback.

The final caller therefore retains only:

1. one selected inverse-agreement/C1 window on the same centre and cell;
2. derivative-coordinate integrability on the same selected-chart image.

These are the actual remaining local analytic obligations.  No area
certificate, child index, physical cell, map, density, or measure is replaced
when the pair cell is projected to its COV view.

## Scope and status

This is second-stage N1/G2 work; QTDS and the preceding JMAA manuscript are
outside its scope.  The draft contains no `sorry` or new axiom.  It has not
been replayed by this agent under the shared serialized Lean/Lake protocol.

Root repaired namespace-only elaboration issues and replayed the module with
`lake env lean`.  It passes with only `propext`, `Classical.choice`, and
`Quot.sound` and is registered.  The remaining premises listed above are
still explicit and are not counted as closed.
