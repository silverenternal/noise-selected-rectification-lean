# R7 weighted base-reference escape transport: evidence

**Date:** 2026-09-24  
**Status:** passed conditional middleware.

`R7EscapeWeightedBaseTransport20260924.lean` proves:

- `map_escapeBase_withDensity_pullback`: a measurable escape density pulled
  back along `escapeBaseMap` transports to the checked Bool-counting/escape
  reference with that density;
- `map_escapeBase_withDensity_of_factorsThrough`: the same result expressed
  through an explicit pointwise `FactorsThroughEscape` datum;
- `map_escapeBase_withDensity_of_aeFactorsThrough`: the isolated-null-fibre
  version, requiring factorization only almost everywhere for the literal
  square/sign reference;
- `escapeProjected_withDensity_of_normalMarginal_factorsThrough`: composes
  the existing tagged-normal Fubini formula with that transport.

The exported declarations use only `propext`, `Classical.choice`, and
`Quot.sound`. This does not prove that `taggedNormalMarginal (D L beta)` or
`taggedNormalMarginal (Q L beta)` factors through `escapeBaseMap`; therefore
it is not a posterior escape-density formula and proves no TV, Scheffé,
`L¹`, scale-alignment, or manuscript result.

Registered focused build completed 8,842 jobs. The subsequent unified
trusted-boundary replay checked 14,407 VPSP declarations; the boundary shell
check and `git diff --check` passed. Coverage snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_weighted_base_transport.json` records
537 cited / 1,141 local import-closure / 0 missing / 0 uncovered, SHA-256
`a6079f38a8b5ad8d95b7199f705d484068276d6297f6c8642ff8154a37dd354d`.
