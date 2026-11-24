# N1 stratum-dimension normal-rank constancy evidence (2026-09-25)

Scope is active second-stage N1/G2 only; preceding-stage work counts zero.

`N1StratumDimensionNormalRankConstancy20260925.lean` proves that two points in
the same literal stratum have equal `normalRank` under the existing
`HasZeroFibreStratumDimensions` hypothesis. The proof uses the identified
residual/forward kernels and finite-dimensional rank-nullity.

This supplies the exact equal-rank premise needed by the M-free moving-
canonical/frozen-normal Gram comparison. Focused verification passes; the
printed theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.
