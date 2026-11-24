# N1 same-cell Euclidean inverse measurability — semantic audit (2026-09-24)

## Object identity

The theorem obtains `K`, `r`, and `C = closedBall q0 r` directly from
`exists_compact_owned_euclideanLocalInverseCOVCell`.  The map in both the
Lipschitz and strong-a.e.-measurable clauses is exactly
`euclideanRankSelectedProductCoordinateLocalInverse data.forward ... x`.
The measure is `volume.restrict C` on the same `WithLp 2 (range × ker)`
coordinate type.

## Proof audit

The only new implication is
`LipschitzOnWith.continuousOn` followed by
`ContinuousOn.aestronglyMeasurable hmeas`.  Thus measurability follows from
the existing same-cell Borel and Lipschitz certificates.  It adds no analytic
premise and no axiom.

## Excluded inferences

Strong a.e. measurability alone does not give integrability of any density,
including the live Jacobian, likelihood, prior, or a normal-rescaled product.
The theorem has no noise parameter, normal direction, scaling map, density,
Jacobian equality, iterated integral, Hausdorff measure, coarea statement,
or intrinsic `G_q` term.  It cannot establish any of those conclusions.
