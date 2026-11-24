# G2 periodic frozen-coordinate conjugacy evidence (2026-09-14)

`P2NSRSPeriodicIsolatedFrozenResidualConjugacy.lean` closes the nonlinear
coordinate-germ equality that remained after the dependent range/kernel
equivalence was assembled.

It Lean-proves, for every periodic isolated root `n` and `z : Plane`:

1. `periodicIsolatedPlaneOutputSignRangeEquiv_derivativeRangeResidual`:
   the root-zero frozen projected residual, transported by the concrete
   derivative-range equivalence, equals the root-`n` frozen projected
   residual after the affine source translation. This uses the checked fact
   that the isolated derivative range is `top`; it does not replace a
   rank-deficient projection by an unproved identity.
2. `periodicIsolatedPlaneTangentKernelEquiv_orthogonalKernelCoordinate`:
   the tangent factor transports exactly. Its target is a genuinely proved
   zero kernel, so the subtype equality follows from `Subsingleton.elim`.
3. `periodicIsolatedRankSelected_rawCoordinate_conjugacy`: the preceding
   factors assemble into the raw dependent product equality.
4. `periodicIsolatedRankSelectedWithLpEquiv_euclideanCoordinate`: applying
   the literal `WithLp` product transport yields the full equality for
   `periodicIsolatedRankSelectedWithLpEquiv` and the existing nonlinear
   Euclidean rank-selected product coordinates.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSPeriodicIsolatedFrozenResidualConjugacy.lean
```

The exported declarations audit only to `propext`, `Classical.choice`, and
`Quot.sound`; no `sorryAx` occurs.

## Scope

This identifies coordinate germs. It has not yet been used to transport a
strict local inverse or to derive a root-uniform radius: the existing generic
inverse transport statement is linear-source based, whereas the physical
periodic root map is affine. The next atomic bridge is to recenter the two
coordinate germs at their respective roots (or formulate the generic lemma
for affine source equivalences), then instantiate it with this equality.
