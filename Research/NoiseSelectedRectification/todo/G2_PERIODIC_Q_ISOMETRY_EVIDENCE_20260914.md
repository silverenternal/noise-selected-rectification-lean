# G2 periodic isolated-root coordinate transport: isometry evidence

Status: the `Q_n` norm-control obligation is **passed** for the actual
periodic isolated-root coordinate types.

## Checked statement

`P2NSRSPeriodicIsolatedCoordinateIsometry.lean` proves

```text
periodicIsolatedRankSelectedWithLpEquiv_norm (n) (q) :
  || Q_n q || = || q ||.
```

Here `Q_n` is exactly
`periodicIsolatedRankSelectedWithLpEquiv n`, the dependent `WithLp 2`
equivalence used by the affine-germ transport theorem.  This is an equality,
not only an operator-norm estimate, so it supplies the desired root-uniform
constant one for coordinate balls centered at zero.

The same module also proves the directly usable set statement

```text
Q_n '' closedBall 0 r subset closedBall 0 r.
```

as `periodicIsolatedRankSelectedWithLpEquiv_maps_closedBall_zero`.

The proof has three explicit components:

1. `periodicIsolatedPlaneOutputSign_norm` calculates that the actual Plane
   output reflection preserves the Euclidean norm.  It uses the Euclidean
   square after `pairToPlane`; it does not silently identify Plane with the
   product max-norm space.
2. `periodicIsolatedPlaneOutputSignRangeEquiv_norm` transfers this equality
   to the actual derivative-range subtype.
3. `periodicIsolatedRankSelectedWithLpEquiv_norm` expands the `WithLp 2`
   product norm.  The tangent coordinate is zero because the previously
   checked derivative kernel is literally `bot` at every isolated root.

Running

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSPeriodicIsolatedCoordinateIsometry.lean
```

completed successfully.  The three printed declarations depend only on
`propext`, `Classical.choice`, and `Quot.sound`.

## Remaining uniform-radius boundary

This result closes only the **metric** component of the boundary audit.  The
available local-inverse transport remains

```text
for every n, eventually near p0, T_n (Xi0 q) = Xi_n (Q_n q).
```

It does not establish one neighborhood of `p0` on which that equality holds
for every integer `n`.  Consequently the remaining blocker is mathematical
quantifier strength in the chosen strict-local-inverse representatives:

```text
forall n, exists delta_n > 0, ...
```

does not imply

```text
exists delta > 0, forall n, ... .
```

This is not a Mathlib API gap, and the new isometry theorem does not claim to
resolve it.  A periodic-equivariant selection of local inverses, or a
quantitative inverse-function radius transported from root zero, is still
required before asserting an unconditional common physical radius.
