# N1 explicit fibrewise local mass blueprint (2026-09-24)

## Literal chain

1. Fix one affine stratum centre `q`.
2. Use the existing bijection `affineExplicitProductChart q` and inverse.
3. Use the existing pair-owned physical cell, defined as the exact pullback of
   `affineUniformNormalWindow R × disjointifyCover base n`.
4. Define the physical weight as the pullback of the existing literal
   `affineCoupledDensity` through that same chart.
5. Prove the inverse is volume preserving by composing the already proved
   global-coordinate inverse with Euclidean translation by `q`.
6. Derive exact same-cell COV by indicator transport.
7. Rewrite the coordinate density as the existing frozen global seed using
   `frozenGlobalSeed_eq_affineCoupledDensity`.
8. Feed the exact COV to `N1AffineUniformNormalConstant20260924` and retain the
   same cross-image on the right-hand side.

## Density boundary

The physical weight at centre `q` is

```text
affineExplicitRawDensity (z - q).
```

It is not silently identified with the old unshifted
`affineExplicitRawDensity z`.  This translated-density equality is exported as
the exact bridge.

## Remaining producer

The only geometric input retained by the final local mass theorem is the
same-index base-area inequality for `disjointifyCover base n`.  No canonical
child or canonical `sliceCharge` is introduced.

