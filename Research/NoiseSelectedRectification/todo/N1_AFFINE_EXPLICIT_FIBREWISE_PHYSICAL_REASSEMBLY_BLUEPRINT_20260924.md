# N1 affine explicit fibrewise physical reassembly blueprint (2026-09-24)

## Target

Turn the proved coordinate owners

```text
normalWindow ×ˢ disjointifyCover base n
```

into literal physical cells using the existing global affine chart, while
preserving Borelness, pairwise disjointness, and exact union reassembly.

## Object alignment

`affineExplicitGlobalChart q` is the physical translation `z ↦ z-q`; it is
not itself the registered `(normal,tangent)` coordinate.  Therefore define
the literal composite

```text
affineExplicitProductChart q z =
  affineSheetGlobalProductCoordinate (affineExplicitGlobalChart q z)
```

and its explicit inverse `p ↦ affineSheetGlobalProductCoordinateInv p + q`.

## Atomic proof route

1. Prove continuity and both inverse identities for the composite chart.
2. Define each physical owner as the exact preimage of the corresponding
   fibrewise coordinate cell.
3. Pull Borelness and pairwise disjointness back through the same map.
4. Use bijectivity to prove the exact coordinate image of every cell.
5. Pull the coordinate union theorem back to obtain an exact physical-tube
   union, then prove the tube's exact coordinate-cylinder image.
6. Apply countable additivity to reassemble any physical measure.

## Boundary

This is an explicit affine physical allocation.  It does not identify the
composite chart with the independently selected strict-IFT canonical chart,
and it makes no canonical `sliceCharge` claim.

