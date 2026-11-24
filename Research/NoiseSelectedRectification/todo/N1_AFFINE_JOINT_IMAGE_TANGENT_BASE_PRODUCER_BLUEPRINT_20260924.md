# N1 affine joint-image tangent-base producer blueprint (2026-09-24)

## Target

Construct a concrete Borel family `base : ℕ × ℕ → Set ℝ` from the
literal `affineJointImage A hnonescape hne p`, retaining the same pair index,
actual slice map, anchored centre, and cross-image.  Test the exact requested
area estimate after `pairDisjointifiedTangentBase`.

## Atomic construction

Use the registered isometric horizontal parametrization
`affineSheetHorizontalParam : ℝ → Plane` and define

```text
affineJointImageTangentBase A hnonescape hne p =
  affineSheetHorizontalParam ⁻¹' affineJointImage A hnonescape hne p.
```

Every cross-image is Borel and lies in the horizontal zero fibre, so this
base is Borel and maps exactly onto the same cross-image.

## Area and disjointification route

1. Evaluate the existing measure-pushforward identity on an arbitrary Borel
   subset of the zero fibre to prove `volume(preimage) = H¹(subset)`.
2. Pull global pairwise disjointness of `affineJointImage` back to the real
   bases.
3. Prove generically that ordered pair disjointification is the identity on
   any already pairwise-disjoint pair family.
4. Conclude exact equality between the owned real-base volume and the same
   pair-indexed cross-image `H¹`.

## Coefficient test

The desired bound with coefficient `c p.1` follows if `1 ≤ c p.1`.  Without
that hypothesis, reduce it exactly to

```text
H¹(affineJointImage ... p) ≤
  c p.1 * H¹(affineJointImage ... p).
```

The existing closed-grid premise bounds `c` from above by `G_q`; it supplies
no lower bound by one.  Record this as the typed boundary instead of asserting
the weighted estimate unconditionally.

