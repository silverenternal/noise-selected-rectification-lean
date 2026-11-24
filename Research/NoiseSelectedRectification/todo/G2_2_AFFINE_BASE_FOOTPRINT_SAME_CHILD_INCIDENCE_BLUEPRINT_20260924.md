# G2-2 affine base-footprint same-child incidence blueprint (2026-09-24)

## Exact target

For one fixed allocation `A`, anchored index `i`, canonical index `k`, and
ambient cell `cell`, factor

```text
canonicalOwnedBaseFootprint ... (center i) cell
  ⊆ affineJointCell A (affineCanonicalChild hnonescape hne) i k
```

into literal same-object obligations:

```text
footprint ⊆ A.allocation.anchored.tangentCell i
```

and

```text
actualZeroSlice ... (center i) '' footprint
  ⊆ affineCanonicalChild hnonescape hne k.
```

## Atomic proof

Unfold only the membership shape of `affineJointCell`, whose two conjuncts
are precisely the tangent-cell condition and the preimage of child `k`.
Convert the latter pointwise condition to image containment without changing
the map or centre.

## Consumer boundary

This theorem produces the incidence premise used by the same-cross-image
measured-map middleware.  It does not produce either conjunct, choose `k`, or
prove an area inequality.  Those are separate geometric obligations.
