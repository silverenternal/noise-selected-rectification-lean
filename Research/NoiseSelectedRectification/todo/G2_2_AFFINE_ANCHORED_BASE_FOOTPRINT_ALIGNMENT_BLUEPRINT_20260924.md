# G2-2 affine anchored base-footprint alignment blueprint (2026-09-24)

## Producer target

For the exact anchored centre and ambient cell label `i`, prove

```text
canonicalOwnedBaseFootprint ... (center i) cell
  ⊆ A.allocation.anchored.tangentCell i.
```

## Existing exact identification

`canonicalOwnedPhysicalBase_eq_slice_image` already gives

```text
canonicalOwnedPhysicalBase data (ambientCell i)
  = actualZeroSlice ... (center i) '' tangentCell i.
```

It is an image equality.  Pulling it back to containment of source sets needs
two additional same-map facts:

1. the selected footprint's actual-slice image is contained in that physical
   base;
2. the actual-slice map is injective on `footprint ∪ tangentCell i`.

## Atomic theorem

Under (2), source containment is equivalent to (1).  The reverse implication
uses the existing physical-base image equality, obtains a tangent-cell
preimage with the same actual image, and applies injectivity.

`AffineAnchoredBaseFootprintAlignment` retains exactly (1) and (2), and its
method `footprint_subset_tangentCell` closes producer (1) of the same-child
factorization.
