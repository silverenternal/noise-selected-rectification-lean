# G2-1 minimal single-cell image realization evidence (2026-09-18)

## Kernel artifact

`P2NSRSMinimalSingleCellImageRealization20260918.lean` proves two declarations:

* `image_eq_of_subset_zeroFibre_and_pointwise_slice_membership` is the generic
  set-theoretic bridge.  Given fibre purity and both pointwise inclusions, it
  proves `A = g '' cell`.
* `nearLevelAllocatedRectanglePiece_eq_actualZeroSlice_image_of_fibre_pure`
  specializes this to one NSR-S allocated rectangle piece and one actual
  inverse slice.

The specialized theorem has three explicit hypotheses: the whole ambient
piece is contained in `zeroFibre`, every piece point has a tangent-cell
preimage, and every tangent-cell image point lies in the allocated piece.  It
therefore supplies exactly the missing single-cell image-realization input for
the existing local area and common-rank assembly, without deriving any of
these hypotheses from allocation or compact-core coverage.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSMinimalSingleCellImageRealization20260918.lean
```

passes with `#print axioms` listing only Lean foundations (`propext`,
`Classical.choice`, `Quot.sound`), with no `sorryAx`.

The source is imported by `scripts/NSRTrustedBoundary.lean`.  This is a
conditional G2-1 atom; it does not advance the parent G2-1 gate because the
fibre-purity and two pointwise realization hypotheses remain unproved for
general NSR-S allocation.
