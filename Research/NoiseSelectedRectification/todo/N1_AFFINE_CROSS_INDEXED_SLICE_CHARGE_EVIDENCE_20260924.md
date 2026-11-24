# N1 affine cross-indexed source slice-charge evidence (2026-09-24)

## Lean atom

`N1AffineCrossIndexedSliceCharge20260924.lean` proves
`affineJointCell_area_le_sameCanonical_sliceCharge`:

```text
c i * H¹(actualZeroSlice(center i) '' jointCell(i,k))
  ≤ sliceCharge(q, affineSheet, canonical child k).
```

The proof uses the exact `(i,k)` image intersection identity, the inherited
floor-domain containment, the affine label-dimension fact, and the existing
literal area-to-charge theorem.  Its axiom report contains only Lean's
standard `propext`, `Classical.choice`, and `Quot.sound` axioms.

## Semantic audit

The theorem is a source-side lower charge bound.  It does **not** turn an
anchored cell into one canonical child, and it gives no upper bound for
ambient Gaussian mass.  Thus it cannot be fed directly to
`uniformTail_of_local_canonicalSliceCharge_bound`; the missing normal-tube
COV/base-footprint comparison and allocation reassembly remain explicit.

## Replay

```sh
lake build Research.NoiseSelectedRectification.N1AffineCrossIndexedSliceCharge20260924
lake env lean scripts/NSRTrustedBoundary.lean
bash scripts/check_nsr_trusted_boundary.sh
```

The later unified replay after the registered R7 weighted transport also
includes this N1 module: it checked 14,407 VPSP declarations and snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_weighted_base_transport.json` records
537 cited / 1,141 closure / 0 missing / 0 uncovered (SHA-256
`a6079f38a8b5ad8d95b7199f705d484068276d6297f6c8642ff8154a37dd354d`).
