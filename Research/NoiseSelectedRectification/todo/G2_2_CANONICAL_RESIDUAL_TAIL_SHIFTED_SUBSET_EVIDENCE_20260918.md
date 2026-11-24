# G2-2 canonical residual-tail shifted-subset evidence (2026-09-18)

## Verified Lean artifact

`G2_2CanonicalResidualTailShiftedSubset20260918.lean` defines the finite
initial segment
`canonicalAllocatedFiniteHead N` and residual
`canonicalAllocatedResidualTail N := allocatedRegion \ finiteHead N` from the
existing `nearLevelCanonicalAllocatedCell` and
`nearLevelCanonicalAllocatedRegion` definitions.

The kernel-checked theorems are:

- `canonicalAllocatedResidualTail_subset_shiftedAllocatedUnion`;
- `canonicalAllocatedResidualTail_eq_shiftedAllocatedUnion`.

The proof expands the allocation region as `⋃ n, allocatedCell n`, uses
non-membership in `Finset.range N` to obtain `N ≤ n`, decomposes
`n = i + N`, and uses pairwise disjointness for the reverse inclusion.  The
module reports no `sorryAx` (only `propext`, `Classical.choice`, and
`Quot.sound`).

## Scope boundary

This closes the set-theoretic bridge only for the *canonical finite-cell
residual tail*.  An arbitrary named NSR-S physical tail is not definitionally
this residual and still needs an explicit containment hypothesis into the
shifted allocated union.  The result supplies a valid specialization of the
G2-2 subset-tail interface, but does not prove the missing local posterior
Gaussian envelope or allocated-to-image realization.

## Reproducibility

```text
lake env lean Research/NoiseSelectedRectification/G2_2CanonicalResidualTailShiftedSubset20260918.lean
lake env lean scripts/NSRTrustedBoundary.lean
```

The trusted-boundary replay checked 12,514 declarations after registration.
