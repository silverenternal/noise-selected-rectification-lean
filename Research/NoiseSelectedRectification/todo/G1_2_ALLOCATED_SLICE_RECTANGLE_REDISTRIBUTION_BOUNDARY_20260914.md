# G1-2 allocated slice / ambient rectangle redistribution boundary (2026-09-14)

Status: **a finite literal slice-charge split is proved; ambient redistribution
and physical mass domination remain blocked.** This record checks the precise
set and measure interfaces rather than treating a rectangle meeting a zero
slice as a replacement for an ambient allocated source head.

## New narrowly scoped Lean interface

`P2NSRSFiniteAllocatedSliceRectangleRefinement.lean` defines

```text
nearLevelAllocatedStratumHeadRectangleSlicePiece(head, rectangle, n)
  = nearLevelCanonicalAllocatedStratumHead(head)
    intersect disjointifyCover(rectangle, n).
```

For a supplied finite Borel rectangle cover of the **finite allocated literal
zero-slice head**, it proves measurability, pairwise disjointness, finite
support, exact reassembly, and

```text
intrinsicMeasure(allocatedSliceHead)
  = sum_(n < N) intrinsicMeasure(rectangleSlicePiece(n)).
```

The declarations are:

```text
finite_allocatedStratumHead_refines_to_disjoint_borel_rectangleSlices
intrinsicMeasure_allocatedStratumHead_eq_sum_rectangleSlicePiece
```

This is a one-time charge allocation: a slice point has the first rectangle
owner selected by `disjointifyCover`, so it cannot contribute to two local
rectangle charges.

## Exact obstruction to the requested ambient conclusion

The proved slice set is

```text
S(head) = union_(i in head) (nearLevelCanonicalAllocatedCell(i) intersect zeroFibre),
```

where `head : Finset Nat` indexes the *allocation enumeration*.  The finite
source head used in physical reassembly is

```text
H(sourceHead) = nearLevelCanonicalAllocatedRegion
  intersect canonicalSourceHeadRegion(sourceHead),
```

where `sourceHead : Finset (CanonicalSourceIndex data)` indexes selected open
canonical sources. The checked APIs provide no function from one index set to
the other and no declaration of either inclusion

```text
H(sourceHead) subset union rectangle(n)
S(head) subset H(sourceHead)
H(sourceHead) intersect zeroFibre = S(head).
```

`P2NSRSFiniteSourceHeadRectangleRefinement` partitions `H(sourceHead)` only
after the first inclusion is supplied. The new module partitions `S(head)`
only after a slice-cover inclusion is supplied. Their exact set equalities
cannot be composed.

Even if F-derived rectangles cover `S(head)`, the needed ambient replacement
does not follow: `H(sourceHead) \ union rectangle(n)` may contain only
off-fibre points. Its zero-fibre intersection can be empty while it has
positive ambient volume and positive Gaussian-weighted mass. The current
ambient replacement interface,
`P2NSRSAENullRectangleReplacement.sourceHead_setIntegral_eq_rectangleUnion_of_measure_diff_eq_zero`, explicitly requires that omitted ambient set to
be null for the integration measure.

The new equality is for `intrinsicMeasure`, a Hausdorff-weighted zero-slice
measure. The desired left side is ambient Gaussian likelihood mass. No checked
theorem provides the required relative normal-fibre coarea or section bound

```text
physicalMass(H_piece, epsilon)
  <= C * epsilon^q * intrinsicMeasure(S_piece).
```

This is a material obstruction: `P2NSRSEmptySliceDomination.
no_ownSlice_domination_of_empty_slice` proves that an allocated ambient cell
with positive volume and empty own allocated zero slice cannot satisfy an
own-slice bound for any constant. Slice refinement avoids double counting only
after a live slice is selected; it cannot manufacture one.

## Consequence

The next required theorem is a relative Borel normal/tangent coarea or section
theorem for pieces carrying both an ambient physical region and a specified
live allocated zero-slice charge, with a single-charge summability bound. The
new theorem is finite bookkeeping for such a result; it does not prove the
ambient-to-slice comparison or promote G1-2/G2-2.

## Reproducibility

```text
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/P2NSRSFiniteAllocatedSliceRectangleRefinement.lean
```

After registration in `lakefile.lean` and `scripts/NSRTrustedBoundary.lean`,
the focused replay

```text
lake build Research.NoiseSelectedRectification.P2NSRSFiniteAllocatedSliceRectangleRefinement
lake env lean scripts/NSRTrustedBoundary.lean
```

exited zero on 2026-09-14. The focused build completed 2992 jobs; both
printed declarations report only `propext`, `Classical.choice`, and
`Quot.sound`; the trusted replay checked 11185 `VPSP` declarations. This
validates the finite slice bookkeeping atom and does not alter the ambient
redistribution/coarea obstruction above.
