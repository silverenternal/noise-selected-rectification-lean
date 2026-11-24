# N2 full local-COV certificate-layer boundary (2026-09-15)

## Exact result

`P2NSRSFullCOVCertificateLayerBoundary.lean` isolates the full missing
descriptive condition, for one literal stratum `alpha`:

```lean
HasBorelReciprocalGridCanonicalOwnedCOVCellLayers data hclean alpha :=
  forall n, MeasurableSet {x : data.stratum alpha |
    IsReciprocalGridCanonicalOwnedCOVCell data hclean alpha x n}
```

From this condition, and no additional geometric hypothesis, Lean proves:

1. Borel measurability of the existing least reciprocal-grid COV index
   `reciprocalGridCanonicalOwnedCOVCellIndex` on `data.stratum alpha`.
2. Borel measurability of its actual selected reciprocal radius.

Thus the reciprocal-grid construction in `P2NSRSCanonicalGridCOV.lean`
already has the correct countable target for a measurable first-hit selector.
The missing theorem is precisely Borelness of its full fixed-index layers.

## Closed-layer entry point

The boundary module now also gives a non-circular sufficient target for a
future joint-continuity proof:

```lean
HasClosedReciprocalGridCanonicalOwnedCOVCellLayers data hclean alpha :=
  forall n, IsClosed {x : data.stratum alpha |
    IsReciprocalGridCanonicalOwnedCOVCell data hclean alpha x n}
```

`hasBorelReciprocalGridCanonicalOwnedCOVCellLayers_of_closed_layers` converts
those closed full layers to the exact Borel layer predicate consumed by the
least-index selector.  This theorem does not assume a selected radius, and
does not use the pointwise existence theorem.

The concrete missing input is still a proof that the full moving-centre
predicate is closed (or directly Borel).  In particular, continuity of
`data.forward` and continuity of a chart after fixing its centre do not
establish it: the predicate also varies the derivative range/kernel,
`canonicalTargetToAmbient`, and an ownership neighbourhood with the centre.
`HasCleanStratumCompatibility` supplies only `ContDiff` plus pointwise local
compatibility, while `HasLocalStratumOwnership` supplies only pointwise
neighbourhood existence.

## Why the condition is not currently discharged

`IsReciprocalGridCanonicalOwnedCOVCell` expands to the complete moving-centre
contract `IsCanonicalOwnedCOVCell`, including:

- containment of `Metric.ball x r` in the source of
  `rankSelectedOrthogonalProductChart ... x`;
- injectivity and derivative facts for the chart based at `x`;
- a determinant lower bound and an oscillation inequality on that ball; and
- literal-stratum and target-fibre recognition on that ball.

The current local COV theorem proves this package pointwise by choosing a
radius at each centre.  Existing regularity theorems provide continuity for
a chart after its base point has been fixed.  They do not provide a joint
Borel or continuity theorem for the displayed predicates as the centre `x`
varies, especially across changing rank-selected chart data.  Therefore the
pointwise existence theorem cannot be passed to `measurable_find` without
silently assuming exactly the absent layer theorem.

This is a boundary result.  It does not assert Borelness or closedness of the
full layers, and it does not alter N2 status.

## Verification

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean \
  Research/NoiseSelectedRectification/P2NSRSFullCOVCertificateLayerBoundary.lean \
  -o /tmp/P2NSRSFullCOVCertificateLayerBoundary.olean
```

Exit status: `0`.

The selector results use only `propext`, `Classical.choice`, and `Quot.sound`.
The closed-layer-to-Borel bridge has no additional axioms.
