# N1 fixed-pivot fixed-grid Borel closure evidence (2026-09-25)

Scope: second-stage N1/G2 only.

## Kernel-checked artifact

`Research/NoiseSelectedRectification/N1FixedPivotFixedGridBorelClosure20260925.lean`

The module restricts the literal existing reciprocal-grid canonical owned-COV
certificate to the existing `StratumPivotPiece`.  It proves:

- continuity of the literal frozen derivative-range projection on that piece,
  using the already identified fixed-pivot Cramer projector;
- Borelness of projected compatibility without a projection-continuity premise;
- closedness/Borelness of both literal determinant layers, using the already
  identified canonical determinant;
- Borelness of the full literal fixed-index certificate layer from the sole
  remaining moving-centre input
  `HasOpenFixedPivotRankSelectedChartSourceGraph`;
- measurability of the literal existing least reciprocal-grid certificate
  index restricted to the same fixed stratum/pivot piece.

The principal theorem is
`measurableSet_fixedPivotFullReciprocalGridCertificateLayer`.  Its conclusion
uses `IsReciprocalGridCanonicalOwnedCOVCell` itself; no replacement
certificate, index, chart, pivot, or determinant is introduced.

## Focused verification

```text
lake env lean Research/NoiseSelectedRectification/N1FixedPivotFixedGridBorelClosure20260925.lean
```

Result: passed.  The printed trusted dependencies for the projection
continuity, full certificate layer, and restricted least selector are exactly
`propext`, `Classical.choice`, and `Quot.sound`; `sorryAx` is absent.

The module is registered once in `FlowAArchitectureProofs` and once in
`scripts/NSRTrustedBoundary.lean`.

## Exact remaining boundary

The fixed-pivot projection and determinant premises have been eliminated.
For the pointwise Mathlib IFT charts currently selected by independent
`Classical.choose`, the remaining source-graph openness is not supplied by the
existing API.  It must come either from a parameterized quantitative IFT or
from the registered continuous quantitative source-radius replacement.  This
artifact does not assert openness of the independently chosen source graph.
