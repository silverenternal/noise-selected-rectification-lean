# N2 periodic-sheet explicit grid-COV layers (2026-09-15)

`P2NSRSPeriodicSheetExplicitGridCOV.lean` discharges a Borel and closed
reciprocal-grid certificate layer for one explicit positive model.  It does
not discharge `HasBorelReciprocalGridCanonicalOwnedCOVCellLayers` from
`P2NSRSFullCOVCertificateLayerBoundary.lean` and it is not a general NSR-S
moving-chart result.

The concrete centre is `periodicSheetPoint s = (s, 0)`, the source is the
actual ambient ball of radius

```lean
periodicSheetGridRadius n = 1 / ((n : Real) + 1),
```

and the chart is the displayed affine normal/tangent coordinate swap.  For
every `1 <= n`, Lean proves that this ball lies in the literal physical sheet
tube `univ x Icc (-1/2) (1/2)`.  The proof uses `Prod.dist_eq` to bound the
vertical distance by the ball distance and the explicit inequality
`1 / (n + 1) <= 1 / 2`.  The certificate also contains measurable source,
the chart's global injectivity and measurability, and its literal inverse
identity.  These are derived from the displayed model data.

The fixed-index relation satisfies the exact equivalence

```lean
IsPeriodicSheetExplicitGridCOVCertificate s n <-> 1 <= n.
```

Therefore every parameter layer is literally `univ` or `empty`, hence
closed and Borel.  The associated least-index selector is identically `1`,
and Lean proves it measurable.  This constructs the layer result directly;
it does not introduce a closed-layer assumption.

Verification:

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean \
  Research/NoiseSelectedRectification/P2NSRSPeriodicSheetExplicitGridCOV.lean \
  -o /tmp/P2NSRSPeriodicSheetExplicitGridCOV.olean
```

The command exits `0`.  The three printed theorem dependencies contain only
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.
