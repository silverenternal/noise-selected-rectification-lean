# G2-2 affine selected-square area-ball shrink semantic audit (2026-09-24)

## Literal identity audit

The output retains the input values of:

* allocation `A`;
* anchored index and centre `i`;
* inverse-agreement window `W`;
* canonical local-COV parameters `r` and `c`;
* local COV certificate and physical-base label.

Only the explicit square radius changes from `δ` to
`min δ η`.  The smaller square is proved to be a subset of the original
square before any criterion field is transported.

## Window audit

The new square's selected-chart image has both required properties:

1. it remains in `W.window` by image monotonicity, so the same actual/chart
   inverse agreement applies;
2. it lies in `closedBall p0 Warea.radius` by continuity of the literal
   selected coordinate at the same centre.

The explicit global affine coordinate is used only to select a small physical
square.  It is never substituted for the selected chart in either window
claim.

## Measure and certificate audit

Footprint measurability is derived from the same canonical local-COV
certificate, measurable smaller square, and local-source containment.
Selected-chart image containment is transported to tangent-ball containment
by the previously checked exact coordinate middleware.  The certificate
constructor preserves `A`, `cell`, `i`, `k`, the actual slice map, `volume`,
and ambient `H¹`.

## Remaining producer

For an existing `AffineSelectedSquareAnchoredWindowCriterion`, the common
inverse/area window and footprint-area composition are now `passed` without
an additional topology premise.  Direct `AffineSameCrossImageAreaCertificate`
construction requires only the independent exact image incidence

```text
actualZeroSlice ... '' footprint ⊆ affineCanonicalChild ... k.
```

This label-sensitive child statement cannot be inferred from canonical union
coverage and remains the next producer.

