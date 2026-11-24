# G2-2 affine global-chart to canonical-consumer bridge — blueprint (2026-09-24)

## Atomic question

Can an explicit global affine product chart replace the selected strict-IFT
chart in the existing canonical COV and canonical-physical-region consumers,
thereby proving affine canonical near-level nonescape without source-selector
translation naturality?

## Current consumer and exact bridge obligation

The existing canonical region is not a union of arbitrary valid local product
charts.  It is the union of balls certified by
`IsCanonicalOwnedCOVCell`; its third conjunct is literally

```lean
localCOVCellSource (x : NSRSAmbient d) r ⊆
  (rankSelectedOrthogonalProductChart data.forward ... x).source
```

Thus an explicit chart `A_q` must be accompanied by a theorem, for one fixed
`r > 0` and every affine-sheet base point `q`, of the form

```lean
Metric.ball (q : Plane) r ⊆
  (rankSelectedOrthogonalProductChart affineSheetPlaneForward ... q).source.
```

The other proposed bridge fields are also explicit obligations: compatibility
of the chart coordinate with the rank-selected coordinate on that ball, its
injectivity/measurability/derivative/determinant fields, and the existing
literal ownership relation.  A statement merely saying that an affine global
chart is a bijection, a homeomorphism, or has a constant derivative cannot
supply the displayed selected-source containment.

## Proposed explicit chart route

For the literal map `F(s,v)=v`, the human global product coordinate is
`(s,v) ↦ (v,s)`, with inverse `(u,t) ↦ (t,u)`.  It supplies a global affine
coordinate system, exact zero-fibre recognition, and constant Jacobian in its
own coordinate model.  A viable redesign would need either:

1. to change canonical consumers so that this explicitly specified chart is
   their canonical chart, then replay every consumer depending on the old
   source; or
2. to prove the selected-source containment above and the coordinate bridge
   to the already registered consumers.

Route 1 changes the definition of the canonical region and so cannot prove a
fact about the current `canonicalPhysicalRegion` without a further equality
or inclusion theorem.  Route 2 is a new selected-IFT theorem, albeit one
weaker than translation naturality.

## Falsification gate

`G2_2AffineGlobalChartCanonicalBridgeObstruction20260924.lean` records a
minimal no-axiom real-line countermodel.  The identity is a global affine
homeomorphism, while `nonNaturalLocalSource x = ball x (x^2+1)` satisfies the
minimal local source contract.  The global coordinate's whole domain is not
contained in the selected local source at zero.  Hence global-chart validity
plus local-source openness/centre membership does not imply the source bridge
required by `IsCanonicalOwnedCOVCell`.

This is not a claim that Mathlib's actual affine strict-IFT choice lacks the
bridge, and it does not refute canonical nonescape.  It establishes that the
bridge cannot be silently omitted from a proof using an explicit chart.

## Status and re-entry

**Blocked** for an unconditional bridge to the current selected canonical
consumers.  **Passed** only for the logical failure gate.  Re-enter when a
selected-source fixed-ball theorem, a source equality theorem, or a fully
replayed consumer redesign is available.  No canonical nonescape, allocation,
charge, posterior, tail, NSR-S, PDE, or OU conclusion is promoted here.
