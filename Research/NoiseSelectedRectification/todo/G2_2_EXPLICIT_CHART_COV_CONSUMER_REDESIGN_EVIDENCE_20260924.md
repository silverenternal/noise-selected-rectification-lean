# G2-2 explicit-chart COV consumer redesign evidence (2026-09-24)

## Question

Can an affine application consume a square ambient change-of-variables fact
without depending on the `Classical.choose` source selected by the strict-IFT
constructor?

## New kernel-checked middleware

`G2_2ExplicitChartCOVConsumer20260924.lean` introduces

```lean
ExplicitChartCOVConsumer E
```

with only:

- an explicitly supplied ambient `source`, `chart`, and derivative;
- Borelness of the source;
- injectivity of the chart on that source; and
- a within-source Fréchet derivative certificate.

For every Borel `cell ⊆ source`, it proves:

1. `chart '' cell` is Borel; and
2. the literal ambient square-COV formula with the supplied determinant.

The affine sheet instantiates this with the identity chart on all of
`NSRSAmbient 2`.  Its literal residual equation is independently shown to
recognize the actual affine zero stratum on that explicit source.

## Deliberate boundary

This API has no occurrence of:

```text
localCOVCellSource
rankSelectedOrthogonalProductChart(...).source
reciprocalGridCanonicalOwnedCOVCellSource
canonicalPhysicalRegion
```

It is consequently a separate consumer interface, not a definitionally or
propositionally established replacement for the current canonical consumer.
Its global affine source has not been proved equal to, contained in, or to
cover `canonicalPhysicalRegion`; no such claim is made.

It also does **not** provide a normal/tangent product coordinate, a canonical
allocation, canonical near-level nonescape, a `sliceCharge` identity or bound,
a coarea/Hausdorff formula, a posterior statement, or an NSR-S conclusion.

## Re-entry obligation

To route an explicit-chart output into a canonical downstream result, a later
lemma must explicitly prove the required bridge for the exact target
consumer: at minimum a Borel physical allocation and its incidence/reassembly
relation; for charge estimates, a live coordinate/product-saturation and
transport relation to the same canonical `sliceCharge`.  The global-chart /
selected-source countermodel remains applicable to any attempted implicit
source substitution.

## Focused replay

```sh
lake env lean Research/NoiseSelectedRectification/G2_2ExplicitChartCOVConsumer20260924.lean
```

Passed on 2026-09-24.  The module's `#print axioms` reports no `sorryAx`.
