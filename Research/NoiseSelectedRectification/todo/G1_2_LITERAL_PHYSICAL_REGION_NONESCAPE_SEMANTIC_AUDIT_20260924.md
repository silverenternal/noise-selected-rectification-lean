# G1-2 literal physical-region nonescape semantic audit (2026-09-24)

Status: **passed for the literal affine unit tube; canonical source bridge is
not asserted.**

## Literal-object audit

| Role | Object used | Audit result |
| --- | --- | --- |
| skeleton/residual | `affineSheetNSRSSkeleton` and its literal `residual` | unchanged |
| physical region | `affineExplicitPhysicalTube 1` | same set in cover, barrier, pointwise bound, integral and limit |
| centres | every literal `q : affineSheetPlaneStratum ()` | no selected canonical centre substituted |
| radius | ambient metric radius `1` | fixed in the tube definition and coverage proof |
| nonescape level | `1 / Real.sqrt 2` | positive and supplied by the checked affine residual-capture theorem |
| likelihood | `residualGaussianLikelihood affineSheetNSRSSkeleton` | genuine registered likelihood |
| probability measure | arbitrary `mu : Measure Plane` with `IsProbabilityMeasure mu` | same measure on both integral sides |
| canonical source/cell | absent | no equality or inclusion claimed |
| canonical charge | absent | no charge transport claimed |

The generic middleware also preserves its caller's literal `region`: its
complement theorem, likelihood theorem, set integral, and rescaled limit all
mention the same set argument.  The energy-gap conversion uses
`residualEnergy = ‖data.residual x‖²`; it does not introduce a second
geometric allocation.

The canonical adapter is only forgetful: it returns the literal
`canonicalPhysicalRegion data hclean howner` at
`Classical.choose hnonescape`.  It proves the new interface subsumes the old
analytic input, without asserting the converse or identifying the affine
unit tube with the canonical region.

## Exact old-route disposition

The following statements have different statuses and must not be conflated:

1. **Failed:** deriving selected-source translation from only the displayed
   affine function, base membership, openness, or proof irrelevance.  The
   source-nonuniqueness theorem rules out that implication.
2. **Blocked/unverified as a proposition:** the literal current
   `HasAffineSelectedSourceBallTransport`.  No counterexample evaluates
   Mathlib's particular `Classical.choose`; hence its negation is not proved.
3. **Retired as the affine publication route:** proving the affine theorem by
   continuing to chase that opaque choice.  The explicit global chart and
   literal-region middleware make this dependency unnecessary for the affine
   specialization.
4. **Retained conditionally:** the generic canonical NSR-S consumer under an
   explicitly supplied `HasCanonicalNearLevelNonescape`.

## Dependency cut after this atom

The explicit unit-tube complement/tail branch no longer depends on:

```text
HasAffineSelectedSourceBallTransport
  -> uniform reciprocal-grid certificate
  -> HasCanonicalNearLevelNonescape
```

Remaining publication-facing affine dependencies are instead the exact
explicit-chart consumers: same-cell normal/tangent COV, finite one-time
zero-slice charge, live/frozen density alignment, and posterior evidence
normalization.  Existing explicit-global and child-boundary modules address
parts of those edges, but this atom alone does not compose them.
