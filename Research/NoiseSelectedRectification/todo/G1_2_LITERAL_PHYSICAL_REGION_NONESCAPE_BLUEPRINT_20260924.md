# G1-2 literal physical-region nonescape blueprint (2026-09-24)

Status: **implemented and focused-replayed; integration pending.**

## Problem

The affine canonical route asks for uniform containment in the literal source
chosen by Mathlib's strict inverse-function constructor.  The current API
exposes that source as a `Classical.choose` witness.  Constant affine
derivatives prove the chart formula but do not identify that chosen set or
make it translation-natural.

The analytic complement argument itself needs much less: one named physical
region and one positive residual level whose sublevel is contained in that
same region.  This atom factors out exactly that implication, without calling
the supplied region canonical.

## Lean target

For an arbitrary `NSRSFibreSkeleton data`, literal set `region`, and real
`level`, define

```lean
HasLiteralNearLevelNonescapeAt data region level :=
  0 < level ∧ ∀ x, ‖data.residual x‖ < level → x ∈ region
```

and prove, on the unchanged `region`:

1. a forgetful adapter from the existing canonical condition to this literal
   interface, preserving its exact chosen level and region;
2. the residual norm and squared-residual barriers outside `region`;
3. the pointwise residual-Gaussian exponential bound;
4. the corresponding set-integral bound under any probability prior;
5. decay of that complement integral after every fixed finite power
   rescaling.

Instantiate this interface with the existing affine unit tube

```lean
affineExplicitPhysicalTube 1 =
  ⋃ q : affineSheetPlaneStratum (), Metric.ball (q : Plane) 1
```

at level `1 / sqrt 2`.  Prove the tube is open/Borel and contains the literal
affine zero fibre before applying the generic middleware.

## Retirement and failure rules

- **Failed inference:** affine formula equality, constant derivative, and
  base-point membership do not determine equality or translation naturality
  of selected strict-IFT sources.  The checked two-source identity model is a
  counterexample to that inference.
- **Retired affine publication route:** do not spend the affine model-specific
  proof path trying to identify or transport the opaque chosen source.  Use
  the explicit global chart/region route whose objects are definitionally
  named and already have exact COV data.
- **Not disproved:** `HasAffineSelectedSourceBallTransport` may happen to hold
  for the current implementation.  It remains an honest conditional premise,
  not a proved or refuted theorem.
- **Generic canonical framework retained:** general NSR-S theorems may still
  consume `HasCanonicalNearLevelNonescape` conditionally.  This affine
  retirement does not retire that generic theorem class.

## Promotion boundary

The atom closes only literal-region residual suppression.  It does not
produce a reciprocal-grid cell, selected-source containment, canonical
allocation, canonical `sliceCharge`, local determinant comparison, coarea,
posterior normalization, or general NSR-S theorem.
