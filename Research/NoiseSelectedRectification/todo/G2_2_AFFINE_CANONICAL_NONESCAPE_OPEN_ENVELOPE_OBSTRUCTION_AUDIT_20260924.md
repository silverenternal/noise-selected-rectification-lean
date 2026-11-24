# G2-2 affine canonical nonescape open-envelope semantic audit (2026-09-24)

## Literal objects

The checked countermodel uses `CounterPlane = Real x Real`, the literal
affine residual `affineCounterResidual (s,v) = v`, and

```text
shrinkingAffineOpenEnvelope = {(s,v) | |v| * (|s| + 1) < 1}.
```

The residual is the same displayed formula as the project's affine-sheet
calibration.  The envelope is a new countermodel object.  It is not equated
with `canonicalPhysicalRegion affineSheetNSRSSkeleton ...`.

## Quantifier audit

The Lean theorem proves all of the following simultaneously:

* the envelope is open;
* it contains every point of the complete horizontal zero fibre;
* each zero-fibre point has its own positive centred ball in the envelope;
* there is no single positive residual level whose full horizontal strip is
  contained in the envelope.

The third item has quantifiers `forall s, exists r_s`; the refuted fourth
item has `exists level, forall p`.  No compactness or choice argument changes
their order.

## Consequence for the actual gate

This countermodel rules out deriving affine canonical near-level nonescape
from the currently exported facts of openness, zero-fibre coverage, and
pointwise selected-source balls alone.  It does not prove that Mathlib's
particular opaque strict-IFT source choice shrinks, and it does not prove the
actual `HasCanonicalNearLevelNonescape` proposition false.

The actual gate can still close through either:

1. one fixed positive ball contained in every literal selected source, with
   the remaining uniform COV fields; or
2. a direct proof that the literal canonical physical region contains a
   uniform residual strip.

Thus the result is an exact obstruction to an inference, not a replacement
for or falsification of the repository's canonical region.
