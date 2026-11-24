# R7 normalized finite three-piece tagged-square transport evidence (2026-09-23)

## Scope

`R7NormalizedThreePieceTaggedSquareTransport20260923.lean` proves the exact
finite transport obtained by scaling the already certified raw three-piece
identity with the checked global physical normalizer.  For a Borel normal
window `J` and real `0 < a ≤ b`, it proves:

```lean
Measure.map squareSignJointMap
  (Measure.map (r7NormalSkewMap L beta)
    ((scalarPhysicalPosteriorMeasure L beta).restrict
      (r7SourceThreePieceSquarePreimage L beta J a b))) =
  r7PhysicalNormalizerInv L beta •
    (Measure.map tagPosJointMap (r7TargetSquareCoordinateBranch L beta J a b) +
      Measure.map tagNegJointMap (r7TargetSquareCoordinateBranch L beta J a b))
```

The source remains the exact physical posterior restriction to the Borel
normal-window and finite positive/negative/zero square-window preimage.
The target is exactly the two established finite tagged branch measures, with
the same verified ENNReal reciprocal normalizer on both branches.

## Proof basis

The Lean proof rewrites the posterior as
`r7PhysicalNormalizerInv • scalarPhysicalRawMeasure`, then uses
`Measure.restrict_smul` and `Measure.map_smul` twice before applying
`map_squareSignJointMap_map_r7RawThreePieceSquarePreimage_eq_twoTaggedBranches`.
Thus the zero fibre is still eliminated only through the existing raw
three-piece theorem; this atom introduces no new nullity assumption.

## Boundary

This is a normalized **finite** three-piece identity.  It neither takes an
annular or normal-window exhaustion nor identifies a full unbounded
square/sign pushforward.  It makes no tail, total-variation, publication, or
priority assertion.

## Focused verification

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/R7NormalizedThreePieceTaggedSquareTransport20260923.lean
```

The command passed on 2026-09-23.  The printed theorem depends only on Lean
standard axioms `propext`, `Classical.choice`, and `Quot.sound`; its report
contains neither `sorryAx` nor a project-specific proof axiom.  This module is
intentionally unregistered pending integration replay.
