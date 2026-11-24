# G2-2 aligned canonical-child tangent-ball charge audit — 2026-09-23

## Checked statement

`G2_2AlignedCanonicalChildTangentBallCharge20260923.lean` is registered in both `FlowAArchitectureProofs` source lists and `scripts/NSRTrustedBoundary.lean`. Its theorem `exists_alignedCanonicalChild_tangentBall_positive_sliceCharge` returns a strictly positive local intrinsic-density constant `c` and a relative fixed-normal-rank neighbourhood `U`. If a tangent cell meets all explicit premises below, it proves both

```text
c · H^n(actualZeroSlice '' tangentCell) ≤ sliceCharge q ... k
0 < sliceCharge q ... k.
```

The premises retained literally are: (1) a positive-radius tangent ball in `tangentCell`; (2) measurable normal-Gram factor and its positive floor `c` on that cell; (3) exact image alignment with `cell ∩ canonicalAllocatedCell k ∩ zeroFibre`; (4) image containment in `U`; (5) matching anchor/allocation intrinsic dimension; and (6) the exact normal-Gram area formula for that image.

The proof composes the local `G_q` floor, tangent-ball positive-area theorem, and literal canonical area-to-charge lower bound. Its axiom report has only `propext`, `Classical.choice`, and `Quot.sound`.

## Semantic boundary

It does not derive canonical-child alignment from local inverse continuity. `G2_2ActualSliceTangentBallOccupancy20260923` only places a positive tangent ball in the preimage of an ambient ball and `zeroFibre`; it does not place that ball in a canonical disjointification child. Exact alignment, tangent-ball occupancy in that image, relative-floor containment, normal-Gram floor, and area identity all remain caller hypotheses.

The least-index own-trace countermodel still excludes deriving a universal same-cell charge comparison from Borel allocation or local ownership. Therefore this result establishes no NSR-S-wide positive slice charge, physical mass bound, normal-tube estimate, tail bound, or manuscript claim. G2-2 remains `in_progress`.

## Focused verification

```sh
lake env lean Research/NoiseSelectedRectification/G2_2AlignedCanonicalChildTangentBallCharge20260923.lean
lake build Research.NoiseSelectedRectification.G2_2AlignedCanonicalChildTangentBallCharge20260923
lake env lean scripts/NSRTrustedBoundary.lean
rg -n '\\bsorry\\b|sorryAx' Research/NoiseSelectedRectification/G2_2AlignedCanonicalChildTangentBallCharge20260923.lean
```

This record claims focused checks only, not a global FlowA replay, source-boundary check, or coverage snapshot.
