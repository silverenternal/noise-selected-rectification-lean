# N1 same-cell Euclidean inverse measurability — evidence (2026-09-24)

## 00 — scope

The proved atom is restricted-volume strong a.e. measurability of the strict
Euclidean inverse on one compact Borel COV cell.  It is not an integrability
or rescaling statement.

## 01 — source

`P2N1EuclideanInverseMeasurability.lean` proves
`exists_compact_owned_euclideanLocalInverse_aestronglyMeasurableCell`.
It destructures the same witness supplied by
`P2NSRSEuclideanInverseCOV.exists_compact_owned_euclideanLocalInverseCOVCell`
and derives the final clause by
`hlip.continuousOn.aestronglyMeasurable hmeas`.

## 02 — kernel and trust checks

Run from repository root:

```text
lake env lean Research/NoiseSelectedRectification/P2N1EuclideanInverseMeasurability.lean
lake build FlowAArchitectureProofs
lake env lean scripts/NSRTrustedBoundary.lean
bash scripts/check_nsr_trusted_boundary.sh
```

The focused check and registered `FlowAArchitectureProofs` build both passed;
the latter completed 9,877 targets.  The focused axiom print lists only
`propext`, `Classical.choice`, and `Quot.sound` for the exported theorem.
The independent trusted-boundary replay also passed and traversed 14,911
`VPSP` declarations.  Its script reported no `sorry`, custom axiom, or
`opaque` source, and accepted only standard Lean foundations in printed axiom
reports.

## 03 — remaining boundary

A later consumer still must provide an actual density and prove its
integrability or domination on this cell, as well as every normal-rescaling,
Jacobian, Fubini, fixed-level area, and `G_q` bridge it needs.
