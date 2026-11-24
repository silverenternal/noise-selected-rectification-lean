# R7 physical raw finite three-piece tagged-square reassembly evidence (2026-09-23)

## Scope

`R7PhysicalRawThreePieceReassembly20260923.lean` proves a finite-window
composition for the literal `scalarPhysicalRawMeasure`.  Let `J` be Borel and
let `0 < a ≤ b`.  The source is restricted to the exact normal-skew preimage
of the declared positive/negative/zero target square window:

```lean
r7SourceThreePieceSquarePreimage L beta J a b =
  r7SourceNormalWindow L beta J ∩
    r7NormalSkewMap L beta ⁻¹' r7ThreePieceSquareWindow a b
```

The checked theorem
`map_squareSignJointMap_map_r7RawThreePieceSquarePreimage_eq_twoTaggedBranches`
then states that normal-skew transport followed by `squareSignJointMap` equals
the sum of the two tagged finite square-coordinate branch measures.

## Checked dependencies and boundary

The proof composes:

1. `map_r7RawNormalWindow_eq_targetJointDensity`, the literal raw physical
   normal-window COV;
2. `Measure.restrict_map` for the exact Borel target three-piece window; and
3. `map_r7TargetJointDensity_restrict_threePiece_eq_twoTaggedBranches`, whose
   third branch is removed only through the established target-density
   zero-fibre nullity fact.

It retains `J`, `a`, and `b` explicitly and proves finiteness of the physical
source restriction.  It does **not** identify an unrestricted square/sign law,
normalize a posterior, take a window exhaustion, establish a tail bound, prove
TV convergence, or make a publication/priority claim.

## Reproduction

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/R7PhysicalRawThreePieceReassembly20260923.lean
```

This focused command passed on 2026-09-23.  The two printed declarations use
only Lean's standard `propext`, `Classical.choice`, and `Quot.sound` axioms;
there is no `sorry` or project-specific proof axiom in their reports.

Registration replay passed at 9,688 jobs; trusted boundary checked 13,503
declarations; coverage was 531 cited / 1,038 local / 0 missing / 0 uncovered.
Snapshot `NSR_AUDIT_COVERAGE_SNAPSHOT_20260923_three_piece.json` SHA-256:
`5701c4aafcc98485ada28e1ba1870f921ee6164138dfef6a000c66f9b2aee219`.
