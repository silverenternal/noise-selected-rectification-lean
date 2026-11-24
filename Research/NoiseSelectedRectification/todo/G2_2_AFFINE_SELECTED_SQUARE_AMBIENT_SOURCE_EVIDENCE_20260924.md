# G2-2 selected-square ambient-source evidence (2026-09-24)

## Kernel-checked artifact

`G2_2AffineSelectedSquareAmbientSource20260924.lean` registers:

```lean
exists_affineSelected_ambientSquare_source_rawMass
```

For each fixed affine-sheet centre it existentially returns a positive square, containment of its ambient pullback in the actual strict-IFT selected source, and the frozen-product/raw-ambient `lintegral` equality for exactly that square. The source containment is obtained by the literal global inverse identity, not by treating the global chart as canonical.

## Focused verification

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/G2_2AffineSelectedSquareAmbientSource20260924.lean
```

The command passed on 2026-09-24. Its printed theorem uses only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`; it has no `sorryAx`. Registration is present in `lakefile.lean` and `scripts/NSRTrustedBoundary.lean`. The registered-tree build completed successfully (8,840 jobs); `lake env lean scripts/NSRTrustedBoundary.lean` checked 14,603 VPSP declarations; coverage was 544 cited / 1,180 closure / 0 missing / 0 uncovered. Snapshot `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_g2_selected_square_ambient_source.json` has SHA-256 `ad2d73b50bdee7bb208f61e5f46414a7f26c8c17966fc68cc16daf8487bf5fc6`.

## Claim boundary

This does not prove a canonical owned cell, derivative-kernel footprint, product-measure identification, frozen-to-live density identity, `sliceCharge` bound, tail, coarea, NSR-S, posterior, PDE, or OU conclusion.
