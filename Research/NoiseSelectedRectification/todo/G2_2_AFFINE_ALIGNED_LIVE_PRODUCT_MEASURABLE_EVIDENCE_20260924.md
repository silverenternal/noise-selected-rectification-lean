# Affine aligned live-product measurability evidence (2026-09-24)

## Artifact

`Research/NoiseSelectedRectification/G2_2AffineAlignedLiveProductMeasurable20260924.lean`

## Claims checked

* fixed complement value of the actual strict local inverse;
* global measurability of that same inverse;
* global measurability of the literal live inverse-COV density;
* global measurability of the exact frozen-Haar pulled product density.

## Focused replay

Command:

```text
lake env lean Research/NoiseSelectedRectification/G2_2AffineAlignedLiveProductMeasurable20260924.lean
```

Result: passed on 2026-09-24.

All printed declarations use only:

```text
propext
Classical.choice
Quot.sound
```

No `sorry`, `admit`, or `sorryAx` occurs in the source.  The global result is
valid for every aligned cell; the half-radius determinant refinement is not
needed for measurability.
