# G2-2 affine canonical-cell translation middleware evidence (2026-09-24)

## Status

Focused kernel replay passed in the serialized Lean lane.

## New declarations

`G2_2AffineCanonicalCellTranslationMiddleware20260924.lean` adds:

- `affineSheetOrigin`;
- `affineSheetStratumTranslation`;
- `affineSheetStratumTranslation_origin`;
- `HasAffineReciprocalGridCertificateTransport`;
- `exists_uniform_reciprocalGridCertificate_of_transport`;
- `affineSheet_hasCanonicalNearLevelNonescape_of_certificateTransport`.

The last theorem has the actual target

```lean
HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
  affineSheetNSRSSkeleton_hasCleanStratumCompatibility
  affineSheetNSRSSkeleton_hasLocalStratumOwnership
```

and its only new premise is preservation of the complete actual reciprocal-grid
certificate under horizontal translations.

## Focused replay

```sh
lake env lean Research/NoiseSelectedRectification/G2_2AffineCanonicalCellTranslationMiddleware20260924.lean
```

Result: exit code `0`.  The three printed axiom reports contain exactly
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or project axiom
occurs.

Registration, total-ledger updates and full replay belong to the coordinating
integration step.
