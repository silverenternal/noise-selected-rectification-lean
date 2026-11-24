# G2-2 affine canonical-cell translation middleware semantic audit

## Literal-object audit

The module
`G2_2AffineCanonicalCellTranslationMiddleware20260924.lean` uses the same
objects as the blocked canonical-nonescape row:

| Role | Literal object retained |
|---|---|
| sheet | `affineSheetPlaneStratum ()` |
| translation | `affineSheetHorizontalTranslation` restricted to that subtype |
| certificate | `IsReciprocalGridCanonicalOwnedCOVCell affineSheetNSRSSkeleton ... () q n` |
| grid index | the same natural number `n` before and after translation |
| physical region | the region inside the existing `HasCanonicalNearLevelNonescape` target |
| closing bridge | `affineSheet_hasCanonicalNearLevelNonescape_of_uniform_grid` |

The new origin is `pairToPlane (0,0)` with a proof that it belongs to the
literal stratum.  The orbit theorem proves subtype equality, so the transported
certificate is rewritten to the exact caller point rather than compared to a
coordinate proxy.

## What the middleware proves

The generic canonical theorem already supplies one actual reciprocal-grid
certificate at the origin.  If the complete certificate is invariant under
horizontal translation at the same index, every sheet point receives that
same certificate.  This proves the required uniform-grid statement and then
the actual canonical nonescape predicate through the existing residual-capture
theorem.

This is stronger and more precise than assuming a common selected-source ball:
the transport premise retains every field of the canonical owned-COV
predicate, including actual selected-source containment, injectivity,
derivative, determinant, slice recognition and target-fibre ownership.

## Remaining producer

The new module does not prove
`HasAffineReciprocalGridCertificateTransport`.  The residual, derivative,
metric balls, and displayed coordinate formulas are already horizontally
equivariant, but the exact selected strict-IFT source is chosen through
`Classical.choose`.  Existing public declarations do not transport that set.

Thus the earliest remaining producer is now exactly one of:

1. prove the full certificate-transport predicate;
2. prove source translation for the actual selected chart and transport the
   remaining explicit certificate fields;
3. redesign the canonical consumer around an explicit global affine chart.

No open-envelope or shrinking-selector counterexample is repeated here.  The
new result is positive conditional middleware that converts a naturality
producer into the desired theorem.

