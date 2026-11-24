# N1 affine normalized coordinate-law evidence (2026-09-24)

## Artifacts

- Blueprint: `N1_AFFINE_NORMALIZED_COORDINATE_LAW_BLUEPRINT_20260924.md`
- Lean: `N1AffineNormalizedCoordinateLaw20260924.lean`
- Audit: `N1_AFFINE_NORMALIZED_COORDINATE_LAW_SEMANTIC_AUDIT_20260924.md`

## Kernel-checked exports

1. Restricted exact COV for every measurable coordinate event.
2. The normalized coupled coordinate measure has total mass one and carries
   an `IsProbabilityMeasure` instance.
3. The exact global-chart pushforward of the normalized physical measure is
   that centre-independent coupled coordinate law.

Focused replay:

```text
lake env lean \
  Research/NoiseSelectedRectification/N1AffineNormalizedCoordinateLaw20260924.lean
```

Result: exit code `0`.  All printed declarations use only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.  The module is now
registered.  The aggregate build completed 9,991 jobs; the trusted source
scan passed, and the transitive audit checked 16,307 VPSP declarations.
