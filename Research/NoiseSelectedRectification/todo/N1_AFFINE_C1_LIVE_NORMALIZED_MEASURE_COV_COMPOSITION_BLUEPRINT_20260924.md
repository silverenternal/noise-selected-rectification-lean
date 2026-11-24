# N1 affine C1 live normalized measure-COV composition blueprint (2026-09-24)

## Target

Starting from one `AffineC1AlignedFirstNormalTubeCell Q`, produce one
half-radius refinement `Q'` with the same allocation package and prove on
that exact `Q'.P` both:

- `HasAffineAlignedMeasurableSubsetCOV Q'.P prior epsilon`;
- the normalized corrected-physical pushforward equals the normalized live
  selected measure.

The target assumes `0 < epsilon`.  It is an equality of algebraically
normalized finite-measure expressions; probability status is not asserted.

## Atomic producers

1. `exists_halfRadius_compactSandwich` returns `Q'` and compact sandwich `S`.
2. `Q'.inverseCOV_window` returns all four inverse-window facts.
3. Physical and coordinate integrability come from the C1 integrability
   middleware, using `S` for the coordinate premise.
4. Coordinate-cell and live-product-density measurability are unconditional
   registered producers.
5. `measurable_affineAlignedPhysicalToSelectedProduct` supplies global
   measurability of the literal selected map.
6. `hasSubsetCOV_and_map_normalized_correctedExplicit_eq_liveSelected`
   consumes those facts without replacing the cell, centre, map, density,
   reference measure, or index.

## Exit condition

Focused Lean replay succeeds with standard axioms, followed by build-root and
trusted-boundary registration and serial replay.
