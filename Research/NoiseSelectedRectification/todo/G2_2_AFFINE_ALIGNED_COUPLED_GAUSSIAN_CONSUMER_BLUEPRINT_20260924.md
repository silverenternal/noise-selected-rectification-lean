# G2-2 affine aligned coupled Gaussian consumer blueprint (2026-09-24)

## Exact objective

On one literal `AffineAlignedFirstNormalTubeCell P`, compose the already
proved physical inverse-COV consumer with:

1. the literal projection `alignedNormalWindow P`;
2. the direct cylinder certificate for `P.cell`;
3. the coupled-envelope certificate for the live pulled density;
4. the finite integral bound for that same envelope on that same projection.

The output is the physical Gaussian mass bound by the finite projected
coupled normal constant times the canonical slice charge at `(i,k)=(0,0)`.

## Premises deliberately retained

- the four local inverse-COV analytic inputs (physical integrability,
  coordinate integrability, coordinate-cell measurability, and pulled-product
  measurability);
- the local inverse agreement/C1 window inputs until the separate C1
  refinement module is connected;
- one pointwise comparison of the exact live pulled density with the literal
  `affineCoupledDensity` on the exact projected product domain.

No raw/global density is substituted for the live inverse-COV density.

## Semantic checks

- Cell, centre, derivative equivalence, normal projection, base footprint,
  density, measures, and indices must be definitionally the same at every
  handoff.
- The projected normal window is not identified with the auxiliary ball.
- The coupled envelope is transported to the projected window only through
  the separately proved zero-centre and envelope-equality handoff.

## Validation

Run a focused Lean replay, print the final theorem's axioms, add an independent
semantic audit and evidence record, then register only after the focused replay
passes.
