# N1 affine canonical boundary volume-null bridge blueprint (2026-09-26)

## Target

Discharge the boundary-null premise needed by the measure-aware
relative-interior candidate-cover adapter when the caller measure is ambient
two-dimensional Lebesgue volume.

## Atomic route

1. Use the literal affine global product coordinate and its
   measure-preserving inverse.
2. Compute the inverse image of the affine zero fibre as
   `{0} ×ˢ univ` in the literal product coordinate.
3. Apply `Measure.volume_eq_prod` and `Measure.prod_prod`; the singleton
   factor has zero volume.
4. Every canonical boundary remainder is definitionally intersected with the
   zero fibre, so monotonicity gives ambient volume zero.

## Boundary

This discharges nullity for ambient volume only.  It does not identify the
one-dimensional `H¹` boundary-null statement with a two-dimensional tube
measure, nor does it produce the measurable core cross-image local COV payload
needed by the live selected atlas.
