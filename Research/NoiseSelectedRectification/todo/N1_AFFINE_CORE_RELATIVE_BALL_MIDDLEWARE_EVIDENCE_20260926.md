# N1 affine core relative-ball middleware (2026-09-26)

## Verified result

`N1AffineCoreRelativeBallMiddleware20260926.lean` proves
`exists_pos_radius_ball_inter_zeroFibre_subset_relativeInteriorCore`. For every
point `x` of the literal affine relative-interior core, there is `r > 0` with
`Metric.ball x r ∩ zeroFibre ⊆ core`.

The proof unfolds the source-minus-closure definition, uses openness of the
canonical source and closedness of the finite previous-source closure, then
extracts a metric-ball basis element from `nhdsWithin`.

## Scope boundary

This is the strongest unconditional local geometry currently available. It
controls only the zero-fibre slice. It does **not** prove that an ambient
2-dimensional selected square/tube is contained in the core; that assertion
would require the zero fibre to contain the ambient square (or a separate
physical-to-fibre identification). The existing `coreCrossImage_eq_iUnion...`
therefore retains full-tube containment as a caller premise.

## Verification

- `lake build Research.NoiseSelectedRectification.N1AffineCoreRelativeBallMiddleware20260926`
- Trusted declaration uses only `propext`, `Classical.choice`, `Quot.sound`.
