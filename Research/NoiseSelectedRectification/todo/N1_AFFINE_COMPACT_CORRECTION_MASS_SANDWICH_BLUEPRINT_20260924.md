# N1 compact correction mass sandwich blueprint (2026-09-24)

## Topological audit

`P.cell` is the preimage of an open coordinate square and is not itself
presented as compact. Continuous positivity on that open set alone would not
give a positive infimum.

Here the correction is globally continuous. The cell lies inside the image
under the continuous global affine-coordinate inverse of the corresponding
closed coordinate square. This gives a literal compact closed hull containing
the whole original cell, without shrinking or changing its centre/radius.

## Bounds

On the compact nonempty hull, the real correction attains a positive minimum
and has a finite norm bound. Restriction gives constants `0 < m` and `M` on
the exact open `P.cell`.

## Mass transport

Use the checked pointwise equality

```text
correction * translatedRawWeight = alignedPhysicalWeight
```

and monotonicity of `lintegral` to prove

```text
m * rawCellMass <= alignedPhysicalCellMass <= M * rawCellMass.
```

This is also the corrected explicit local mass by the registered correction
identity. An exact live selected COV equality may rewrite the middle term to
the live local mass; no such COV is assumed in the compact-bound atom itself.
