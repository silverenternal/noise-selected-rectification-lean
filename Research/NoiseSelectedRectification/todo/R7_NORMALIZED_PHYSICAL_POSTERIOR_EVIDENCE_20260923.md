# R7 normalized physical posterior evidence (2026-09-23)

**Status:** passed, kernel checked.

The registered module defines

```lean
scalarPhysicalPosteriorDensity L beta z :=
  scalarPhysicalRawDensity L beta z / scalarPhysicalIteratedNormalizer L beta
```

and proves:

```lean
integral_scalarPhysicalPosteriorDensity_eq_one
scalarPhysicalPosteriorDensity_nonneg
```

The unit-mass proof is exact: `integral_div`, the checked physical Fubini
identity, and strict normalizer positivity reduce it to `K / K = 1`. Thus this
is a concrete probability density against the literal product-Lebesgue
reference, not merely a formal normalization expression.

This does not prove that its `scalarPhysicalCoordinate` pushforward has the
branch/sign/common-reference density needed by R7's coordinate-TV bridge.
The zero branch and full nonlinear Radon--Nikodym/Jacobian accounting remain
open.
