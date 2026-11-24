# R2 moving product-slab actual Gaussian COV evidence

Status: `passed` (local finite-noise identity only).

Module: `R2MovingProductSlabGaussianCOV.lean`.

For every literal clean-stratum point and compatible Gaussian prior, the
module proves that there are positive tangent and noise radii such that every
positive sufficiently small `epsilon` has the exact identity

```text
integral_{Xi(C_epsilon)} likelihood d mu
  = integral_{D Phi_x^-1(C_epsilon)}
      |det D(Xi o D Phi_x)| density(Xi o D Phi_x) likelihood(Xi o D Phi_x) dw,
```

where `C_epsilon` is precisely the `WithLp.toLp` image of the product of the
normal `epsilon` closed ball and the fixed tangent closed ball.  The physical
image is Borel and the same local inverse is used on both sides.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/R2MovingProductSlabGaussianCOV.lean
```

The theorem retains the live determinant-density factor.  It does not yet
derive a `c * epsilon^normalRank` lower bound for this exact moving image:
that final comparison must identify the `WithLp` COV preimage with the
product-coordinate preimage consumed by `R2MovingNormalSlabProductVolume`,
then apply the common density/Jacobian and likelihood floors pointwise.
