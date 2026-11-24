# Evidence: R2 moving normal-slab product-volume atom

`R2MovingNormalSlabProductVolume.lean` proves
`exists_movingNormalSlab_gaussianIntegral_ge_noise_pow`.

For any finite-dimensional continuous linear equivalence
`e : E ≃L[R] A x T`, a fixed positive tangent closed ball, and the
normal closed ball of radius `epsilon`, the transported Gaussian integral has
a strictly positive lower bound of order
`epsilon ^ finrank(R, A)`.  The proof uses the actual Haar scalar factor of
`volume.map e`, Fubini on the product ball, and the exact finite-dimensional
normal-ball volume formula.

Lean check:

```text
lake env lean Research/NoiseSelectedRectification/R2MovingNormalSlabProductVolume.lean
```

The check passed with only `propext`, `Classical.choice`, and `Quot.sound`.

This proves the missing product-volume calculation for the ambient derivative
coordinates.  It does **not** identify the transported moving rectangle with
a subset of the common nonlinear inverse COV cell, nor does it prove
measurability/COV transport for its `Xi` image.  Those are the remaining
R2 moving-slab assembly obligations.
