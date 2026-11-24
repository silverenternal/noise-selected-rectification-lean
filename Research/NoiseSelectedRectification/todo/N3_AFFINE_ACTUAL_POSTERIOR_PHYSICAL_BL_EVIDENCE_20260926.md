# Genuine affine posterior: physical bounded-Lipschitz limit (2026-09-26)

The exact full residual posterior for the registered affine skeleton converges,
for every unit bounded-Lipschitz observable on the ambient physical plane, to
the standard one-dimensional tangent Gaussian transported to the literal
horizontal zero fibre. The limit measure is named
`affineActualZeroFibreGaussianLaw`; it is a probability measure and gives the
actual zero fibre mass one.

Formal source:
`Research/NoiseSelectedRectification/N3AffineActualPosteriorPhysicalLaw20260926.lean`.
The final theorem is
`affineActualPosterior_boundedLipschitzConverges_zeroFibreGaussian`.

The proof uses the previously established **complete posterior** product
factorization. Its tangent marginal is exactly standard Gaussian for every
positive noise. The normal marginal is shown to be the literal residual-tail
pushforward, and its mass outside every fixed normal interval tends to zero.
For a unit bounded-Lipschitz test, the exact horizontal projection gives the
quantitative estimate

```text
absolute expectation error ≤ δ + 2 · posterior normal-tail mass beyond δ.
```

The error tends to zero by choosing δ arbitrarily small. The posterior is
normalized by the full ambient evidence throughout; no selected-cell sum is
silently used as its denominator. The newly proved promoted-complement limit
is compatible with this statement, but the affine product factorization gives
a shorter proof of the full physical law.

Focused check:

```text
lake env lean Research/NoiseSelectedRectification/N3AffineActualPosteriorPhysicalLaw20260926.lean
```

Passed. The final theorem's printed axioms are only `propext`,
`Classical.choice`, and `Quot.sound`. This is the registered rank-one affine
instance; it is not a general nonlinear NSR-S posterior theorem.
