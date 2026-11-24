# R7 fixed-matrix transformed-density identity (2026-09-19)

`R7FixedMatrixTransformedDensityIdentity20260919.lean` proves three exact
finite-dimensional atoms for square matrices on `Fin q`:

* `gramEnergy_mul_eq` identifies the Gram energy of `A * B` with the energy
  of `A` evaluated at `B.mulVec x`;
* `transformedGaussianDensity_mul_eq` lifts this identity pointwise to the
  unnormalised Gaussian density at every real scale `s`;
* `weightedTransformedGaussianDensity_mul_eq` combines the density identity
  with multiplicativity of inverse absolute determinant weights under the
  explicit hypotheses `A.det ≠ 0` and `B.det ≠ 0`.

Focused replay:

```text
lake env lean Research/NoiseSelectedRectification/R7FixedMatrixTransformedDensityIdentity20260919.lean
```

The replay passes.  `#print axioms` for all three declarations reports only
`propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx`.

This is a pointwise algebraic composition result.  It does not assert a
measure-theoretic Jacobian/change-of-variables theorem, moving-matrix
asymptotics, posterior convergence, TV convergence, or an unconditional
NSR-S conclusion.  R7 therefore remains `priority_unverified`.
