# Core-Annulus Numerator Tail

## Certified statement

`GaussianFirstMomentAnnulus.lean` and
`RadialTwistCoreAnnulusNumerator.lean` prove the fixed-parameter quantitative
estimate for the nonlocal-core numerator atom exposed by
`RadialTwistLocalCoreNumerator.lean`.  For a strict core-interior
source point `x0`, positive OU noise `c`, and `t < 1`, the source region

```text
radialCore \ localBox x0 (1 - t) R
```

is exactly the named nonlocal remainder domain.  The contracted interpolation
map has a positive lower-Lipschitz factor on this core.  After the change of
variables `xi = (y - x0) / (1 - t)`, the Bochner integrand is bounded by an
explicit Gaussian first-moment weight

```text
exp (-a * |xi|^2) * (A * ||xi|| + B),
```

whose integral outside `xiBox R` tends to zero as `R -> infinity`.

The formal relative estimate divides this remainder by the **actual core
posterior denominator**.  Its denominator lower bound uses an independent,
fixed inner radius `r0`; the numerator may use a larger cutoff `R`.  This is
essential: reusing a growing `R` in the crude local denominator bound would
make that lower bound decay and would not prove quotient convergence.

## Correct endpoint scale

The apparent `1 / (1 - t)` loss from a global velocity majorant is not the
right local scale.  In two dimensions, the kernel height `(1 - t)^-2` cancels
the Jacobian `(1 - t)^2`, while
`T(y) - T(x0) = O((1 - t) ||xi||)`.  A terminal schedule must therefore choose
`R = R(t)` with

```text
R(t) -> infinity,        (1 - t) * R(t) -> 0
```

or, more precisely, keep `(1 - t)R(t)` below the certified core-interior safe
radius.  `TerminalTwoScaleSchedule.lean` certifies the explicit choice
`R(epsilon)=epsilon^(-1/2)`, and `VariableGaussianAnnulusSchedule.lean` supplies
the reusable variable-exponent comparison.  `RadialTwistCoreAnnulusSchedule.lean`
proves that this chart is eventually safe, uniformly bounds the varying
exponent below by `(1-18*alpha)^2/(16*c)`, controls the fixed-radius denominator
inverse, and concludes that the actual normalized nonlocal-core remainder
tends to zero at the contracted centre.

## Deliberate boundary

The core-annulus result does **not** itself control the outside-core numerator;
that independent fixed-centre branch is now closed by
`RadialTwistGlobalOutsideNumerator.lean`.  Neither result proves convergence
along reached rectification characteristics or establishes the full posterior
quotient.  Those remain separate gates.  The proofs use only Mathlib
foundations; `#print axioms` reports no project axiom, `sorry`, or opaque
analytic shortcut.
