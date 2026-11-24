# R4 display-(13) right-halfline weighted-majorant blueprint

Date: 2026-09-24

## Scope

For `0 < L`, `L / 2 ≤ y`, and real `α`, put
`d_L(y) = min(|y|, |y-L|)`.  The right midpoint halfline has the literal
nearest-contact identity

```text
d_L(y) = |y-L|.
```

Multiplying the already registered order-sensitive right kernel inequality by
the nonnegative factor `|y-L|^α` gives

```text
d_L(y)^α h m n L y
  ≤ |y-L|^α exp(-((y-L)^(2n) (L/2)^(2m))/2).
```

The right displacement retains order `n`; reflection has exchanged the frozen
remote-contact order to `m`.  The formal exponent is `Real.rpow`, so this
statement directly has the manuscript's real Hölder exponent and needs no
extra restriction such as `0 < α ≤ 1` at this point.

## Boundary

This is a pointwise scalar inequality only.  It establishes no measurability,
substitution, Jacobian, integrability, restricted integral, moment estimate,
normalizer lower bound, display (13), display (14), or probability claim.
