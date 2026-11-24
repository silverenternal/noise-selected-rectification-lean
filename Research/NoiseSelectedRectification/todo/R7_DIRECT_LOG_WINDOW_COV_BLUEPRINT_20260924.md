# R7 direct logarithmic window CoV blueprint (2026-09-24)

## Atomic target

For `A,c > 0`, transport the existing positive square-coordinate target on
`Ioc 0 (exp (A*c)-1)` through `t ↦ log(1+t)/A` to its explicit density on
`Ioc 0 c`:

```text
map escapeScalar (target (Ioc 0 (unescapeScalar A c)))
  = (volume.withDensity scalarEscapeSquareLogDensity A).restrict (Ioc 0 c).
```

## Preconditions and proof path

Use the inverse `unescapeScalar y = exp(A*y)-1`, its positive derivative
`A exp(A*y)`, strict monotonicity, and Mathlib's one-dimensional monotone
Jacobian integral theorem.  Multiply that inverse Jacobian by the already
named square density `1/(2 sqrt t)`.

## Failure gate

This atom starts from `target`, not from the actual raw square source.  It
does not prove the origin-touching square pushforward equality, the two-sign
tag assembly, `R7PositiveWindowTransport.local_eq`, global escape COV, TV, or
`L1` convergence.  Any such conclusion needs those exact bridges separately.
