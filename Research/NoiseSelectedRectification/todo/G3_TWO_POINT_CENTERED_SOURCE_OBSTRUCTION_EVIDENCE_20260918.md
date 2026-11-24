# G3-2 two-point centered-source obstruction (2026-09-18)

`P3TwoPointCenteredSourceObstruction20260918.lean` gives an explicit
finite-support source model.  At the reference time both atoms have energy
`1`; the first energy derivative is `1`, the second is `0`; and the bounded
observable has values `0,1`.  The likelihood weight on both atoms is

```text
w(ε) = exp(-1/(2 ε²)).
```

The normalized centered source evaluates exactly to

```text
((0-1/2) * (w(ε) * (-1/(2 ε²))) + (1-1/2)*0) / (w(ε)+w(ε))
  = 1/(8 ε²).
```

The Lean theorem `centeredSourceExpression_eq_value` proves this identity for
every nonzero `ε`; `no_uniform_real_bound` proves that its values at
`ε=(n+1)⁻¹` admit no finite real uniform bound.  The declarations use only
Lean's standard classical/propositional axioms and contain no `sorryAx`.

This is an object-level obstruction, stronger than the pointwise envelope
alone: finite support, nonnegative energy, bounded energy derivative and a
bounded observable still do not imply a noise-independent source majorant.
It does not claim that the actual NSR-S source diverges, because the model is
not an NSR-S allocation instance.  G3-2 therefore remains blocked pending a
genuine NSR-S cancellation, rescaling, or alternative uniform-integral
estimate.

Validation:

```sh
lake env lean Research/NoiseSelectedRectification/P3TwoPointCenteredSourceObstruction20260918.lean
```
