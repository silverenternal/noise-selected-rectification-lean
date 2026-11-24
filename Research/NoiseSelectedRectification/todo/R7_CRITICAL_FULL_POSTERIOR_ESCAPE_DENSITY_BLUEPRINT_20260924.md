# R7 critical full-posterior escape density — blueprint

**Stage:** 02 coordinate/reference bridge.  
**Status:** passed as an exact full-posterior density representation; it is not a uniform-limit result.

## Exact checked statement

For every `L`, `beta`, and `A > 0`, the literal physical posterior, pushed by
`r7PhysicalToTaggedMap` and then by `escapeProjected A`, is

```lean
(escapePositiveReference.withDensity (escapeSquareLogDensity A)).withDensity
  (escapeInverseDensity A (taggedNormalMarginal (D L beta)))
```

For a supplied nonnegative critical-root sequence, the same equality holds at
`A = criticalManuscriptEscapeScale (T (n + 1)) = log (1 + T (n + 1))`.

## Proof path

1. `map_r7PhysicalToTagged_posterior_eq_normalizedFullTaggedTarget` maps the
   literal full physical posterior to the normalized full tagged law.
2. `escapeProjected_normalizedFullTagged_eq_escapeInverseDensity` performs
   Fubini over the normal coordinate and the checked a.e. inverse escape CoV.
3. `criticalManuscriptEscapeScale_pos_succ` supplies the positivity required
   by that CoV at the hand-written manuscript scale.

## Uniform-target obstruction

The resulting density is `escapeInverseDensity A (taggedNormalMarginal D)`
against the moving weighted reference
`escapePositiveReference.withDensity (escapeSquareLogDensity A)`.  No current
theorem gives its pointwise, a.e., or `L¹` convergence to a density of
`Unif Bool × Unif (0,1)`.  The registered convergence theorem controls this
full density only against the separately normalized selected-head candidate
`Q`; it cannot be composed with a hypothetical `Q`-to-uniform limit because
no such theorem is registered.  Consequently neither the manuscript's
uniform statement nor its Scheffé/TV step follows.
