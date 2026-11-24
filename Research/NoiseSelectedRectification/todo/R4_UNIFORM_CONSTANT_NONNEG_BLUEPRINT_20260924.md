# R4 uniform-constant nonnegativity — blueprint

## Lean-facing statement

For every natural `m,n` and real `α`, prove nonnegativity of the two named
fixed constants from the R4 positive-separation assembly and of their maximum:

```lean
0 ≤ compactPositiveUniformConstant m n α
0 ≤ largePositiveUniformConstant m n α
0 ≤ max (compactPositiveUniformConstant m n α)
    (largePositiveUniformConstant m n α)
```

The results are deliberately stated without `α ≥ 0`: signs of the explicit
`rpow` factors and exponential factors hold for every real exponent. Every
later consumer may retain its stronger analytic hypotheses.

## Exact predecessors

* `compactHFloor_pos`;
* the literal definitions of the three compact-envelope pieces;
* `leftProfileConstant_nonneg`, `rightProfileConstant_nonneg`;
* `leftRootConstant_pos`, `rightRootConstant_pos`.

## Atomic argument

Show each indicator piece of `compactEnvelope` is nonnegative pointwise,
integrate it, and divide by the positive compact floor. Divide each
nonnegative full-line profile integral by its positive root coefficient, add,
and apply `le_max_of_le_left`.

## Failure gate and scope

Retire the atom if a named constant has a different denominator, a sign-changing
integrand, or a nonpositive root/floor coefficient. This establishes only
scalar signs; it proves no moment bound, margin, normalization, density,
setwise TV, asymptotic, priority, or manuscript claim.
