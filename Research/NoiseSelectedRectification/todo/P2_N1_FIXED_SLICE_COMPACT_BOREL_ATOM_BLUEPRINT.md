# N1 fixed-slice compact/Borel atom

## Claim

For a continuous fixed-slice parametrisation `f : E → F` between finite
dimensional real normed spaces and a radius `r ≥ 0`, the image of the closed
ball `closedBall c r` is compact and hence Borel.

## Why this is an N1 atom

The injective fixed-slice area formula is applied on compact Borel slices. The
Lean chart work already supplies continuity and the positive radius; this atom
supplies only the domain/image regularity needed to instantiate the external
area formula.

## Falsification boundary

The result does not assert injectivity, a Hausdorff density, a coarea formula,
or any reciprocal normal-Gram identity. Those remain separate analytic gates.

## Kernel evidence

`P2N1FixedSliceCompactBorelAtom.lean` proves both the nonnegative-radius and
positive-radius variants and prints their kernel axiom dependencies.
