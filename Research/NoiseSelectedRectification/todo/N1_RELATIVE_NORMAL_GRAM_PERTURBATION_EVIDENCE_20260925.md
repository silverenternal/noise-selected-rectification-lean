# N1 relative normal-Gram perturbation evidence (2026-09-25)

Scope: second-stage N1/G2 only.

## Kernel-checked artifacts

- `N1RelativeNormalGramPerturbation20260925.lean`
  - factors a map through the closed range of an injective comparison map;
  - proves a rectangular `normalGramFactor` comparison from a relative
    pointwise norm bound, allowing different codomains;
  - proves the common coercive-reference `2 ^ dim` perturbation atom;
  - proves that the two literal full product-coordinate differentials in one
    strengthened ball differ by at most one Cramer scale;
  - concludes
    `normalGramFactor C0 ≤ 5 ^ ambientDim * normalGramFactor C`.
- `N1EnergySafeRelativeGramImprovement20260925.lean`
  - instantiates the literal comparison in the energy-safe finite-noise
    multiplier;
  - replaces `(M / (sigma / 4)) ^ ambientDim * exp 2` by
    `5 ^ ambientDim * exp 2`, eliminating the centre derivative-norm powers
    from this relative full-coordinate factor.

Focused verification:

```text
lake env lean -o \
  .lake/build/lib/lean/Research/NoiseSelectedRectification/N1RelativeNormalGramPerturbation20260925.olean \
  Research/NoiseSelectedRectification/N1RelativeNormalGramPerturbation20260925.lean
lake env lean \
  Research/NoiseSelectedRectification/N1EnergySafeRelativeGramImprovement20260925.lean
```

Both commands exited successfully. Every printed theorem depends only on
`propext`, `Classical.choice`, and `Quot.sound`; none depends on `sorryAx`.

## Deliberate boundary

This closes the `M`-dependent full product-coordinate relative multiplier.
It does not by itself eliminate the separate absolute moving-canonical-normal
upper bound in `integratedFiniteNoiseFactor`.  That second factor needs a
typed forward/residual normal-inverse comparison (or an equivalent exact
Jacobian cancellation) and remains a separate task.
