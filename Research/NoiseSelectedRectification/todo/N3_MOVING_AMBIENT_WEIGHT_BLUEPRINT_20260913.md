# N3: continuous ambient weights on a fixed rescaled normal ball

The existing compact normal DCT accepts a weight fixed in normal coordinates.
An actual prior or observable is evaluated at `x + εu`, so that theorem does
not directly cover even the straight-normal pullback of an ambient weight.

For the literal skeleton, C2 forward map, stratum point, Taylor certificate,
fixed radius `M : ℝ`, and continuous ambient real weight `w`, prove

```
∫_[‖u‖≤M] rescaledNormalLikelihood ε u * w (x + εu)
  → ∫_[‖u‖≤M] linearNormalLikelihood u * w x.
```

Dependencies and proof atoms:

1. For `0 < ε ≤ 1`, all evaluation points lie in `closedBall x M`.
2. Continuity of w and compactness derive a single bound on that ball.
3. The real likelihood is between zero and one, so the same constant
   dominates the integrands on the finite-volume normal ball.
4. The existing literal Taylor normal limit and continuity of w give the
   pointwise limit. Apply filter DCT on that fixed normal ball.

Negative radii give an empty cell and require no extra hypothesis.
No uniform global bound on w is a hypothesis. This permits the actual smooth
prior and continuous tests locally, but is still a straight-normal calculation:
inverse-chart transport, its variable Jacobian, expanding normal regions, and
the countable physical allocation remain separate obligations. A moving or
merely measurable weight without the stated continuity cannot be substituted.
