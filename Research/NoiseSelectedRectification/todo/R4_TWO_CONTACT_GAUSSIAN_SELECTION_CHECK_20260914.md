# R4 two-contact Gaussian selection check

Focused verification passed on 2026-09-14:

```text
lake env lean Research/NoiseSelectedRectification/P2TwoContactGaussianSelection.lean
```

The two exported theorems report only the project trust boundary:
`propext`, `Classical.choice`, and `Quot.sound`.

Established scoped conclusion:

```text
quarticCutoffEvidence(epsilon) / totalEvidence(epsilon) -> 1
```

as `epsilon -> 0+`, for the literal quadratic/quartic/exterior partition of
the explicit residual `x^2 (x - 1)^4` and fixed standard Gaussian prior.
This does not establish a universal NSR-S selection result.
