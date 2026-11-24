# Check: Gaussian weighted quadratic cutoff upper bound

Focused validation command:

```text
lake env lean Research/NoiseSelectedRectification/P2TwoContactGaussianQuadraticUpper.lean
```

Result: passed on 2026-09-14.

The emitted axiom reports for both declarations contain only `propext`,
`Classical.choice`, and `Quot.sound`.  In particular, neither declaration
depends on `sorryAx` or a project-local axiom.
