# R7 fixed-matrix hard/soft branch composition (2026-09-19)

`R7FixedMatrixHardSoftBranchComposition20260919.lean` defines a normalized
branch ratio with multiplicative soft factors and additive hard-cutoff errors.
For positive branch weights, if both soft factors tend to one and both additive
errors tend to zero, the ratio tends to the positive-sign mass. It specializes
to inverse-determinant weights of fixed invertible matrices.

All error limits are explicit hypotheses. The theorem does not prove actual
NSR-S soft-factor or hard-cutoff convergence and does not close the general R7
phase bridge.

Focused validation:

```text
lake env lean Research/NoiseSelectedRectification/R7FixedMatrixHardSoftBranchComposition20260919.lean
```

Final integrated replay: FlowA 9509 jobs; trusted boundary 12668 declarations;
coverage 375 cited / 859 closure; missing and uncovered both zero.
