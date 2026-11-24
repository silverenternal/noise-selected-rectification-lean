# R7 fixed-matrix soft branch-ratio convergence (2026-09-19)

`R7FixedMatrixSoftBranchRatioConvergence20260919.lean` is registered in the
lakefile and trusted boundary.

For positive branch weights `wPlus,wMinus` and multiplicative soft factors
`uPlus(n),uMinus(n)` tending to one, the exact normalized ratio

```text
(wPlus*uPlus(n)) / (wPlus*uPlus(n) + wMinus*uMinus(n))
```

tends to `positiveSignMass wPlus wMinus`.  A fixed-matrix specialization uses
`w± = |det A±|⁻¹`, giving the determinant-weight branch law whenever the
matrix soft factors converge to one.

This is a conditional algebraic/fixed-matrix combination atom.  It does not
prove that actual nonlinear NSR-S soft factors tend to one, and does not close
the R7 parent gate.

Standalone `lake env lean` validation passed.

Final integrated replay: FlowA 9508 jobs; trusted boundary 12665 declarations;
coverage 374 cited / 858 closure; missing and uncovered both zero. The result
is conditional on fixed-matrix soft-factor convergence.
