# R7 equal-quadratic nonlinear branch bridge — 2026-09-19

## Kernel-checked result

`R7NonlinearQuarticEqualQuadraticBridge20260919.lean` proves three scoped
atoms for the fixed one-dimensional quartic small-noise model:

* if `bPlus = bMinus`, the quadratic-Gaussian-mass branch law reduces exactly
  to `aPlus / (aPlus + aMinus)`;
* with arbitrary nonnegative (and possibly unequal) quartic coefficients, the
  normalized positive-branch probability converges to that prefactor ratio
  along `epsilon_n = (n+1)⁻¹`;
* the limiting ratio is `1/2` iff the positive prefactors agree.

The proof reuses the previously kernel-checked dominated-convergence theorem
and positivity of the Gaussian mass.  The new declarations print only the
standard Lean logical axioms (`propext`, choice, quotient soundness); no
`sorryAx` occurs.

## Scope boundary

This is a finite one-dimensional local phase theorem.  It does not identify
the manuscript phase, moving charts, an x-dependent matrix field, a general
prior, global posterior convergence, or NSR-S total variation.  Equal
quadratic curvature is an explicit hypothesis and cannot be inferred from
generic branch geometry.

## Verification

```sh
lake env lean Research/NoiseSelectedRectification/R7NonlinearQuarticEqualQuadraticBridge20260919.lean
lake build FlowAArchitectureProofs
lake env lean scripts/NSRTrustedBoundary.lean
python3 scripts/NSRAuditCoverage.py \
  --output Research/NoiseSelectedRectification/todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260919.json
git diff --check
```
