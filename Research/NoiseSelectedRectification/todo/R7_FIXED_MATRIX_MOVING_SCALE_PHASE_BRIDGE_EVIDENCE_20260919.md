# R7 fixed-matrix moving-scale phase bridge (2026-09-19)

`R7FixedMatrixMovingScalePhaseBridge20260919.lean` is registered in the
lakefile and trusted boundary.

For fixed invertible matrices `APlus`, `AMinus`, arbitrary positive precision
sequence `s n`, and arbitrary moving centres `cPlus n`, `cMinus n`, the module
proves at every index `n`:

```text
mass_plus(n) / (mass_plus(n) + mass_minus(n))
  = positiveSignMass (|det APlus|⁻¹) (|det AMinus|⁻¹).
```

Consequently the moving-scale ratio converges to that determinant-weight law
along any cutoff sequence.  The proof is exact and uses no asymptotic
estimates; varying precision and centres cancel through the fixed-matrix
Gaussian integral.

This is a finite-dimensional fixed-matrix bridge only.  It does not identify
an x-dependent/nonlinear NSR-S matrix field, phase transport, or the general
R7 physical normalizer, so R7 remains `priority_unverified`.

The same module also proves the unequal-precision exact ratio formula: when
the two branches use `sPlus` and `sMinus`, their ratio contains the two common
precision factors explicitly.  This records the precise common-precision
condition needed before reducing to a determinant-only law.

The ratio is also proved in relative-correction form
`wPlus / (wPlus + (C(sMinus)/C(sPlus))*wMinus)`, where `C` is the common
precision normalizer and `w± = |det A±|⁻¹`.  This isolates the exact scale
correction without any asymptotic approximation.

Under common precision, a further determinant comparison is proved: the
branch ratio is exactly `1/2` iff `|det APlus| = |det AMinus|`.

Standalone `lake env lean` validation passed.

Final replay after unequal-precision ratio atom: `lake build FlowAArchitectureProofs`
completed 9495 jobs; `lake env lean scripts/NSRTrustedBoundary.lean` checked
12610 declarations; `NSRAuditCoverage.py` reports 362 cited / 845 closure,
with zero missing and zero uncovered. The unequal-precision formula is retained
as a scope condition: determinant-only cancellation requires common precision or
an explicit scale-balance hypothesis.
